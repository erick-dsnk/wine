/*
 * ntoskrnl.exe testing framework
 *
 * Copyright 2015 Sebastian Lackner
 * Copyright 2015 Michael Müller
 * Copyright 2015 Christian Costa
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301, USA
 */

#if 0
#pragma makedep testdll
#endif

#include <stdarg.h>
#include <stdio.h>

#include "ntstatus.h"
#define WIN32_NO_STATUS
#include "windef.h"
#include "winbase.h"
#include "winternl.h"
#include "winioctl.h"
#include "ddk/ntddk.h"
#include "ddk/ntifs.h"
#include "ddk/wdm.h"
#include "ddk/fltkernel.h"
#include "wine/asm.h"

#include "driver.h"

#include "utils.h"

/* memcmp() isn't exported from ntoskrnl on i386 */
static int kmemcmp( const void *ptr1, const void *ptr2, size_t n )
{
    const unsigned char *p1, *p2;

    for (p1 = ptr1, p2 = ptr2; n; n--, p1++, p2++)
    {
        if (*p1 < *p2) return -1;
        if (*p1 > *p2) return 1;
    }
    return 0;
}

static DRIVER_OBJECT *driver_obj;
static DEVICE_OBJECT *lower_device, *upper_device;
static volatile ULONGLONG attachment_driver_cookie;
#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
static volatile LONG concurrent_attachment_arrivals[CONCURRENT_ATTACHMENT_BARRIERS];
static volatile LONG concurrent_attachment_failed;
static volatile LONG concurrent_attachment_pool_state;
static ULONGLONG *volatile concurrent_attachment_pool;
static volatile LONG64 concurrent_attachment_global;
static volatile LONG concurrent_attachment_fault_started;
#endif

static IRP *queued_async_irps[2];
static unsigned int queued_async_count;

static POBJECT_TYPE *pExEventObjectType, *pIoFileObjectType, *pPsThreadType, *pIoDriverObjectType;
static PEPROCESS *pPsInitialSystemProcess;
static void *create_caller_thread;

static PETHREAD create_irp_thread;

NTSTATUS WINAPI ZwQueryInformationProcess(HANDLE,PROCESSINFOCLASS,void*,ULONG,ULONG*);

struct file_context
{
    DWORD id;
    ULONG namelen;
    WCHAR name[10];
};

static void *get_proc_address(const char *name)
{
    UNICODE_STRING name_u;
    ANSI_STRING name_a;
    NTSTATUS status;
    void *ret;

    RtlInitAnsiString(&name_a, name);
    status = RtlAnsiStringToUnicodeString(&name_u, &name_a, TRUE);
    ok (!status, "RtlAnsiStringToUnicodeString failed: %#lx\n", status);
    if (status) return NULL;

    ret = MmGetSystemRoutineAddress(&name_u);
    RtlFreeUnicodeString(&name_u);
    return ret;
}

static FILE_OBJECT *last_created_file;
static unsigned int create_count, close_count;

static NTSTATUS WINAPI test_irp_struct_completion_routine(DEVICE_OBJECT *reserved, IRP *irp, void *context)
{
    unsigned int *result = context;

    *result = 1;
    return STATUS_MORE_PROCESSING_REQUIRED;
}

static void test_irp_struct(IRP *irp, DEVICE_OBJECT *device)
{
    IO_STACK_LOCATION *irpsp = IoGetCurrentIrpStackLocation( irp );
    unsigned int irp_completion_result;

    ok(device == upper_device, "Expected device %p, got %p.\n", upper_device, device);
    ok(last_created_file != NULL, "last_created_file = NULL\n");
    ok(irpsp->FileObject == last_created_file, "FileObject != last_created_file\n");
    ok(irpsp->DeviceObject == upper_device, "unexpected DeviceObject\n");
    ok(irpsp->FileObject->DeviceObject == lower_device, "unexpected FileObject->DeviceObject\n");
    ok(!irp->UserEvent, "UserEvent = %p\n", irp->UserEvent);
    ok(irp->Tail.Overlay.Thread == (PETHREAD)KeGetCurrentThread(),
       "IRP thread is not the current thread\n");

    ok(IoGetRequestorProcess(irp) == IoGetCurrentProcess(), "processes didn't match\n");

    irp = IoAllocateIrp(1, FALSE);
    ok(irp->AllocationFlags == IRP_ALLOCATED_FIXED_SIZE, "Got unexpected irp->AllocationFlags %#x.\n",
            irp->AllocationFlags);
    ok(irp->CurrentLocation == 2,
            "Got unexpected irp->CurrentLocation %u.\n", irp->CurrentLocation);
    IoSetCompletionRoutine(irp, test_irp_struct_completion_routine, &irp_completion_result,
            TRUE, TRUE, TRUE);

    irp_completion_result = 0;

    irp->IoStatus.Status = STATUS_SUCCESS;
    --irp->CurrentLocation;
    --irp->Tail.Overlay.CurrentStackLocation;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(irp->CurrentLocation == 2,
            "Got unexpected irp->CurrentLocation %u.\n", irp->CurrentLocation);
    ok(irp_completion_result, "IRP completion was not called.\n");

    --irp->CurrentLocation;
    --irp->Tail.Overlay.CurrentStackLocation;
    IoReuseIrp(irp, STATUS_UNSUCCESSFUL);
    ok(irp->CurrentLocation == 2,
            "Got unexpected irp->CurrentLocation %u.\n", irp->CurrentLocation);
    ok(irp->AllocationFlags == IRP_ALLOCATED_FIXED_SIZE, "Got unexpected irp->AllocationFlags %#x.\n",
            irp->AllocationFlags);

    IoFreeIrp(irp);
}

static int cancel_queue_cnt;

static void WINAPI cancel_queued_irp(DEVICE_OBJECT *device, IRP *irp)
{
    IoReleaseCancelSpinLock(irp->CancelIrql);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(!irp->CancelRoutine, "CancelRoutine = %p\n", irp->CancelRoutine);
    irp->IoStatus.Status = STATUS_CANCELLED;
    irp->IoStatus.Information = 0;
    cancel_queue_cnt++;
}

static void test_queue(void)
{
    KDEVICE_QUEUE_ENTRY *entry;
    KDEVICE_QUEUE queue;
    BOOLEAN ret;
    KIRQL irql;
    IRP *irp;

    irp = IoAllocateIrp(1, FALSE);

    memset(&queue, 0xcd, sizeof(queue));
    KeInitializeDeviceQueue(&queue);
    ok(!queue.Busy, "unexpected Busy state\n");
    ok(queue.Size == sizeof(queue), "unexpected Size %x\n", queue.Size);
    ok(queue.Type == IO_TYPE_DEVICE_QUEUE, "unexpected Type %x\n", queue.Type);
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");

    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(!ret, "expected KeInsertDeviceQueue to not insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected not inserted\n");

    entry = KeRemoveDeviceQueue(&queue);
    ok(!entry, "expected KeRemoveDeviceQueue to return NULL\n");
    ok(!queue.Busy, "unexpected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected not inserted\n");

    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(!ret, "expected KeInsertDeviceQueue to not insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected not inserted\n");

    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(ret, "expected KeInsertDeviceQueue to insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(!IsListEmpty(&queue.DeviceListHead), "unexpected empty queue list\n");
    ok(irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");
    ok(queue.DeviceListHead.Flink == &irp->Tail.Overlay.DeviceQueueEntry.DeviceListEntry,
       "unexpected queue list head\n");

    entry = KeRemoveDeviceQueue(&queue);
    ok(entry != NULL, "expected KeRemoveDeviceQueue to return non-NULL\n");
    ok(CONTAINING_RECORD(entry, IRP, Tail.Overlay.DeviceQueueEntry) == irp,
       "unexpected IRP returned\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected not inserted\n");

    entry = KeRemoveDeviceQueue(&queue);
    ok(entry == NULL, "expected KeRemoveDeviceQueue to return NULL\n");
    ok(!queue.Busy, "unexpected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected not inserted\n");

    IoCancelIrp(irp);
    ok(irp->Cancel, "unexpected non-cancelled state\n");

    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(!ret, "expected KeInsertDeviceQueue to not insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");
    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(ret, "expected KeInsertDeviceQueue to insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(!IsListEmpty(&queue.DeviceListHead), "unexpected empty queue list\n");
    ok(irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");
    ok(queue.DeviceListHead.Flink == &irp->Tail.Overlay.DeviceQueueEntry.DeviceListEntry,
       "unexpected queue list head\n");

    entry = KeRemoveDeviceQueue(&queue);
    ok(entry != NULL, "expected KeRemoveDeviceQueue to return non-NULL\n");
    ok(CONTAINING_RECORD(entry, IRP, Tail.Overlay.DeviceQueueEntry) == irp,
       "unexpected IRP returned\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");
    ok(irp->Cancel, "unexpected non-cancelled state\n");

    IoFreeIrp(irp);

    irp = IoAllocateIrp(1, FALSE);

    IoAcquireCancelSpinLock(&irql);
    IoSetCancelRoutine(irp, cancel_queued_irp);
    IoReleaseCancelSpinLock(irql);

    ret = KeInsertDeviceQueue(&queue, &irp->Tail.Overlay.DeviceQueueEntry);
    ok(ret, "expected KeInsertDeviceQueue to insert IRP\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(!IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");
    ok(queue.DeviceListHead.Flink == &irp->Tail.Overlay.DeviceQueueEntry.DeviceListEntry,
       "unexpected queue list head\n");

    IoCancelIrp(irp);
    ok(irp->Cancel, "unexpected non-cancelled state\n");
    ok(cancel_queue_cnt, "expected cancel routine to be called\n");

    entry = KeRemoveDeviceQueue(&queue);
    ok(entry != NULL, "expected KeRemoveDeviceQueue to return non-NULL\n");
    ok(CONTAINING_RECORD(entry, IRP, Tail.Overlay.DeviceQueueEntry) == irp,
       "unexpected IRP returned\n");
    ok(irp->Cancel, "unexpected non-cancelled state\n");
    ok(cancel_queue_cnt, "expected cancel routine to be called\n");
    ok(queue.Busy, "expected Busy state\n");
    ok(IsListEmpty(&queue.DeviceListHead), "expected empty queue list\n");
    ok(!irp->Tail.Overlay.DeviceQueueEntry.Inserted, "expected inserted\n");

    IoFreeIrp(irp);
}

static void test_mdl_map(void)
{
    char buffer[20] = "test buffer";
    void *addr;
    MDL *mdl;

    mdl = IoAllocateMdl(buffer, sizeof(buffer), FALSE, FALSE, NULL);
    ok(mdl != NULL, "IoAllocateMdl failed\n");

    MmProbeAndLockPages(mdl, KernelMode, IoReadAccess);

    addr = MmMapLockedPages(mdl, KernelMode);
    ok(addr != NULL, "MmMapLockedPages failed\n");
    if (addr != NULL)
        ok(!kmemcmp(addr, buffer, sizeof(buffer)), "Unexpected data in mapped memory\n");

    MmUnmapLockedPages(addr, mdl);

    addr = MmMapLockedPagesSpecifyCache(mdl, KernelMode, MmCached, NULL, FALSE, NormalPagePriority);
    todo_wine
    ok(addr != NULL, "MmMapLockedPagesSpecifyCache failed\n");
    if (addr != NULL)
        ok(!kmemcmp(addr, buffer, sizeof(buffer)), "Unexpected data in mapped memory\n");

    MmUnmapLockedPages(addr, mdl);

    MmUnlockPages(mdl);
    IoFreeMdl(mdl);
}

static void test_init_funcs(void)
{
    KTIMER timer, timer2;

    KeInitializeTimerEx(&timer, NotificationTimer);
    ok(timer.Header.Type == 8, "got: %u\n", timer.Header.Type);
    ok(timer.Header.Size == 0 || timer.Header.Size == 10, "got: %u\n", timer.Header.Size);
    ok(timer.Header.SignalState == 0, "got: %lu\n", timer.Header.SignalState);

    KeInitializeTimerEx(&timer2, SynchronizationTimer);
    ok(timer2.Header.Type == 9, "got: %u\n", timer2.Header.Type);
    ok(timer2.Header.Size == 0 || timer2.Header.Size == 10, "got: %u\n", timer2.Header.Size);
    ok(timer2.Header.SignalState == 0, "got: %lu\n", timer2.Header.SignalState);
}

static const WCHAR driver2_path[] =
    L"\\Registry\\Machine\\System\\CurrentControlSet\\Services\\WineTestDriver2";

static IMAGE_INFO test_image_info;
static int test_load_image_notify_count;
static WCHAR test_load_image_name[MAX_PATH];

static void WINAPI test_load_image_notify_routine(UNICODE_STRING *image_name, HANDLE process_id,
        IMAGE_INFO *image_info)
{
    if (image_name->Buffer && wcsstr(image_name->Buffer, L".tmp"))
    {
        ++test_load_image_notify_count;
        test_image_info = *image_info;
        wcscpy(test_load_image_name, image_name->Buffer);
    }
}

static void test_load_driver(void)
{
    char full_name_buffer[300];
    OBJECT_NAME_INFORMATION *full_name = (OBJECT_NAME_INFORMATION *)full_name_buffer;
    static WCHAR image_path_key_name[] = L"ImagePath";
    RTL_QUERY_REGISTRY_TABLE query_table[2];
    UNICODE_STRING name, image_path;
    OBJECT_ATTRIBUTES attr;
    IO_STATUS_BLOCK io;
    NTSTATUS ret;
    HANDLE file;

    ret = PsSetLoadImageNotifyRoutine(test_load_image_notify_routine);
    ok(ret == STATUS_SUCCESS, "Got unexpected status %#lx.\n", ret);

    /* Routine gets registered twice on Windows. */
    ret = PsSetLoadImageNotifyRoutine(test_load_image_notify_routine);
    ok(ret == STATUS_SUCCESS, "Got unexpected status %#lx.\n", ret);

    RtlInitUnicodeString(&image_path, NULL);
    memset(query_table, 0, sizeof(query_table));
    query_table[0].QueryRoutine = NULL;
    query_table[0].Name = image_path_key_name;
    query_table[0].EntryContext = &image_path;
    query_table[0].Flags = RTL_QUERY_REGISTRY_DIRECT | RTL_QUERY_REGISTRY_TYPECHECK;
    query_table[0].DefaultType = REG_EXPAND_SZ << RTL_QUERY_REGISTRY_TYPECHECK_SHIFT;

    ret = RtlQueryRegistryValues(RTL_REGISTRY_ABSOLUTE, driver2_path, query_table, NULL, NULL);
    ok(ret == STATUS_SUCCESS, "Got unexpected status %#lx.\n", ret);
    ok(!!image_path.Buffer, "image_path.Buffer is NULL.\n");

    /* The image path name in the registry may contain NT symlinks (e.g. DOS
     * drives), which are resolved before the callback is called on Windows 10. */
    InitializeObjectAttributes(&attr, &image_path, OBJ_KERNEL_HANDLE, NULL, NULL);
    ret = ZwOpenFile(&file, SYNCHRONIZE, &attr, &io, 0, FILE_SYNCHRONOUS_IO_NONALERT);
    todo_wine ok(!ret, "Got unexpected status %#lx.\n", ret);
    if (!ret)
    {
        ret = ZwQueryObject(file, ObjectNameInformation, full_name_buffer, sizeof(full_name_buffer), NULL);
        ok(!ret, "Got unexpected status %#lx.\n", ret);
        ZwClose(file);
    }

    RtlInitUnicodeString(&name, driver2_path);

    ret = ZwLoadDriver(&name);
    ok(!ret, "got %#lx\n", ret);

    ok(test_load_image_notify_count == 2, "Got unexpected test_load_image_notify_count %u.\n",
            test_load_image_notify_count);
    ok(test_image_info.ImageAddressingMode == IMAGE_ADDRESSING_MODE_32BIT,
            "Got unexpected ImageAddressingMode %#x.\n", test_image_info.ImageAddressingMode);
    ok(test_image_info.SystemModeImage,
            "Got unexpected SystemModeImage %#x.\n", test_image_info.SystemModeImage);
    ok(!wcscmp(test_load_image_name, image_path.Buffer) /* Win < 10 */
            || !wcscmp(test_load_image_name, full_name->Name.Buffer),
            "Expected image path name %ls, got %ls.\n", full_name->Name.Buffer, test_load_image_name);

    test_load_image_notify_count = 0;

    ret = ZwLoadDriver(&name);
    ok(ret == STATUS_IMAGE_ALREADY_LOADED, "got %#lx\n", ret);

    ret = ZwUnloadDriver(&name);
    ok(!ret, "got %#lx\n", ret);

    ret = PsRemoveLoadImageNotifyRoutine(test_load_image_notify_routine);
    ok(ret == STATUS_SUCCESS, "Got unexpected status %#lx.\n", ret);
    ret = PsRemoveLoadImageNotifyRoutine(test_load_image_notify_routine);
    ok(ret == STATUS_SUCCESS, "Got unexpected status %#lx.\n", ret);
    ret = PsRemoveLoadImageNotifyRoutine(test_load_image_notify_routine);
    ok(ret == STATUS_PROCEDURE_NOT_FOUND, "Got unexpected status %#lx.\n", ret);

    ok(test_load_image_notify_count == 0, "Got unexpected test_load_image_notify_count %u.\n",
            test_load_image_notify_count);
    RtlFreeUnicodeString(&image_path);
}

static NTSTATUS wait_single(void *obj, ULONGLONG timeout)
{
    LARGE_INTEGER integer;

    integer.QuadPart = timeout;
    return KeWaitForSingleObject(obj, Executive, KernelMode, FALSE, &integer);
}

static NTSTATUS wait_multiple(ULONG count, void *objs[], WAIT_TYPE wait_type, ULONGLONG timeout)
{
    LARGE_INTEGER integer;

    integer.QuadPart = timeout;
    return KeWaitForMultipleObjects(count, objs, wait_type, Executive, KernelMode, FALSE, &integer, NULL);
}

static NTSTATUS wait_single_handle(HANDLE handle, ULONGLONG timeout)
{
    LARGE_INTEGER integer;

    integer.QuadPart = timeout;
    return ZwWaitForSingleObject(handle, FALSE, &integer);
}

static void test_current_thread(BOOL is_system)
{
    PROCESS_BASIC_INFORMATION info;
    DISPATCHER_HEADER *header;
    HANDLE process_handle, id;
    PEPROCESS current;
    PETHREAD thread;
    NTSTATUS ret;

    current = IoGetCurrentProcess();
    ok(current != NULL, "Expected current process to be non-NULL\n");

    header = (DISPATCHER_HEADER*)current;
    ok(header->Type == 3, "header->Type != 3, = %u\n", header->Type);
    ret = wait_single(current, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    if (is_system)
        ok(current == *pPsInitialSystemProcess, "current != PsInitialSystemProcess\n");
    else
        ok(current != *pPsInitialSystemProcess, "current == PsInitialSystemProcess\n");

    ok(PsGetProcessId(current) == PsGetCurrentProcessId(), "process IDs don't match\n");
    ok(PsGetThreadProcessId((PETHREAD)KeGetCurrentThread()) == PsGetCurrentProcessId(), "process IDs don't match\n");

    thread = PsGetCurrentThread();
    ret = wait_single( thread, 0 );
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ok(PsGetThreadId((PETHREAD)KeGetCurrentThread()) == PsGetCurrentThreadId(), "thread IDs don't match\n");
    ok(PsIsSystemThread((PETHREAD)KeGetCurrentThread()) == is_system, "unexpected system thread\n");
    ok(ExGetPreviousMode() == is_system ? KernelMode : UserMode, "previous mode is not correct\n");
    if (!is_system)
    {
        ok(create_caller_thread == KeGetCurrentThread(), "thread is not create caller thread\n");
        ok(create_irp_thread == (PETHREAD)KeGetCurrentThread(), "thread of create request is not current thread\n");
    }

    ret = ObOpenObjectByPointer(current, OBJ_KERNEL_HANDLE, NULL, PROCESS_QUERY_INFORMATION, NULL, KernelMode, &process_handle);
    ok(!ret, "ObOpenObjectByPointer failed: %#lx\n", ret);

    ret = ZwQueryInformationProcess(process_handle, ProcessBasicInformation, &info, sizeof(info), NULL);
    ok(!ret, "ZwQueryInformationProcess failed: %#lx\n", ret);

    id = PsGetProcessInheritedFromUniqueProcessId(current);
    ok(id == (HANDLE)info.InheritedFromUniqueProcessId, "unexpected process id %p\n", id);

    ret = ZwClose(process_handle);
    ok(!ret, "ZwClose failed: %#lx\n", ret);
}

static void test_critical_region(BOOL is_dispatcher)
{
    BOOLEAN result;

    KeEnterCriticalRegion();
    KeEnterCriticalRegion();

    result = KeAreApcsDisabled();
    ok(result == TRUE, "KeAreApcsDisabled returned %x\n", result);
    KeLeaveCriticalRegion();

    result = KeAreApcsDisabled();
    ok(result == TRUE, "KeAreApcsDisabled returned %x\n", result);
    KeLeaveCriticalRegion();

    result = KeAreApcsDisabled();
    ok(result == is_dispatcher || broken(is_dispatcher && !result),
       "KeAreApcsDisabled returned %x\n", result);
}

static void sleep_1ms(void)
{
    LARGE_INTEGER timeout;

    timeout.QuadPart = -1 * 10000;
    KeDelayExecutionThread( KernelMode, FALSE, &timeout );
}

static void sleep(void)
{
    LARGE_INTEGER timeout;
    timeout.QuadPart = -20 * 10000;
    KeDelayExecutionThread( KernelMode, FALSE, &timeout );
}

static HANDLE create_thread(PKSTART_ROUTINE proc, void *arg)
{
    OBJECT_ATTRIBUTES attr = {0};
    HANDLE thread;
    NTSTATUS ret;

    attr.Length = sizeof(attr);
    attr.Attributes = OBJ_KERNEL_HANDLE;
    ret = PsCreateSystemThread(&thread, THREAD_ALL_ACCESS, &attr, NULL, NULL, proc, arg);
    ok(!ret, "got %#lx\n", ret);

    return thread;
}

static void join_thread(HANDLE thread)
{
    NTSTATUS ret;

    ret = ZwWaitForSingleObject(thread, FALSE, NULL);
    ok(!ret, "got %#lx\n", ret);
    ret = ZwClose(thread);
    ok(!ret, "got %#lx\n", ret);
}

static void run_thread(PKSTART_ROUTINE proc, void *arg)
{
    HANDLE thread = create_thread(proc, arg);
    join_thread(thread);
}

static KMUTEX test_mutex;

static void WINAPI mutex_thread(void *arg)
{
    NTSTATUS ret, expect = (NTSTATUS)(DWORD_PTR)arg;

    ret = wait_single(&test_mutex, 0);
    ok(ret == expect, "expected %#lx, got %#lx\n", expect, ret);

    if (!ret) KeReleaseMutex(&test_mutex, FALSE);
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static KEVENT remove_lock_ready;

static void WINAPI remove_lock_thread(void *arg)
{
    IO_REMOVE_LOCK *lock = arg;
    NTSTATUS ret;

    ret = IoAcquireRemoveLockEx(lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_SUCCESS, "got %#lx\n", ret);
    KeSetEvent(&remove_lock_ready, 0, FALSE);

    IoReleaseRemoveLockAndWaitEx(lock, NULL, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    PsTerminateSystemThread(STATUS_SUCCESS);
}

struct test_sync_dpc_context
{
    BOOL called;
};

static void WINAPI test_sync_dpc(KDPC *dpc, void *context, void *system_argument1, void *system_argument2)
{
    struct test_sync_dpc_context *c = context;

    c->called = TRUE;
}

static void test_sync(void)
{
    static const ULONG wine_tag = 0x454e4957; /* WINE */
    struct test_sync_dpc_context dpc_context;
    KEVENT manual_event, auto_event, *event;
    KSEMAPHORE semaphore, semaphore2;
    IO_REMOVE_LOCK remove_lock;
    LARGE_INTEGER timeout;
    OBJECT_ATTRIBUTES attr;
    HANDLE handle, thread;
    void *objs[2];
    KTIMER timer;
    NTSTATUS ret;
    KDPC dpc;
    int i;

    KeInitializeEvent(&manual_event, NotificationEvent, FALSE);

    ret = wait_single(&manual_event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ret = KeReadStateEvent(&manual_event);
    ok(ret == 0, "got %ld\n", ret);

    KeSetEvent(&manual_event, 0, FALSE);

    ret = KeReadStateEvent(&manual_event);
    ok(ret == 1, "got %ld\n", ret);

    ret = wait_single(&manual_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&manual_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    KeResetEvent(&manual_event);

    ret = wait_single(&manual_event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeInitializeEvent(&auto_event, SynchronizationEvent, FALSE);

    ret = wait_single(&auto_event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(&auto_event, 0, FALSE);

    ret = wait_single(&auto_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&auto_event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeInitializeEvent(&auto_event, SynchronizationEvent, TRUE);

    ret = wait_single(&auto_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    objs[0] = &manual_event;
    objs[1] = &auto_event;

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(&manual_event, 0, FALSE);
    KeSetEvent(&auto_event, 0, FALSE);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&auto_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    KeResetEvent(&manual_event);
    KeSetEvent(&auto_event, 0, FALSE);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 1, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(&manual_event, 0, FALSE);
    KeSetEvent(&auto_event, 0, FALSE);

    ret = wait_multiple(2, objs, WaitAll, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAll, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(&auto_event, 0, FALSE);
    KeResetEvent(&manual_event);

    ret = wait_multiple(2, objs, WaitAll, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&auto_event, 0);
    ok(ret == 0, "got %#lx\n", ret);

    objs[0] = &auto_event;
    objs[1] = &manual_event;
    KeSetEvent(&manual_event, 0, FALSE);
    KeSetEvent(&auto_event, 0, FALSE);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 1, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 1, "got %#lx\n", ret);

    InitializeObjectAttributes(&attr, NULL, OBJ_KERNEL_HANDLE, NULL, NULL);
    ret = ZwCreateEvent(&handle, SYNCHRONIZE, &attr, NotificationEvent, TRUE);
    ok(!ret, "ZwCreateEvent failed: %#lx\n", ret);

    ret = ObReferenceObjectByHandle(handle, SYNCHRONIZE, *pExEventObjectType, KernelMode, (void **)&event, NULL);
    ok(!ret, "ObReferenceObjectByHandle failed: %#lx\n", ret);


    ret = wait_single(event, 0);
    ok(ret == 0, "got %#lx\n", ret);
    ret = KeReadStateEvent(event);
    ok(ret == 1, "got %ld\n", ret);
    KeResetEvent(event);
    ret = KeReadStateEvent(event);
    ok(ret == 0, "got %ld\n", ret);
    ret = wait_single(event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);
    ret = wait_single_handle(handle, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(event, 0, FALSE);
    ret = wait_single(event, 0);
    ok(ret == 0, "got %#lx\n", ret);
    ret = wait_single_handle(handle, 0);
    ok(!ret, "got %#lx\n", ret);

    ZwClose(handle);
    ObDereferenceObject(event);

    event = IoCreateSynchronizationEvent(NULL, &handle);
    ok(event != NULL, "IoCreateSynchronizationEvent failed\n");

    ret = wait_single(event, 0);
    ok(ret == 0, "got %#lx\n", ret);
    KeResetEvent(event);
    ret = wait_single(event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);
    ret = wait_single_handle(handle, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ret = ZwSetEvent(handle, NULL);
    ok(!ret, "NtSetEvent returned %#lx\n", ret);
    ret = wait_single(event, 0);
    ok(ret == 0, "got %#lx\n", ret);
    ret = wait_single_handle(handle, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeSetEvent(event, 0, FALSE);
    ret = wait_single_handle(handle, 0);
    ok(!ret, "got %#lx\n", ret);
    ret = wait_single(event, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ret = ZwClose(handle);
    ok(!ret, "ZwClose returned %#lx\n", ret);

    /* test semaphores */
    KeInitializeSemaphore(&semaphore, 0, 5);

    ret = wait_single(&semaphore, 0);
    ok(ret == STATUS_TIMEOUT, "got %lu\n", ret);

    ret = KeReleaseSemaphore(&semaphore, 0, 1, FALSE);
    ok(ret == 0, "got prev %ld\n", ret);

    ret = KeReleaseSemaphore(&semaphore, 0, 2, FALSE);
    ok(ret == 1, "got prev %ld\n", ret);

    ret = KeReleaseSemaphore(&semaphore, 0, 1, FALSE);
    ok(ret == 3, "got prev %ld\n", ret);

    for (i = 0; i < 4; i++)
    {
        ret = wait_single(&semaphore, 0);
        ok(ret == 0, "got %#lx\n", ret);
    }

    ret = wait_single(&semaphore, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeInitializeSemaphore(&semaphore2, 3, 5);

    ret = KeReleaseSemaphore(&semaphore2, 0, 1, FALSE);
    ok(ret == 3, "got prev %ld\n", ret);

    for (i = 0; i < 4; i++)
    {
        ret = wait_single(&semaphore2, 0);
        ok(ret == 0, "got %#lx\n", ret);
    }

    objs[0] = &semaphore;
    objs[1] = &semaphore2;

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeReleaseSemaphore(&semaphore, 0, 1, FALSE);
    KeReleaseSemaphore(&semaphore2, 0, 1, FALSE);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == 1, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    KeReleaseSemaphore(&semaphore, 0, 1, FALSE);
    KeReleaseSemaphore(&semaphore2, 0, 1, FALSE);

    ret = wait_multiple(2, objs, WaitAll, 0);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_multiple(2, objs, WaitAny, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    /* test mutexes */
    KeInitializeMutex(&test_mutex, 0);

    for (i = 0; i < 10; i++)
    {
        ret = wait_single(&test_mutex, 0);
        ok(ret == 0, "got %#lx\n", ret);
    }

    for (i = 0; i < 10; i++)
    {
        ret = KeReleaseMutex(&test_mutex, FALSE);
        ok(ret == i - 9, "expected %d, got %ld\n", i - 9, ret);
    }

    run_thread(mutex_thread, (void *)0);

    ret = wait_single(&test_mutex, 0);
    ok(ret == 0, "got %#lx\n", ret);

    run_thread(mutex_thread, (void *)STATUS_TIMEOUT);

    ret = KeReleaseMutex(&test_mutex, 0);
    ok(ret == 0, "got %#lx\n", ret);

    run_thread(mutex_thread, (void *)0);

    /* test timers */
    KeInitializeTimerEx(&timer, NotificationTimer);

    timeout.QuadPart = -20 * 10000;
    KeSetTimerEx(&timer, timeout, 0, NULL);

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&timer, 0);
    ok(ret == 0, "got %#lx\n", ret);

    KeCancelTimer(&timer);
    KeInitializeTimerEx(&timer, SynchronizationTimer);

    memset(&dpc_context, 0, sizeof(dpc_context));
    KeInitializeDpc(&dpc, test_sync_dpc, &dpc_context);

    KeSetTimerEx(&timer, timeout, 0, &dpc);

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);
    ok(!dpc_context.called, "DPC was called unexpectedly.\n");

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);
    sleep_1ms();
    ok(dpc_context.called, "DPC was not called.\n");

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    KeCancelTimer(&timer);
    KeSetTimerEx(&timer, timeout, 20, NULL);

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&timer, 0);
    /* aliasing makes it sometimes succeeds, try again in that case */
    if (ret == 0) ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);

    KeCancelTimer(&timer);

    /* Test cancelling timer. */
    dpc_context.called = 0;
    KeSetTimerEx(&timer, timeout, 0, &dpc);

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);
    ok(!dpc_context.called, "DPC was called.\n");

    KeCancelTimer(&timer);
    dpc_context.called = 0;
    ret = wait_single(&timer, -40 * 10000);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);
    ok(!dpc_context.called, "DPC was called.\n");

    KeSetTimerEx(&timer, timeout, 20, &dpc);
    KeSetTimerEx(&timer, timeout, 0, &dpc);
    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    ret = wait_single(&timer, -40 * 10000);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);

    KeCancelTimer(&timer);
    /* Test reinitializing timer. */
    KeSetTimerEx(&timer, timeout, 0, &dpc);
    KeInitializeTimerEx(&timer, SynchronizationTimer);
    dpc_context.called = 0;
    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);
    sleep_1ms();
    todo_wine ok(dpc_context.called, "DPC was not called.\n");

    ret = wait_single(&timer, 0);
    ok(ret == WAIT_TIMEOUT, "got %#lx\n", ret);
    sleep_1ms();
    todo_wine ok(dpc_context.called, "DPC was not called.\n");

    dpc_context.called = 0;
    KeSetTimerEx(&timer, timeout, 0, &dpc);
    ret = wait_single(&timer, -40 * 10000);
    ok(ret == 0, "got %#lx\n", ret);
    sleep_1ms();
    ok(dpc_context.called, "DPC was not called.\n");

    KeCancelTimer(&timer);
    /* remove locks */

    IoInitializeRemoveLockEx(&remove_lock, wine_tag, 0, 0, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));

    ret = IoAcquireRemoveLockEx(&remove_lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_SUCCESS, "got %#lx\n", ret);

    IoReleaseRemoveLockEx(&remove_lock, NULL, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));

    ret = IoAcquireRemoveLockEx(&remove_lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_SUCCESS, "got %#lx\n", ret);

    ret = IoAcquireRemoveLockEx(&remove_lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_SUCCESS, "got %#lx\n", ret);

    KeInitializeEvent(&remove_lock_ready, SynchronizationEvent, FALSE);
    thread = create_thread(remove_lock_thread, &remove_lock);
    ret = wait_single(&remove_lock_ready, -1000 * 10000);
    ok(!ret, "got %#lx\n", ret);
    ret = wait_single_handle(thread, -50 * 10000);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    ret = IoAcquireRemoveLockEx(&remove_lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_DELETE_PENDING, "got %#lx\n", ret);

    IoReleaseRemoveLockEx(&remove_lock, NULL, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ret = wait_single_handle(thread, 0);
    ok(ret == STATUS_TIMEOUT, "got %#lx\n", ret);

    IoReleaseRemoveLockEx(&remove_lock, NULL, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ret = wait_single_handle(thread, -10000 * 10000);
    ok(ret == STATUS_SUCCESS, "got %#lx\n", ret);

    ret = IoAcquireRemoveLockEx(&remove_lock, NULL, "", 1, sizeof(IO_REMOVE_LOCK_COMMON_BLOCK));
    ok(ret == STATUS_DELETE_PENDING, "got %#lx\n", ret);
}

static KIRQL get_current_irql(void)
{
#ifdef __x86_64__
    /* KeGetCurrentIrql() is not exported on x86-64, it is an inline read of cr8. */
    ULONG64 irql;

    __asm__ volatile ("movq %%cr8, %0" : "=r" (irql));
    return irql;
#else
    return KeGetCurrentIrql();
#endif
}

struct guarded_mutex_context
{
    KGUARDED_MUTEX mutex;
    KEVENT held, release;
    LONG counter;
};

static void WINAPI guarded_mutex_holder_thread(void *arg)
{
    struct guarded_mutex_context *context = arg;
    NTSTATUS ret;

    KeAcquireGuardedMutex(&context->mutex);
    KeSetEvent(&context->held, IO_NO_INCREMENT, FALSE);
    ret = wait_single(&context->release, -10000 * 10000);
    ok(!ret, "got %#lx\n", ret);
    context->counter = 1;
    KeReleaseGuardedMutex(&context->mutex);
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void WINAPI guarded_mutex_increment_thread(void *arg)
{
    struct guarded_mutex_context *context = arg;
    unsigned int i;
    LONG value;

    for (i = 0; i < 1000; ++i)
    {
        KeAcquireGuardedMutex(&context->mutex);
        value = ReadNoFence(&context->counter);
        YieldProcessor();
        WriteNoFence(&context->counter, value + 1);
        KeReleaseGuardedMutex(&context->mutex);
    }
    PsTerminateSystemThread(STATUS_SUCCESS);
}

/* Run in a new system thread, which starts at PASSIVE_LEVEL with APCs enabled. */
static void WINAPI fast_mutex_thread(void *arg)
{
    struct guarded_mutex_context context;
    HANDLE thread, threads[4];
    FAST_MUTEX fast_mutex;
    unsigned int i;
    NTSTATUS ret;
    BOOLEAN res;
    KIRQL irql;

    irql = get_current_irql();
    ok(irql == PASSIVE_LEVEL, "got IRQL %u\n", irql);
    res = KeAreAllApcsDisabled();
    ok(!res, "got %u\n", res);

    /* fast mutexes */

    ExInitializeFastMutex(&fast_mutex);
    ok(fast_mutex.Count == FM_LOCK_BIT, "got count %ld\n", fast_mutex.Count);

    res = ExTryToAcquireFastMutex(&fast_mutex);
    ok(res == TRUE, "got %u\n", res);
    ok(!fast_mutex.Count, "got count %ld\n", fast_mutex.Count);
    /* Wine does not implement IRQLs, the current IRQL is always PASSIVE_LEVEL. */
    irql = get_current_irql();
    todo_wine ok(irql == APC_LEVEL, "got IRQL %u\n", irql);

    res = ExTryToAcquireFastMutex(&fast_mutex);
    ok(!res, "got %u\n", res);
    ok(!fast_mutex.Count, "got count %ld\n", fast_mutex.Count);

    ExReleaseFastMutex(&fast_mutex);
    ok(fast_mutex.Count == FM_LOCK_BIT, "got count %ld\n", fast_mutex.Count);
    irql = get_current_irql();
    ok(irql == PASSIVE_LEVEL, "got IRQL %u\n", irql);

    ExAcquireFastMutex(&fast_mutex);
    res = ExTryToAcquireFastMutex(&fast_mutex);
    ok(!res, "got %u\n", res);
    ExReleaseFastMutex(&fast_mutex);

    res = ExTryToAcquireFastMutex(&fast_mutex);
    ok(res == TRUE, "got %u\n", res);
    ExReleaseFastMutex(&fast_mutex);

    /* guarded mutexes */

    KeInitializeGuardedMutex(&context.mutex);
    ok(context.mutex.Count == FM_LOCK_BIT, "got count %ld\n", context.mutex.Count);

    KeAcquireGuardedMutex(&context.mutex);
    ok(!context.mutex.Count, "got count %ld\n", context.mutex.Count);
    res = KeAreAllApcsDisabled();
    ok(res == TRUE, "got %u\n", res);
    /* Guarded mutexes are fast mutexes since Windows 8. */
    irql = get_current_irql();
    todo_wine ok(irql == APC_LEVEL || broken(irql == PASSIVE_LEVEL) /* < win8 */, "got IRQL %u\n", irql);

    res = KeTryToAcquireGuardedMutex(&context.mutex);
    ok(!res, "got %u\n", res);
    ok(!context.mutex.Count, "got count %ld\n", context.mutex.Count);
    res = KeAreAllApcsDisabled();
    ok(res == TRUE, "got %u\n", res);

    KeReleaseGuardedMutex(&context.mutex);
    ok(context.mutex.Count == FM_LOCK_BIT, "got count %ld\n", context.mutex.Count);
    res = KeAreAllApcsDisabled();
    ok(!res, "got %u\n", res);
    irql = get_current_irql();
    ok(irql == PASSIVE_LEVEL, "got IRQL %u\n", irql);

    res = KeTryToAcquireGuardedMutex(&context.mutex);
    ok(res == TRUE, "got %u\n", res);
    ok(!context.mutex.Count, "got count %ld\n", context.mutex.Count);
    res = KeAreAllApcsDisabled();
    ok(res == TRUE, "got %u\n", res);
    KeReleaseGuardedMutex(&context.mutex);
    res = KeAreAllApcsDisabled();
    ok(!res, "got %u\n", res);

    /* contention */

    KeInitializeEvent(&context.held, SynchronizationEvent, FALSE);
    KeInitializeEvent(&context.release, SynchronizationEvent, FALSE);
    context.counter = 0;
    thread = create_thread(guarded_mutex_holder_thread, &context);
    ret = wait_single(&context.held, -10000 * 10000);
    ok(!ret, "got %#lx\n", ret);

    res = KeTryToAcquireGuardedMutex(&context.mutex);
    ok(!res, "got %u\n", res);
    /* a failed attempt does not leave APCs disabled */
    res = KeAreAllApcsDisabled();
    ok(!res, "got %u\n", res);

    KeSetEvent(&context.release, IO_NO_INCREMENT, FALSE);
    KeAcquireGuardedMutex(&context.mutex);
    ok(context.counter == 1, "acquired the mutex before it was released\n");
    KeReleaseGuardedMutex(&context.mutex);
    join_thread(thread);
    ok(context.mutex.Count == FM_LOCK_BIT, "got count %ld\n", context.mutex.Count);

    context.counter = 0;
    for (i = 0; i < ARRAY_SIZE(threads); ++i)
        threads[i] = create_thread(guarded_mutex_increment_thread, &context);
    for (i = 0; i < ARRAY_SIZE(threads); ++i)
        join_thread(threads[i]);
    ok(context.counter == ARRAY_SIZE(threads) * 1000, "got %ld\n", context.counter);
    ok(context.mutex.Count == FM_LOCK_BIT, "got count %ld\n", context.mutex.Count);

    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void test_call_driver(DEVICE_OBJECT *device)
{
    IO_STACK_LOCATION *irpsp;
    IO_STATUS_BLOCK iosb;
    IRP *irp = NULL;
    KEVENT event;
    NTSTATUS status;

    iosb.Status = 0xdeadbeef;
    iosb.Information = 0xdeadbeef;
    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);
    ok(irp->UserIosb == &iosb, "unexpected UserIosb\n");
    ok(!irp->Cancel, "Cancel = %x\n", irp->Cancel);
    ok(!irp->CancelRoutine, "CancelRoutine = %p\n", irp->CancelRoutine);
    ok(!irp->UserEvent, "UserEvent = %p\n", irp->UserEvent);
    ok(irp->CurrentLocation == 2, "CurrentLocation = %u\n", irp->CurrentLocation);
    ok(irp->Tail.Overlay.Thread == (PETHREAD)KeGetCurrentThread(),
       "IRP thread is not the current thread\n");
    ok(!irp->IoStatus.Status, "got status %#lx\n", irp->IoStatus.Status);
    ok(!irp->IoStatus.Information, "got information %#I64x\n", (UINT64)irp->IoStatus.Information);
    ok(iosb.Status == 0xdeadbeef, "got status %#lx\n", iosb.Status);
    ok(iosb.Information == 0xdeadbeef, "got information %#I64x\n", (UINT64)iosb.Information);

    irpsp = IoGetNextIrpStackLocation(irp);
    ok(irpsp->MajorFunction == IRP_MJ_FLUSH_BUFFERS, "MajorFunction = %u\n", irpsp->MajorFunction);
    ok(!irpsp->DeviceObject, "DeviceObject = %p\n", irpsp->DeviceObject);
    ok(!irpsp->FileObject, "FileObject = %p\n", irpsp->FileObject);
    ok(!irpsp->CompletionRoutine, "CompletionRoutine = %p\n", irpsp->CompletionRoutine);

    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);
    ok(!irp->IoStatus.Status, "got status %#lx\n", irp->IoStatus.Status);
    ok(!irp->IoStatus.Information, "got information %#I64x\n", (UINT64)irp->IoStatus.Information);
    ok(iosb.Status == 0xdeadbeef, "got status %#lx\n", iosb.Status);
    ok(iosb.Information == 0xdeadbeef, "got information %#I64x\n", (UINT64)iosb.Information);

    irp->IoStatus.Status = STATUS_SUCCESS;
    irp->IoStatus.Information = 123;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(iosb.Status == STATUS_SUCCESS, "got status %#lx\n", iosb.Status);
    ok(iosb.Information == 123, "got information %#I64x\n", (UINT64)iosb.Information);

    KeInitializeEvent(&event, NotificationEvent, FALSE);

    irp = IoBuildSynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &event, &iosb);
    ok(irp->UserIosb == &iosb, "unexpected UserIosb\n");
    ok(!irp->Cancel, "Cancel = %x\n", irp->Cancel);
    ok(!irp->CancelRoutine, "CancelRoutine = %p\n", irp->CancelRoutine);
    ok(irp->UserEvent == &event, "UserEvent = %p\n", irp->UserEvent);
    ok(irp->CurrentLocation == 2, "CurrentLocation = %u\n", irp->CurrentLocation);
    ok(irp->Tail.Overlay.Thread == (PETHREAD)KeGetCurrentThread(),
       "IRP thread is not the current thread\n");

    irpsp = IoGetNextIrpStackLocation(irp);
    ok(irpsp->MajorFunction == IRP_MJ_FLUSH_BUFFERS, "MajorFunction = %u\n", irpsp->MajorFunction);
    ok(!irpsp->DeviceObject, "DeviceObject = %p\n", irpsp->DeviceObject);
    ok(!irpsp->FileObject, "FileObject = %p\n", irpsp->FileObject);
    ok(!irpsp->CompletionRoutine, "CompletionRoutine = %p\n", irpsp->CompletionRoutine);

    status = wait_single(&event, 0);
    ok(status == STATUS_TIMEOUT, "got %#lx\n", status);

    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);

    status = wait_single(&event, 0);
    ok(status == STATUS_TIMEOUT, "got %#lx\n", status);

    irp->IoStatus.Status = STATUS_SUCCESS;
    irp->IoStatus.Information = 0;
    IoCompleteRequest(irp, IO_NO_INCREMENT);

    status = wait_single(&event, 0);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
}

static int cancel_cnt;
static HANDLE thread_id;

static void WINAPI cancel_irp(DEVICE_OBJECT *device, IRP *irp)
{
    IoReleaseCancelSpinLock(irp->CancelIrql);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(!irp->CancelRoutine, "CancelRoutine = %p\n", irp->CancelRoutine);
    ok(PsGetCurrentThreadId() == thread_id, "Unexpected thread_id %p\n", PsGetCurrentThreadId());
    irp->IoStatus.Status = STATUS_CANCELLED;
    irp->IoStatus.Information = 0;
    cancel_cnt++;
}

static void WINAPI cancel_ioctl_irp(DEVICE_OBJECT *device, IRP *irp)
{
    IoReleaseCancelSpinLock(irp->CancelIrql);
    todo_wine ok(PsGetCurrentThreadId() == thread_id, "Unexpected thread_id %p\n", PsGetCurrentThreadId());
    irp->IoStatus.Status = STATUS_CANCELLED;
    irp->IoStatus.Information = 0;
    cancel_cnt++;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
}

static NTSTATUS WINAPI cancel_test_completion(DEVICE_OBJECT *device, IRP *irp, void *context)
{
    ok(cancel_cnt == 1, "cancel_cnt = %d\n", cancel_cnt);
    *(BOOL*)context = TRUE;
    return STATUS_SUCCESS;
}

static void test_cancel_irp(DEVICE_OBJECT *device)
{
    IO_STACK_LOCATION *irpsp;
    IO_STATUS_BLOCK iosb;
    IRP *irp = NULL;
    BOOL completion_called;
    BOOLEAN r;
    NTSTATUS status;

    thread_id = PsGetCurrentThreadId();

    /* cancel IRP with no cancel routine */
    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);

    r = IoCancelIrp(irp);
    ok(!r, "IoCancelIrp returned %x\n", r);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);

    r = IoCancelIrp(irp);
    ok(!r, "IoCancelIrp returned %x\n", r);
    IoFreeIrp(irp);

    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);

    /* cancel IRP with cancel routine */
    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);

    ok(irp->CurrentLocation == 1, "CurrentLocation = %u\n", irp->CurrentLocation);
    irpsp = IoGetCurrentIrpStackLocation(irp);
    ok(irpsp->DeviceObject == device, "DeviceObject = %p\n", irpsp->DeviceObject);

    IoSetCancelRoutine(irp, cancel_irp);
    cancel_cnt = 0;
    r = IoCancelIrp(irp);
    ok(r == TRUE, "IoCancelIrp returned %x\n", r);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(cancel_cnt == 1, "cancel_cnt = %d\n", cancel_cnt);

    cancel_cnt = 0;
    r = IoCancelIrp(irp);
    ok(!r, "IoCancelIrp returned %x\n", r);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(!cancel_cnt, "cancel_cnt = %d\n", cancel_cnt);

    IoCompleteRequest(irp, IO_NO_INCREMENT);

    /* cancel IRP with cancel and completion routines with no SL_INVOKE_ON_ERROR */
    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);
    IoSetCompletionRoutine(irp, cancel_test_completion, &completion_called, TRUE, FALSE, TRUE);

    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);

    IoSetCancelRoutine(irp, cancel_irp);
    cancel_cnt = 0;
    r = IoCancelIrp(irp);
    ok(r == TRUE, "IoCancelIrp returned %x\n", r);
    ok(cancel_cnt == 1, "cancel_cnt = %d\n", cancel_cnt);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);

    completion_called = FALSE;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(completion_called, "completion not called\n");

    /* cancel IRP with cancel and completion routines with no SL_INVOKE_ON_CANCEL flag */
    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);
    IoSetCompletionRoutine(irp, cancel_test_completion, &completion_called, TRUE, TRUE, FALSE);

    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);

    IoSetCancelRoutine(irp, cancel_irp);
    cancel_cnt = 0;
    r = IoCancelIrp(irp);
    ok(r == TRUE, "IoCancelIrp returned %x\n", r);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(cancel_cnt == 1, "cancel_cnt = %d\n", cancel_cnt);

    completion_called = FALSE;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(completion_called, "completion not called\n");

    /* cancel IRP with cancel and completion routines, but no SL_INVOKE_ON_ERROR nor SL_INVOKE_ON_CANCEL flag */
    irp = IoBuildAsynchronousFsdRequest(IRP_MJ_FLUSH_BUFFERS, device, NULL, 0, NULL, &iosb);
    IoSetCompletionRoutine(irp, cancel_test_completion, &completion_called, TRUE, FALSE, FALSE);

    status = IoCallDriver(device, irp);
    ok(status == STATUS_PENDING, "IoCallDriver returned %#lx\n", status);

    IoSetCancelRoutine(irp, cancel_irp);
    cancel_cnt = 0;
    r = IoCancelIrp(irp);
    ok(r == TRUE, "IoCancelIrp returned %x\n", r);
    ok(irp->Cancel == TRUE, "Cancel = %x\n", irp->Cancel);
    ok(cancel_cnt == 1, "cancel_cnt = %d\n", cancel_cnt);

    completion_called = FALSE;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(!completion_called, "completion not called\n");
}

static int callout_cnt;

static void WINAPI callout(void *parameter)
{
    ok(parameter == (void*)0xdeadbeef, "parameter = %p\n", parameter);
    callout_cnt++;
}

static void test_stack_callout(void)
{
    NTSTATUS (WINAPI *pKeExpandKernelStackAndCallout)(PEXPAND_STACK_CALLOUT,void*,SIZE_T);
    NTSTATUS (WINAPI *pKeExpandKernelStackAndCalloutEx)(PEXPAND_STACK_CALLOUT,void*,SIZE_T,BOOLEAN,void*);
    NTSTATUS ret;

    pKeExpandKernelStackAndCallout = get_proc_address("KeExpandKernelStackAndCallout");
    if (pKeExpandKernelStackAndCallout)
    {
        callout_cnt = 0;
        ret = pKeExpandKernelStackAndCallout(callout, (void*)0xdeadbeef, 4096);
        ok(ret == STATUS_SUCCESS, "KeExpandKernelStackAndCallout failed: %#lx\n", ret);
        ok(callout_cnt == 1, "callout_cnt = %u\n", callout_cnt);
    }
    else win_skip("KeExpandKernelStackAndCallout is not available\n");

    pKeExpandKernelStackAndCalloutEx = get_proc_address("KeExpandKernelStackAndCalloutEx");
    if (pKeExpandKernelStackAndCalloutEx)
    {
        callout_cnt = 0;
        ret = pKeExpandKernelStackAndCalloutEx(callout, (void*)0xdeadbeef, 4096, FALSE, NULL);
        ok(ret == STATUS_SUCCESS, "KeExpandKernelStackAndCalloutEx failed: %#lx\n", ret);
        ok(callout_cnt == 1, "callout_cnt = %u\n", callout_cnt);
    }
    else win_skip("KeExpandKernelStackAndCalloutEx is not available\n");
}

static void test_lookaside_list(void)
{
    NPAGED_LOOKASIDE_LIST list;
    PAGED_LOOKASIDE_LIST paged_list;
    ULONG tag = 0x454e4957; /* WINE */

    ExInitializeNPagedLookasideList(&list, NULL, NULL, POOL_NX_ALLOCATION, LOOKASIDE_MINIMUM_BLOCK_SIZE, tag, 0);
    ok(list.L.Depth == 4, "Expected 4 got %u\n", list.L.Depth);
    ok(list.L.MaximumDepth == 256, "Expected 256 got %u\n", list.L.MaximumDepth);
    ok(list.L.TotalAllocates == 0, "Expected 0 got %lu\n", list.L.TotalAllocates);
    ok(list.L.AllocateMisses == 0, "Expected 0 got %lu\n", list.L.AllocateMisses);
    ok(list.L.TotalFrees == 0, "Expected 0 got %lu\n", list.L.TotalFrees);
    ok(list.L.FreeMisses == 0, "Expected 0 got %lu\n", list.L.FreeMisses);
    ok(list.L.Type == (NonPagedPool|POOL_NX_ALLOCATION),
       "Expected NonPagedPool|POOL_NX_ALLOCATION got %u\n", list.L.Type);
    ok(list.L.Tag == tag, "Expected %lx got %lx\n", tag, list.L.Tag);
    ok(list.L.Size == LOOKASIDE_MINIMUM_BLOCK_SIZE, "got %lu\n", list.L.Size);
    ok(list.L.LastTotalAllocates == 0,"Expected 0 got %lu\n", list.L.LastTotalAllocates);
    ok(list.L.LastAllocateMisses == 0,"Expected 0 got %lu\n", list.L.LastAllocateMisses);
    ExDeleteNPagedLookasideList(&list);

    list.L.Depth = 0;
    ExInitializeNPagedLookasideList(&list, NULL, NULL, 0, LOOKASIDE_MINIMUM_BLOCK_SIZE, tag, 20);
    ok(list.L.Depth == 4, "Expected 4 got %u\n", list.L.Depth);
    ok(list.L.MaximumDepth == 256, "Expected 256 got %u\n", list.L.MaximumDepth);
    ok(list.L.Type == NonPagedPool, "Expected NonPagedPool got %u\n", list.L.Type);
    ExDeleteNPagedLookasideList(&list);

    ExInitializePagedLookasideList(&paged_list, NULL, NULL, POOL_NX_ALLOCATION, LOOKASIDE_MINIMUM_BLOCK_SIZE, tag, 0);
    ok(paged_list.L.Depth == 4, "Expected 4 got %u\n", paged_list.L.Depth);
    ok(paged_list.L.MaximumDepth == 256, "Expected 256 got %u\n", paged_list.L.MaximumDepth);
    ok(paged_list.L.TotalAllocates == 0, "Expected 0 got %lu\n", paged_list.L.TotalAllocates);
    ok(paged_list.L.AllocateMisses == 0, "Expected 0 got %lu\n", paged_list.L.AllocateMisses);
    ok(paged_list.L.TotalFrees == 0, "Expected 0 got %lu\n", paged_list.L.TotalFrees);
    ok(paged_list.L.FreeMisses == 0, "Expected 0 got %lu\n", paged_list.L.FreeMisses);
    ok(paged_list.L.Type == (PagedPool|POOL_NX_ALLOCATION),
       "Expected PagedPool|POOL_NX_ALLOCATION got %u\n", paged_list.L.Type);
    ok(paged_list.L.Tag == tag, "Expected %lx got %lx\n", tag, paged_list.L.Tag);
    ok(paged_list.L.Size == LOOKASIDE_MINIMUM_BLOCK_SIZE, "got %lu\n", paged_list.L.Size);
    ok(paged_list.L.LastTotalAllocates == 0,"Expected 0 got %lu\n", paged_list.L.LastTotalAllocates);
    ok(paged_list.L.LastAllocateMisses == 0,"Expected 0 got %lu\n", paged_list.L.LastAllocateMisses);
    ExDeletePagedLookasideList(&paged_list);

    paged_list.L.Depth = 0;
    ExInitializePagedLookasideList(&paged_list, NULL, NULL, 0, LOOKASIDE_MINIMUM_BLOCK_SIZE, tag, 20);
    ok(paged_list.L.Depth == 4, "Expected 4 got %u\n", paged_list.L.Depth);
    ok(paged_list.L.MaximumDepth == 256, "Expected 256 got %u\n", paged_list.L.MaximumDepth);
    ok(paged_list.L.Type == PagedPool, "Expected PagedPool got %u\n", paged_list.L.Type);
    ExDeletePagedLookasideList(&paged_list);
}

static void test_version(void)
{
    USHORT *pNtBuildNumber;
    ULONG build;

    pNtBuildNumber = get_proc_address("NtBuildNumber");
    ok(!!pNtBuildNumber, "Could not get pointer to NtBuildNumber\n");

    PsGetVersion(NULL, NULL, &build, NULL);
    ok(*pNtBuildNumber == build, "Expected build number %lu, got %u\n", build, *pNtBuildNumber);
}

static void test_data_exports(void)
{
    SYSTEM_BASIC_INFORMATION sbi;
    void **pMmHighestUserAddress, **pMmUserProbeAddress;
    BOOLEAN *pKdDebuggerEnabled, *pKdDebuggerNotPresent, *pKdEnteredDebugger;
    CCHAR *pKeNumberProcessors;
    NTSTATUS (WINAPI *pZwQuerySystemInformation)(SYSTEM_INFORMATION_CLASS, void *, ULONG, ULONG *);
    NTSTATUS status;

    pZwQuerySystemInformation = get_proc_address("ZwQuerySystemInformation");
    ok(!!pZwQuerySystemInformation, "ZwQuerySystemInformation not found\n");
    if (!pZwQuerySystemInformation) return;

    status = pZwQuerySystemInformation(SystemBasicInformation, &sbi, sizeof(sbi), NULL);
    ok(!status, "got %#lx\n", status);

    pKeNumberProcessors = get_proc_address("KeNumberProcessors");
    ok(!!pKeNumberProcessors, "KeNumberProcessors not found\n");
    if (pKeNumberProcessors)
    {
        ok(*pKeNumberProcessors > 0, "got %d\n", *pKeNumberProcessors);
        ok(*pKeNumberProcessors == sbi.NumberOfProcessors, "got %d, expected %u\n",
                *pKeNumberProcessors, sbi.NumberOfProcessors);
    }

    pMmHighestUserAddress = get_proc_address("MmHighestUserAddress");
    ok(!!pMmHighestUserAddress, "MmHighestUserAddress not found\n");
    if (pMmHighestUserAddress)
        ok(*pMmHighestUserAddress == sbi.HighestUserAddress, "got %p, expected %p\n",
                *pMmHighestUserAddress, sbi.HighestUserAddress);

    pMmUserProbeAddress = get_proc_address("MmUserProbeAddress");
    ok(!!pMmUserProbeAddress, "MmUserProbeAddress not found\n");
    if (pMmUserProbeAddress)
        ok(*pMmUserProbeAddress == (char *)sbi.HighestUserAddress + 1, "got %p, expected %p\n",
                *pMmUserProbeAddress, (char *)sbi.HighestUserAddress + 1);

    /* The debugger state is exported as data. No kernel debugger is attached
     * when these tests run. */
    pKdDebuggerEnabled = get_proc_address("KdDebuggerEnabled");
    pKdDebuggerNotPresent = get_proc_address("KdDebuggerNotPresent");
    pKdEnteredDebugger = get_proc_address("KdEnteredDebugger");
    ok(!!pKdDebuggerEnabled, "KdDebuggerEnabled not found\n");
    ok(!!pKdDebuggerNotPresent, "KdDebuggerNotPresent not found\n");
    ok(!!pKdEnteredDebugger, "KdEnteredDebugger not found\n");
    if (pKdDebuggerEnabled && pKdDebuggerNotPresent)
    {
        ok(!*pKdDebuggerEnabled, "got %#x\n", *pKdDebuggerEnabled);
        ok(*pKdDebuggerNotPresent == TRUE, "got %#x\n", *pKdDebuggerNotPresent);
    }
    if (pKdEnteredDebugger) ok(!*pKdEnteredDebugger, "got %#x\n", *pKdEnteredDebugger);
}

static void test_query_modules(void)
{
    NTSTATUS (WINAPI *pZwQuerySystemInformation)(SYSTEM_INFORMATION_CLASS, void *, ULONG, ULONG *);
    void * (WINAPI *pRtlPcToFileHeader)(void *, void **);
    BOOL found_kernel = FALSE, found_driver = FALSE;
    const RTL_PROCESS_MODULE_INFORMATION_EX *infoex;
    void *kernel_base = NULL, *driver_base = NULL;
    ULONG size, ret_size, count, i;
    RTL_PROCESS_MODULES *modules;
    IMAGE_NT_HEADERS *nt;
    NTSTATUS status;
    char *buffer;

    pZwQuerySystemInformation = get_proc_address("ZwQuerySystemInformation");
    ok(!!pZwQuerySystemInformation, "ZwQuerySystemInformation not found\n");
    pRtlPcToFileHeader = get_proc_address("RtlPcToFileHeader");
    ok(!!pRtlPcToFileHeader, "RtlPcToFileHeader not found\n");
    if (!pZwQuerySystemInformation || !pRtlPcToFileHeader) return;

    pRtlPcToFileHeader(get_proc_address("IoCreateDevice"), &kernel_base);
    ok(!!kernel_base, "ntoskrnl.exe base not found\n");
    pRtlPcToFileHeader(test_query_modules, &driver_base);
    ok(!!driver_base, "driver base not found\n");
    if (!kernel_base || !driver_base) return;

    size = 0;
    status = pZwQuerySystemInformation(SystemModuleInformationEx, NULL, 0, &size);
    ok(status == STATUS_INFO_LENGTH_MISMATCH, "got %#lx\n", status);
    ok(size > sizeof(*infoex), "got size %lu\n", size);

    buffer = ExAllocatePool(PagedPool, size);
    ok(!!buffer, "failed to allocate %lu bytes\n", size);
    if (!buffer) return;

    ret_size = 0;
    status = pZwQuerySystemInformation(SystemModuleInformationEx, buffer, size - 1, &ret_size);
    ok(status == STATUS_INFO_LENGTH_MISMATCH, "got %#lx\n", status);
    ok(ret_size == size, "got size %lu, expected %lu\n", ret_size, size);

    memset(buffer, 0xcc, size);
    ret_size = 0;
    status = pZwQuerySystemInformation(SystemModuleInformationEx, buffer, size, &ret_size);
    ok(!status, "got %#lx\n", status);
    ok(ret_size == size, "got size %lu, expected %lu\n", ret_size, size);
    if (status)
    {
        ExFreePool(buffer);
        return;
    }

    infoex = (const void *)buffer;
    for (count = 0; (char *)infoex + sizeof(infoex->NextOffset) <= buffer + size && infoex->NextOffset; count++)
    {
        const RTL_PROCESS_MODULE_INFORMATION *module = &infoex->BaseInfo;
        const char *name = (const char *)module->Name + module->NameOffset;

        ok(module->LoadOrderIndex == count, "%lu: got index %u\n", count, module->LoadOrderIndex);
        ok(!!module->ImageBaseAddress, "%lu: got NULL base\n", count);
        ok(module->ImageSize, "%lu: got 0 size\n", count);

        if (!strcmp(name, "ntoskrnl.exe"))
        {
            found_kernel = TRUE;
            ok(module->ImageBaseAddress == kernel_base, "got ntoskrnl.exe base %p, expected %p\n",
                    module->ImageBaseAddress, kernel_base);
        }
        if (module->ImageBaseAddress == driver_base)
        {
            found_driver = TRUE;
            nt = (IMAGE_NT_HEADERS *)((char *)driver_base + ((IMAGE_DOS_HEADER *)driver_base)->e_lfanew);
            ok(module->ImageSize == nt->OptionalHeader.SizeOfImage, "got size %#lx, expected %#lx\n",
                    module->ImageSize, nt->OptionalHeader.SizeOfImage);
            ok(infoex->TimeDateStamp == nt->FileHeader.TimeDateStamp, "got timestamp %#lx, expected %#lx\n",
                    infoex->TimeDateStamp, nt->FileHeader.TimeDateStamp);
        }
        infoex = (const void *)((const char *)infoex + infoex->NextOffset);
    }
    ok((char *)infoex + sizeof(infoex->NextOffset) == buffer + size, "got size %lu, terminator at %Iu\n",
            size, (char *)infoex - buffer);
    ok(found_kernel, "ntoskrnl.exe not found\n");
    ok(found_driver, "test driver not found\n");

    /* SystemModuleInformation reports the same modules */
    size = 0;
    status = pZwQuerySystemInformation(SystemModuleInformation, NULL, 0, &size);
    ok(status == STATUS_INFO_LENGTH_MISMATCH, "got %#lx\n", status);
    modules = ExAllocatePool(PagedPool, size);
    ok(!!modules, "failed to allocate %lu bytes\n", size);
    if (modules)
    {
        status = pZwQuerySystemInformation(SystemModuleInformation, modules, size, NULL);
        ok(!status, "got %#lx\n", status);
        if (!status)
        {
            ok(modules->ModulesCount == count, "got %lu modules, expected %lu\n", modules->ModulesCount, count);
            infoex = (const void *)buffer;
            for (i = 0; i < min(modules->ModulesCount, count); i++)
            {
                const RTL_PROCESS_MODULE_INFORMATION *module = &modules->Modules[i];

                ok(module->ImageBaseAddress == infoex->BaseInfo.ImageBaseAddress, "%lu: got base %p, expected %p\n",
                        i, module->ImageBaseAddress, infoex->BaseInfo.ImageBaseAddress);
                ok(module->ImageSize == infoex->BaseInfo.ImageSize, "%lu: got size %#lx, expected %#lx\n",
                        i, module->ImageSize, infoex->BaseInfo.ImageSize);
                ok(!strcmp((const char *)module->Name, (const char *)infoex->BaseInfo.Name),
                        "%lu: got name %s, expected %s\n", i, module->Name, infoex->BaseInfo.Name);
                trace("%lu: %p-%p %s\n", i, module->ImageBaseAddress,
                        (char *)module->ImageBaseAddress + module->ImageSize, module->Name);
                infoex = (const void *)((const char *)infoex + infoex->NextOffset);
            }
        }
        ExFreePool(modules);
    }
    ExFreePool(buffer);
}

#ifdef __x86_64__
/* Reads of the kernel alias of the shared user data page. Wine emulates them;
 * the destination register must end up exactly as on a real processor. */
static void test_user_shared_data_access(void)
{
    const ULONG multiplier = *(const volatile ULONG *)0x7ffe0004; /* TickCountMultiplier */
    const void *alias = (const void *)0xfffff78000000004;
    ULONG64 reg;

    reg = ~(ULONG64)0;
    __asm__ volatile ("movl (%1), %k0" : "+r" (reg) : "r" (alias));
    ok(reg == multiplier, "mov: got %#I64x, expected %#lx\n", reg, multiplier);

    reg = ~(ULONG64)0;
    __asm__ volatile ("orl (%1), %k0" : "+r" (reg) : "r" (alias));
    ok(reg == 0xffffffff, "or: got %#I64x\n", reg);

    reg = ~(ULONG64)0;
    __asm__ volatile ("xorl (%1), %k0" : "+r" (reg) : "r" (alias));
    ok(reg == (ULONG)~multiplier, "xor: got %#I64x, expected %#lx\n", reg, (ULONG)~multiplier);

    reg = ~(ULONG64)0;
    __asm__ volatile ("movzwl (%1), %k0" : "+r" (reg) : "r" (alias));
    ok(reg == (multiplier & 0xffff), "movzx: got %#I64x, expected %#lx\n", reg, multiplier & 0xffff);

    reg = ~(ULONG64)0;
    __asm__ volatile ("movabsl 0xfffff78000000004, %%eax" : "+a" (reg));
    ok(reg == multiplier, "mov moffs: got %#I64x, expected %#lx\n", reg, multiplier);

    /* 16-bit and 8-bit destinations keep the upper bits */
    reg = ~(ULONG64)0;
    __asm__ volatile ("movw (%1), %w0" : "+r" (reg) : "r" (alias));
    ok(reg == (0xffffffffffff0000 | (multiplier & 0xffff)), "mov16: got %#I64x\n", reg);

    reg = ~(ULONG64)0;
    __asm__ volatile ("movb (%1), %b0" : "+r" (reg) : "r" (alias));
    ok(reg == (0xffffffffffffff00 | (multiplier & 0xff)), "mov8: got %#I64x\n", reg);

    /* 64-bit destination */
    reg = ~(ULONG64)0;
    __asm__ volatile ("movq (%1), %0" : "+r" (reg) : "r" (alias));
    ok(reg == *(const volatile ULONG64 *)0x7ffe0004, "mov64: got %#I64x\n", reg);
}

/* What driver code can observe about where and how it runs without calling
 * anything and without touching the objects it is given. A kernel-mode driver
 * runs in ring 0, and its code, stack, objects and pool are in system address
 * space, above MmHighestUserAddress. */
static void test_execution_context(void)
{
    void **pMmHighestUserAddress = get_proc_address("MmHighestUserAddress");
    unsigned int eax = 1, ebx = 0, ecx = 0, edx = 0;
    unsigned short cs, ss;
    ULONG_PTR limit, flags, self;
    void *pool, *export;
    int local;

    ok(!!pMmHighestUserAddress, "MmHighestUserAddress not found\n");
    if (!pMmHighestUserAddress) return;
    limit = (ULONG_PTR)*pMmHighestUserAddress;

    __asm__ volatile ("movw %%cs, %0" : "=r" (cs));
    __asm__ volatile ("movw %%ss, %0" : "=r" (ss));
    __asm__ volatile ("pushfq; popq %0" : "=r" (flags));
    __asm__ volatile ("movq %%gs:0x30, %0" : "=r" (self));
    __asm__ volatile ("cpuid" : "+a" (eax), "+b" (ebx), "+c" (ecx), "+d" (edx));
    trace("cs %#x, ss %#x, eflags %#Ix (IOPL %u), gs:[0x30] %p, hypervisor bit %u, highest user address %p\n",
            cs, ss, flags, (unsigned int)(flags >> 12) & 3, (void *)self, ecx >> 31, (void *)limit);

    todo_wine ok(!(cs & 3), "code runs at privilege level %u\n", cs & 3);
    todo_wine ok(!(ss & 3), "stack segment has privilege level %u\n", ss & 3);

    todo_wine ok((ULONG_PTR)test_execution_context > limit, "code %p is in user address space\n",
            test_execution_context);
    todo_wine ok((ULONG_PTR)&local > limit, "stack %p is in user address space\n", &local);
    todo_wine ok((ULONG_PTR)driver_obj > limit, "driver object %p is in user address space\n", driver_obj);

    pool = ExAllocatePool(NonPagedPool, 16);
    ok(!!pool, "failed to allocate pool\n");
    todo_wine ok((ULONG_PTR)pool > limit, "pool %p is in user address space\n", pool);
    ExFreePool(pool);

    export = get_proc_address("IoCreateDevice");
    ok(!!export, "IoCreateDevice not found\n");
    todo_wine ok((ULONG_PTR)export > limit, "ntoskrnl.exe export %p is in user address space\n", export);
}
#endif

static void WINAPI thread_proc(void *arg)
{
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void test_ob_reference(void)
{
    POBJECT_TYPE (WINAPI *pObGetObjectType)(void*);
    OBJECT_ATTRIBUTES attr = { sizeof(attr) };
    HANDLE event_handle, file_handle, file_handle2, thread_handle, handle;
    DISPATCHER_HEADER *header;
    FILE_OBJECT *file;
    void *obj1, *obj2;
    POBJECT_TYPE obj1_type;
    UNICODE_STRING pathU;
    IO_STATUS_BLOCK io;
    NTSTATUS status;

    pObGetObjectType = get_proc_address("ObGetObjectType");
    if (!pObGetObjectType)
        win_skip("ObGetObjectType not found\n");

    InitializeObjectAttributes(&attr, NULL, OBJ_KERNEL_HANDLE, NULL, NULL);
    status = ZwCreateEvent(&event_handle, SYNCHRONIZE, &attr, NotificationEvent, TRUE);
    ok(!status, "ZwCreateEvent failed: %#lx\n", status);

    RtlInitUnicodeString(&pathU, L"\\??\\C:\\windows\\winetest_ntoskrnl_file.tmp");
    attr.ObjectName = &pathU;
    attr.Attributes = OBJ_KERNEL_HANDLE | OBJ_CASE_INSENSITIVE;
    status = ZwCreateFile(&file_handle,  DELETE | FILE_WRITE_DATA | SYNCHRONIZE, &attr, &io, NULL, 0, 0, FILE_CREATE,
                          FILE_DELETE_ON_CLOSE | FILE_SYNCHRONOUS_IO_NONALERT, NULL, 0);
    ok(!status, "ZwCreateFile failed: %#lx\n", status);

    status = ZwDuplicateObject(NtCurrentProcess(), file_handle, NtCurrentProcess(), &file_handle2,
                               0, OBJ_KERNEL_HANDLE, DUPLICATE_SAME_ACCESS);
    ok(!status, "ZwDuplicateObject failed: %#lx\n", status);

    InitializeObjectAttributes(&attr, NULL, OBJ_KERNEL_HANDLE, NULL, NULL);
    status = PsCreateSystemThread(&thread_handle, SYNCHRONIZE, &attr, NULL, NULL, thread_proc, NULL);
    ok(!status, "PsCreateSystemThread returned: %#lx\n", status);

    status = ObReferenceObjectByHandle(NULL, SYNCHRONIZE, *pExEventObjectType, KernelMode, &obj1, NULL);
    ok(status == STATUS_INVALID_HANDLE, "ObReferenceObjectByHandle failed: %#lx\n", status);

    status = ObReferenceObjectByHandle(event_handle, SYNCHRONIZE, *pIoFileObjectType, KernelMode, &obj1, NULL);
    ok(status == STATUS_OBJECT_TYPE_MISMATCH, "ObReferenceObjectByHandle returned: %#lx\n", status);

    status = ObReferenceObjectByHandle(event_handle, SYNCHRONIZE, NULL, KernelMode, &obj1, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);

    if (pObGetObjectType)
    {
        obj1_type = pObGetObjectType(obj1);
        ok(obj1_type == *pExEventObjectType, "ObGetObjectType returned %p\n", obj1_type);
    }

    if (sizeof(void *) != 4) /* avoid dealing with fastcall */
    {
        ObfReferenceObject(obj1);
        ObDereferenceObject(obj1);
    }

    status = ObReferenceObjectByHandle(event_handle, SYNCHRONIZE, *pIoFileObjectType, KernelMode, &obj2, NULL);
    ok(status == STATUS_OBJECT_TYPE_MISMATCH, "ObReferenceObjectByHandle returned: %#lx\n", status);

    status = ObReferenceObjectByHandle(event_handle, SYNCHRONIZE, *pExEventObjectType, KernelMode, &obj2, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);
    ok(obj1 == obj2, "obj1 != obj2\n");

    ObDereferenceObject(obj2);

    status = ObReferenceObjectByHandle(event_handle, SYNCHRONIZE, NULL, KernelMode, &obj2, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);
    ok(obj1 == obj2, "obj1 != obj2\n");

    ObDereferenceObject(obj2);
    ObDereferenceObject(obj1);

    status = ObReferenceObjectByHandle(file_handle, SYNCHRONIZE, *pIoFileObjectType, KernelMode, &obj1, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);

    status = ObReferenceObjectByHandle(file_handle2, SYNCHRONIZE, *pIoFileObjectType, KernelMode, &obj2, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);
    ok(obj1 == obj2, "obj1 != obj2\n");

    file = obj1;
    ok(file->Type == 5, "Type = %u\n", file->Type);

    ObDereferenceObject(obj1);
    ObDereferenceObject(obj2);

    status = ObReferenceObjectByHandle(thread_handle, SYNCHRONIZE, *pPsThreadType, KernelMode, &obj1, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);

    status = ObReferenceObjectByHandle(thread_handle, SYNCHRONIZE, *pPsThreadType, KernelMode, &obj2, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);
    ok(obj1 == obj2, "obj1 != obj2\n");

    header = obj1;
    ok(header->Type == 6, "Type = %u\n", header->Type);

    status = wait_single(header, 0);
    ok(status == 0 || status == STATUS_TIMEOUT, "got %#lx\n", status);

    ObDereferenceObject(obj2);

    status = ObOpenObjectByPointer(obj1, OBJ_KERNEL_HANDLE, NULL, 0, NULL, KernelMode, &handle);
    ok(status == STATUS_SUCCESS, "ObOpenObjectByPointer failed: %#lx\n", status);

    status = ZwClose(handle);
    ok(!status, "ZwClose failed: %#lx\n", status);

    status = ObReferenceObjectByHandle(thread_handle, SYNCHRONIZE, *pPsThreadType, KernelMode, &obj2, NULL);
    ok(!status, "ObReferenceObjectByHandle failed: %#lx\n", status);
    ok(obj1 == obj2, "obj1 != obj2\n");
    ObDereferenceObject(obj2);

    status = ObOpenObjectByPointer(obj1, OBJ_KERNEL_HANDLE, NULL, 0, *pIoFileObjectType, KernelMode, &handle);
    ok(status == STATUS_OBJECT_TYPE_MISMATCH, "ObOpenObjectByPointer returned: %#lx\n", status);

    ObDereferenceObject(obj1);

    status = ZwClose(thread_handle);
    ok(!status, "ZwClose failed: %#lx\n", status);

    status = ZwClose(event_handle);
    ok(!status, "ZwClose failed: %#lx\n", status);

    status = ZwClose(file_handle);
    ok(!status, "ZwClose failed: %#lx\n", status);

    status = ZwClose(file_handle2);
    ok(!status, "ZwClose failed: %#lx\n", status);
}

/* Resolve these dynamically so that the test driver can load on older systems. */
static void (FASTCALL *pExInitializeRundownProtection)(EX_RUNDOWN_REF *);
static BOOLEAN (FASTCALL *pExAcquireRundownProtection)(EX_RUNDOWN_REF *);
static BOOLEAN (FASTCALL *pExAcquireRundownProtectionEx)(EX_RUNDOWN_REF *, ULONG);
static void (FASTCALL *pExReleaseRundownProtection)(EX_RUNDOWN_REF *);
static void (FASTCALL *pExReleaseRundownProtectionEx)(EX_RUNDOWN_REF *, ULONG);
static void (FASTCALL *pExWaitForRundownProtectionRelease)(EX_RUNDOWN_REF *);
static void (FASTCALL *pExRundownCompleted)(EX_RUNDOWN_REF *);
static void (FASTCALL *pExReInitializeRundownProtection)(EX_RUNDOWN_REF *);

#define RUNDOWN_THREADS 8
struct rundown_test_context
{
    EX_RUNDOWN_REF rundown;
    KEVENT started, done, run, release, ready[RUNDOWN_THREADS];
    LONG active, acquired, rejected;
    BOOLEAN wait_created;
};

struct rundown_worker_context
{
    struct rundown_test_context *context;
    unsigned int index;
};

static HANDLE create_rundown_thread(PKSTART_ROUTINE proc, void *arg)
{
    OBJECT_ATTRIBUTES attr;
    NTSTATUS status;
    HANDLE thread = NULL;

    InitializeObjectAttributes(&attr, NULL, OBJ_KERNEL_HANDLE, NULL, NULL);
    status = PsCreateSystemThread(&thread, THREAD_ALL_ACCESS, &attr, NULL, NULL, proc, arg);
    ok(!status, "PsCreateSystemThread failed: %#lx\n", status);
    return thread;
}

static BOOL join_rundown_thread(HANDLE thread)
{
    NTSTATUS status;

    if (!thread) return TRUE;
    status = wait_single_handle(thread, -5000 * 10000);
    ok(!status, "Rundown thread did not finish: %#lx\n", status);
    if (status)
    {
        /* Retaining thread data alone is insufficient: the callback must not
         * return into unloaded driver code if it wakes later. */
        driver_obj->DriverUnload = NULL;
        trace("Disabling driver unload because a rundown thread is still outstanding.\n");
    }
    ZwClose(thread);
    return !status;
}

static void WINAPI rundown_wait_thread(void *arg)
{
    struct rundown_test_context *context = arg;

    KeSetEvent(&context->started, IO_NO_INCREMENT, FALSE);
    pExWaitForRundownProtectionRelease(&context->rundown);
    KeSetEvent(&context->done, IO_NO_INCREMENT, FALSE);
    PsTerminateSystemThread(STATUS_SUCCESS);
}

/* Observe the public acquisition result, rather than depending on the internal
 * representation of an in-progress wait. The existing references stay held. */
static BOOL wait_for_rundown(EX_RUNDOWN_REF *rundown)
{
    LARGE_INTEGER delay;
    unsigned int i;

    delay.QuadPart = -10000;
    for (i = 0; i < 1000; ++i)
    {
        if (!pExAcquireRundownProtection(rundown)) return TRUE;
        pExReleaseRundownProtection(rundown);
        KeDelayExecutionThread(KernelMode, FALSE, &delay);
    }
    ok(0, "Acquisition remained possible after the waiter started\n");
    return FALSE;
}

static BOOL test_rundown_wait(struct rundown_test_context *context, ULONG references)
{
    HANDLE thread;
    BOOLEAN ret;
    NTSTATUS status;

    KeResetEvent(&context->started);
    KeResetEvent(&context->done);
    if (references)
    {
        ret = pExAcquireRundownProtectionEx(&context->rundown, references);
        ok(ret, "Failed to acquire %lu references\n", references);
        if (!ret) return FALSE;
    }
    thread = create_rundown_thread(rundown_wait_thread, context);
    if (!thread)
    {
        if (references) pExReleaseRundownProtectionEx(&context->rundown, references);
        return FALSE;
    }
    status = wait_single(&context->started, -5000 * 10000);
    ok(!status, "Waiter did not start: %#lx\n", status);
    if (references)
    {
        wait_for_rundown(&context->rundown);
        status = wait_single(&context->done, -50 * 10000);
        ok(status == STATUS_TIMEOUT, "Wait returned with references held: %#lx\n", status);
        ret = pExAcquireRundownProtectionEx(&context->rundown, 2);
        ok(!ret, "Ex acquisition succeeded after rundown began\n");
        if (ret) pExReleaseRundownProtectionEx(&context->rundown, 2);
        /* A partial release must not wake the waiter. */
        pExReleaseRundownProtectionEx(&context->rundown, references - 1);
        status = wait_single(&context->done, -50 * 10000);
        ok(status == STATUS_TIMEOUT, "Wait returned before the last release: %#lx\n", status);
        pExReleaseRundownProtection(&context->rundown);
    }
    if (!join_rundown_thread(thread)) return FALSE;
    ret = pExAcquireRundownProtection(&context->rundown);
    ok(!ret, "Acquisition succeeded after rundown finished\n");
    if (ret) pExReleaseRundownProtection(&context->rundown);
    return TRUE;
}

static void WINAPI rundown_acquire_thread(void *arg)
{
    struct rundown_worker_context *worker = arg;
    struct rundown_test_context *context = worker->context;
    BOOLEAN held, ret;
    NTSTATUS status;
    unsigned int phase, i;

    held = pExAcquireRundownProtection(&context->rundown);
    ok(held, "Worker %u failed its initial acquisition\n", worker->index);
    if (held) InterlockedIncrement(&context->active);
    for (phase = 0; phase < 2; ++phase)
    {
        for (i = 0; i < 1000; ++i)
        {
            ret = pExAcquireRundownProtectionEx(&context->rundown, 3);
            if (ret)
            {
                InterlockedExchangeAdd(&context->active, 3);
                InterlockedIncrement(&context->acquired);
                InterlockedExchangeAdd(&context->active, -3);
                pExReleaseRundownProtectionEx(&context->rundown, 2);
                pExReleaseRundownProtection(&context->rundown);
            }
            else
            {
                ok(phase, "Acquisition failed before rundown began\n");
                InterlockedIncrement(&context->rejected);
            }
        }
        if (!phase)
        {
            KeSetEvent(&context->ready[worker->index], IO_NO_INCREMENT, FALSE);
            status = wait_single(&context->run, -5000 * 10000);
            ok(!status, "Worker start timed out: %#lx\n", status);
        }
    }
    status = wait_single(&context->release, -5000 * 10000);
    ok(!status, "Worker release timed out: %#lx\n", status);
    if (context->wait_created)
    {
        ret = pExAcquireRundownProtection(&context->rundown);
        ok(!ret, "Worker %u acquired after rundown began\n", worker->index);
        if (ret) pExReleaseRundownProtection(&context->rundown);
        else InterlockedIncrement(&context->rejected);
    }
    if (held)
    {
        InterlockedDecrement(&context->active);
        pExReleaseRundownProtection(&context->rundown);
    }
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static BOOL test_rundown_contention(struct rundown_test_context *context,
        struct rundown_worker_context *workers)
{
    HANDLE threads[RUNDOWN_THREADS] = {0}, waiter;
    BOOL finished = TRUE;
    NTSTATUS status;
    unsigned int i;
    BOOLEAN ret;

    pExReInitializeRundownProtection(&context->rundown);
    KeResetEvent(&context->started);
    KeResetEvent(&context->done);
    ret = pExAcquireRundownProtection(&context->rundown);
    ok(ret, "Failed to acquire the main reference\n");
    if (!ret) return TRUE;
    for (i = 0; i < RUNDOWN_THREADS; ++i)
    {
        workers[i].context = context;
        workers[i].index = i;
        threads[i] = create_rundown_thread(rundown_acquire_thread, &workers[i]);
    }
    for (i = 0; i < RUNDOWN_THREADS; ++i)
    {
        if (!threads[i]) continue;
        status = wait_single(&context->ready[i], -5000 * 10000);
        ok(!status, "Worker %u did not become ready: %#lx\n", i, status);
    }
    waiter = create_rundown_thread(rundown_wait_thread, context);
    context->wait_created = !!waiter;
    if (waiter)
    {
        status = wait_single(&context->started, -5000 * 10000);
        ok(!status, "Waiter did not start: %#lx\n", status);
    }
    KeSetEvent(&context->run, IO_NO_INCREMENT, FALSE);
    if (waiter)
    {
        wait_for_rundown(&context->rundown);
        status = wait_single(&context->done, -50 * 10000);
        ok(status == STATUS_TIMEOUT, "Wait returned while workers held references: %#lx\n", status);
    }
    pExReleaseRundownProtection(&context->rundown);
    if (waiter && InterlockedCompareExchange(&context->active, 0, 0))
    {
        status = wait_single(&context->done, -50 * 10000);
        ok(status == STATUS_TIMEOUT, "Wait returned before worker releases: %#lx\n", status);
    }
    KeSetEvent(&context->release, IO_NO_INCREMENT, FALSE);
    for (i = 0; i < RUNDOWN_THREADS; ++i)
        if (!join_rundown_thread(threads[i])) finished = FALSE;
    if (!join_rundown_thread(waiter)) finished = FALSE;
    if (!finished) return FALSE;
    ok(!context->active, "%ld references remain after all threads finished\n", context->active);
    ok(context->acquired >= RUNDOWN_THREADS * 1000,
            "Only %ld acquisitions completed before teardown\n", context->acquired);
    if (waiter)
    {
        ok(context->rejected >= RUNDOWN_THREADS, "Only %ld post-rundown rejections\n", context->rejected);
        ret = pExAcquireRundownProtection(&context->rundown);
        ok(!ret, "Acquisition succeeded after concurrent rundown\n");
        if (ret) pExReleaseRundownProtection(&context->rundown);
    }
    return TRUE;
}

struct rundown_lifetime_context
{
    EX_RUNDOWN_REF *rundown;
    KEVENT started;
};

static void WINAPI rundown_free_thread(void *arg)
{
    struct rundown_lifetime_context *context = arg;
    EX_RUNDOWN_REF *rundown = context->rundown;

    KeSetEvent(&context->started, IO_NO_INCREMENT, FALSE);
    pExWaitForRundownProtectionRelease(rundown);
    /* The last releaser may still be returning from its release call. The
     * protected allocation must already be safe to destroy at this point. */
    ExFreePool(rundown);
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static BOOL test_rundown_lifetime(void)
{
    struct rundown_lifetime_context *context;
    EX_RUNDOWN_REF *rundown;
    unsigned int i;
    NTSTATUS status;
    HANDLE thread;
    BOOLEAN ret;

    for (i = 0; i < 8; ++i)
    {
        context = ExAllocatePool(NonPagedPool, sizeof(*context));
        rundown = ExAllocatePool(NonPagedPool, sizeof(*rundown));
        ok(context && rundown, "Failed to allocate lifetime test contexts\n");
        if (!context || !rundown)
        {
            if (context) ExFreePool(context);
            if (rundown) ExFreePool(rundown);
            return FALSE;
        }
        context->rundown = rundown;
        KeInitializeEvent(&context->started, NotificationEvent, FALSE);
        pExInitializeRundownProtection(rundown);
        ret = pExAcquireRundownProtection(rundown);
        ok(ret, "Lifetime test initial acquisition failed\n");
        if (!ret)
        {
            ExFreePool(rundown);
            ExFreePool(context);
            return FALSE;
        }
        thread = create_rundown_thread(rundown_free_thread, context);
        if (!thread)
        {
            pExReleaseRundownProtection(rundown);
            ExFreePool(rundown);
            ExFreePool(context);
            return FALSE;
        }
        status = wait_single(&context->started, -5000 * 10000);
        ok(!status, "Lifetime waiter did not start: %#lx\n", status);
        wait_for_rundown(rundown);
        pExReleaseRundownProtection(rundown);
        /* Never dereference rundown again: the waiter owns its destruction. */
        if (!join_rundown_thread(thread)) return FALSE;
        ExFreePool(context);
    }
    return TRUE;
}

static BOOL test_rundown(void)
{
    struct rundown_worker_context *workers;
    struct rundown_test_context *context;
    BOOLEAN ret;
    unsigned int i;

    pExInitializeRundownProtection = get_proc_address("ExInitializeRundownProtection");
    pExAcquireRundownProtection = get_proc_address("ExAcquireRundownProtection");
    pExAcquireRundownProtectionEx = get_proc_address("ExAcquireRundownProtectionEx");
    pExReleaseRundownProtection = get_proc_address("ExReleaseRundownProtection");
    pExReleaseRundownProtectionEx = get_proc_address("ExReleaseRundownProtectionEx");
    pExWaitForRundownProtectionRelease = get_proc_address("ExWaitForRundownProtectionRelease");
    pExRundownCompleted = get_proc_address("ExRundownCompleted");
    pExReInitializeRundownProtection = get_proc_address("ExReInitializeRundownProtection");
    if (!pExInitializeRundownProtection || !pExAcquireRundownProtection || !pExAcquireRundownProtectionEx
            || !pExReleaseRundownProtection || !pExReleaseRundownProtectionEx
            || !pExWaitForRundownProtectionRelease || !pExRundownCompleted || !pExReInitializeRundownProtection)
    {
        win_skip("Ordinary rundown protection exports are not all available.\n");
        return TRUE;
    }

    context = ExAllocatePool(NonPagedPool, sizeof(*context));
    workers = ExAllocatePool(NonPagedPool, RUNDOWN_THREADS * sizeof(*workers));
    ok(context && workers, "Failed to allocate rundown test contexts\n");
    if (!context || !workers)
    {
        if (context) ExFreePool(context);
        if (workers) ExFreePool(workers);
        return TRUE;
    }
    memset(context, 0, sizeof(*context));
    KeInitializeEvent(&context->started, NotificationEvent, FALSE);
    KeInitializeEvent(&context->done, NotificationEvent, FALSE);
    KeInitializeEvent(&context->run, NotificationEvent, FALSE);
    KeInitializeEvent(&context->release, NotificationEvent, FALSE);
    for (i = 0; i < RUNDOWN_THREADS; ++i)
        KeInitializeEvent(&context->ready[i], NotificationEvent, FALSE);

    memset(&context->rundown, 0xcc, sizeof(context->rundown));
    pExInitializeRundownProtection(&context->rundown);
    ret = pExAcquireRundownProtection(&context->rundown);
    ok(ret, "Initial acquisition failed\n");
    if (ret) pExReleaseRundownProtection(&context->rundown);
    if (!test_rundown_wait(context, 0)) return FALSE;
    /* Waiting again after completion must return, and completion stays closed. */
    if (!test_rundown_wait(context, 0)) return FALSE;
    pExRundownCompleted(&context->rundown);
    ret = pExAcquireRundownProtection(&context->rundown);
    ok(!ret, "Acquisition succeeded after ExRundownCompleted\n");
    if (ret) pExReleaseRundownProtection(&context->rundown);
    pExReInitializeRundownProtection(&context->rundown);
    if (!test_rundown_wait(context, 3)) return FALSE;
    if (!test_rundown_contention(context, workers)) return FALSE;

    /* If a bounded join above failed, retain the contexts: a still-running
     * kernel thread may reference them, so freeing would be unsafe. */
    ExFreePool(workers);
    ExFreePool(context);
    return test_rundown_lifetime();
}

static void check_resource_(int line, ERESOURCE *resource, ULONG exclusive_waiters,
        ULONG shared_waiters, BOOLEAN exclusive, ULONG shared_count)
{
    BOOLEAN ret;
    ULONG count;

    count = ExGetExclusiveWaiterCount(resource);
    ok_(__FILE__, line)(count == exclusive_waiters,
            "expected %lu exclusive waiters, got %lu\n", exclusive_waiters, count);
    count = ExGetSharedWaiterCount(resource);
    ok_(__FILE__, line)(count == shared_waiters,
            "expected %lu shared waiters, got %lu\n", shared_waiters, count);
    ret = ExIsResourceAcquiredExclusiveLite(resource);
    ok_(__FILE__, line)(ret == exclusive,
            "expected exclusive %u, got %u\n", exclusive, ret);
    count = ExIsResourceAcquiredSharedLite(resource);
    ok_(__FILE__, line)(count == shared_count,
            "expected shared %lu, got %lu\n", shared_count, count);
}
#define check_resource(a,b,c,d,e) check_resource_(__LINE__,a,b,c,d,e)

static KEVENT resource_shared_ready, resource_shared_done, resource_exclusive_ready, resource_exclusive_done;

static void WINAPI resource_shared_thread(void *arg)
{
    ERESOURCE *resource = arg;
    BOOLEAN ret;

    check_resource(resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceSharedLite(resource, TRUE);
    ok(ret == TRUE, "got ret %u\n", ret);

    check_resource(resource, 0, 0, FALSE, 1);

    KeSetEvent(&resource_shared_ready, IO_NO_INCREMENT, FALSE);
    KeWaitForSingleObject(&resource_shared_done, Executive, KernelMode, FALSE, NULL);

    ExReleaseResourceForThreadLite(resource, (ULONG_PTR)PsGetCurrentThread());

    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void WINAPI resource_exclusive_thread(void *arg)
{
    ERESOURCE *resource = arg;
    BOOLEAN ret;

    check_resource(resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceExclusiveLite(resource, TRUE);
    ok(ret == TRUE, "got ret %u\n", ret);

    check_resource(resource, 0, 0, TRUE, 1);

    KeSetEvent(&resource_exclusive_ready, IO_NO_INCREMENT, FALSE);
    KeWaitForSingleObject(&resource_exclusive_done, Executive, KernelMode, FALSE, NULL);

    ExReleaseResourceForThreadLite(resource, (ULONG_PTR)PsGetCurrentThread());

    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void test_resource(void)
{
    ERESOURCE resource;
    NTSTATUS status;
    BOOLEAN ret;
    HANDLE thread, thread2;

    memset(&resource, 0xcc, sizeof(resource));

    status = ExInitializeResourceLite(&resource);
    ok(status == STATUS_SUCCESS, "got status %#lx\n", status);
    check_resource(&resource, 0, 0, FALSE, 0);

    KeEnterCriticalRegion();

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, TRUE, 1);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, TRUE, 2);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, TRUE, 3);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, TRUE, 2);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, TRUE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 2);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 2);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedStarveExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedWaitForExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    /* Do not acquire the resource ourselves, but spawn a shared thread holding it. */

    KeInitializeEvent(&resource_shared_ready, SynchronizationEvent, FALSE);
    KeInitializeEvent(&resource_shared_done, SynchronizationEvent, FALSE);
    thread = create_thread(resource_shared_thread, &resource);
    KeWaitForSingleObject(&resource_shared_ready, Executive, KernelMode, FALSE, NULL);
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedStarveExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedWaitForExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    check_resource(&resource, 0, 0, FALSE, 0);

    KeSetEvent(&resource_shared_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread);
    check_resource(&resource, 0, 0, FALSE, 0);

    /* Acquire the resource as exclusive, and then spawn a shared thread. */

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, TRUE, 1);

    thread = create_thread(resource_shared_thread, &resource);
    sleep();
    check_resource(&resource, 0, 1, TRUE, 1);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 1, TRUE, 2);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    KeWaitForSingleObject(&resource_shared_ready, Executive, KernelMode, FALSE, NULL);
    KeSetEvent(&resource_shared_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread);
    check_resource(&resource, 0, 0, FALSE, 0);

    /* Do not acquire the resource ourselves, but spawn an exclusive thread holding it. */

    KeInitializeEvent(&resource_exclusive_ready, SynchronizationEvent, FALSE);
    KeInitializeEvent(&resource_exclusive_done, SynchronizationEvent, FALSE);
    thread = create_thread(resource_exclusive_thread, &resource);
    KeWaitForSingleObject(&resource_exclusive_ready, Executive, KernelMode, FALSE, NULL);
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedStarveExclusive(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 0);

    ret = ExAcquireSharedWaitForExclusive(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 0);

    KeSetEvent(&resource_exclusive_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread);
    check_resource(&resource, 0, 0, FALSE, 0);

    /* Acquire the resource as shared, and then spawn an exclusive waiter. */

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 0, 0, FALSE, 1);

    thread = create_thread(resource_exclusive_thread, &resource);
    sleep();
    check_resource(&resource, 1, 0, FALSE, 1);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 2);
    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());

    ret = ExAcquireSharedStarveExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 2);
    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());

    ret = ExAcquireSharedWaitForExclusive(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 1);

    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());
    KeWaitForSingleObject(&resource_exclusive_ready, Executive, KernelMode, FALSE, NULL);
    KeSetEvent(&resource_exclusive_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread);
    check_resource(&resource, 0, 0, FALSE, 0);

    /* Spawn a shared and then exclusive waiter. */

    KeInitializeEvent(&resource_shared_ready, SynchronizationEvent, FALSE);
    KeInitializeEvent(&resource_shared_done, SynchronizationEvent, FALSE);
    thread = create_thread(resource_shared_thread, &resource);
    KeWaitForSingleObject(&resource_shared_ready, Executive, KernelMode, FALSE, NULL);
    check_resource(&resource, 0, 0, FALSE, 0);

    thread2 = create_thread(resource_exclusive_thread, &resource);
    sleep();
    check_resource(&resource, 1, 0, FALSE, 0);

    ret = ExAcquireResourceExclusiveLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 0);

    ret = ExAcquireResourceSharedLite(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 0);

    ret = ExAcquireSharedStarveExclusive(&resource, FALSE);
    ok(ret == TRUE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 1);
    ExReleaseResourceForThreadLite(&resource, (ULONG_PTR)PsGetCurrentThread());

    ret = ExAcquireSharedWaitForExclusive(&resource, FALSE);
    ok(ret == FALSE, "got ret %u\n", ret);
    check_resource(&resource, 1, 0, FALSE, 0);

    KeSetEvent(&resource_shared_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread);
    KeWaitForSingleObject(&resource_exclusive_ready, Executive, KernelMode, FALSE, NULL);
    KeSetEvent(&resource_exclusive_done, IO_NO_INCREMENT, FALSE);
    join_thread(thread2);
    check_resource(&resource, 0, 0, FALSE, 0);

    KeLeaveCriticalRegion();

    status = ExDeleteResourceLite(&resource);
    ok(status == STATUS_SUCCESS, "got status %#lx\n", status);
}

static void test_lookup_thread(void)
{
    NTSTATUS status;
    PETHREAD thread = NULL;

    status = PsLookupThreadByThreadId(PsGetCurrentThreadId(), &thread);
    ok(!status, "PsLookupThreadByThreadId failed: %#lx\n", status);
    ok((PKTHREAD)thread == KeGetCurrentThread(), "thread != KeGetCurrentThread\n");
    if (thread) ObDereferenceObject(thread);

    status = PsLookupThreadByThreadId(NULL, &thread);
    ok(status == STATUS_INVALID_CID || broken(status == STATUS_INVALID_PARAMETER) /* winxp */,
       "PsLookupThreadByThreadId returned %#lx\n", status);
}

static void test_stack_limits(void)
{
    ULONG_PTR low = 0, high = 0;

    IoGetStackLimits(&low, &high);
    ok(low, "low = 0\n");
    ok(low < high, "low >= high\n");
    ok(low < (ULONG_PTR)&low && (ULONG_PTR)&low < high, "stack variable is not in stack limits\n");
}

static unsigned int got_completion, completion_lower_pending, completion_upper_pending;

static NTSTATUS WINAPI completion_cb(DEVICE_OBJECT *device, IRP *irp, void *context)
{
    IO_STACK_LOCATION *stack = IoGetCurrentIrpStackLocation(irp);
    ok(device == context, "Got device %p; expected %p.\n", device, context);

    if (device == upper_device)
    {
        ok(irp->PendingReturned == completion_lower_pending, "Got PendingReturned %u, expected %u.\n",
                irp->PendingReturned, completion_lower_pending);

        ok(irp->CurrentLocation == 2, "Got current location %u.\n", irp->CurrentLocation);
        ok(stack->Control == (SL_INVOKE_ON_CANCEL | SL_INVOKE_ON_ERROR | SL_INVOKE_ON_SUCCESS),
                "Got control flags %#x.\n", stack->Control);
        stack = IoGetNextIrpStackLocation(irp);
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);
        stack = irp->Tail.Overlay.CurrentStackLocation + 1; /* previous location */
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);

        if (irp->PendingReturned && completion_upper_pending)
            IoMarkIrpPending(irp);
    }
    else
    {
        ok(irp->PendingReturned == completion_upper_pending, "Got PendingReturned %u, expected %u.\n",
                irp->PendingReturned, completion_upper_pending);

        ok(irp->CurrentLocation == 3, "Got current location %u.\n", irp->CurrentLocation);
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);
        stack = IoGetNextIrpStackLocation(irp);
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);
        stack = irp->Tail.Overlay.CurrentStackLocation - 2; /* lowest location */
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);
    }

    ++got_completion;
    return STATUS_SUCCESS;
}

static void test_completion(void)
{
    IO_STATUS_BLOCK io;
    NTSTATUS ret;
    KEVENT event;
    IRP *irp;

    completion_lower_pending = completion_upper_pending = FALSE;

    KeInitializeEvent(&event, NotificationEvent, FALSE);

    irp = IoBuildDeviceIoControlRequest(IOCTL_WINETEST_COMPLETION, upper_device,
            NULL, 0, NULL, 0, FALSE, &event, &io);
    IoSetCompletionRoutine(irp, completion_cb, NULL, TRUE, TRUE, TRUE);
    ret = IoCallDriver(upper_device, irp);
    ok(ret == STATUS_SUCCESS, "IoCallDriver returned %#lx\n", ret);
    ok(got_completion == 2, "got %u calls to completion routine\n", got_completion);

    completion_lower_pending = TRUE;
    got_completion = 0;

    irp = IoBuildDeviceIoControlRequest(IOCTL_WINETEST_COMPLETION, upper_device,
            NULL, 0, NULL, 0, FALSE, &event, &io);
    IoSetCompletionRoutine(irp, completion_cb, NULL, TRUE, TRUE, TRUE);
    ret = IoCallDriver(upper_device, irp);
    ok(ret == STATUS_PENDING, "IoCallDriver returned %#lx\n", ret);
    ok(!got_completion, "got %u calls to completion routine\n", got_completion);

    ok(irp->CurrentLocation == 1, "Got current location %u.\n", irp->CurrentLocation);
    ok(!irp->PendingReturned, "Got pending flag %u.\n", irp->PendingReturned);

    irp->IoStatus.Status = STATUS_SUCCESS;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(got_completion == 2, "got %u calls to completion routine\n", got_completion);

    completion_upper_pending = TRUE;
    got_completion = 0;

    irp = IoBuildDeviceIoControlRequest(IOCTL_WINETEST_COMPLETION, upper_device,
            NULL, 0, NULL, 0, FALSE, &event, &io);
    IoSetCompletionRoutine(irp, completion_cb, NULL, TRUE, TRUE, TRUE);
    ret = IoCallDriver(upper_device, irp);
    ok(ret == STATUS_PENDING, "IoCallDriver returned %#lx\n", ret);
    ok(!got_completion, "got %u calls to completion routine\n", got_completion);

    ok(irp->CurrentLocation == 1, "Got current location %u.\n", irp->CurrentLocation);
    ok(!irp->PendingReturned, "Got pending flag %u.\n", irp->PendingReturned);

    irp->IoStatus.Status = STATUS_SUCCESS;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    ok(got_completion == 2, "got %u calls to completion routine\n", got_completion);
}

static void test_IoAttachDeviceToDeviceStack(void)
{
    DEVICE_OBJECT *dev1, *dev2, *dev3, *ret;
    NTSTATUS status;

    status = IoCreateDevice(driver_obj, 0, NULL, FILE_DEVICE_UNKNOWN,
            FILE_DEVICE_SECURE_OPEN, FALSE, &dev1);
    ok(status == STATUS_SUCCESS, "IoCreateDevice failed\n");
    status = IoCreateDevice(driver_obj, 0, NULL, FILE_DEVICE_UNKNOWN,
            FILE_DEVICE_SECURE_OPEN, FALSE, &dev2);
    ok(status == STATUS_SUCCESS, "IoCreateDevice failed\n");
    status = IoCreateDevice(driver_obj, 0, NULL, FILE_DEVICE_UNKNOWN,
            FILE_DEVICE_SECURE_OPEN, FALSE, &dev3);
    ok(status == STATUS_SUCCESS, "IoCreateDevice failed\n");

    /* TODO: initialize devices properly */
    dev1->Flags &= ~DO_DEVICE_INITIALIZING;
    dev2->Flags &= ~DO_DEVICE_INITIALIZING;

    ret = IoAttachDeviceToDeviceStack(dev2, dev1);
    ok(ret == dev1, "IoAttachDeviceToDeviceStack returned %p, expected %p\n", ret, dev1);
    ok(dev1->AttachedDevice == dev2, "dev1->AttachedDevice = %p, expected %p\n",
            dev1->AttachedDevice, dev2);
    ok(!dev2->AttachedDevice, "dev2->AttachedDevice = %p\n", dev2->AttachedDevice);
    ok(dev1->StackSize == 1, "dev1->StackSize = %d\n", dev1->StackSize);
    ok(dev2->StackSize == 2, "dev2->StackSize = %d\n", dev2->StackSize);

    ret = IoAttachDeviceToDeviceStack(dev3, dev1);
    ok(ret == dev2, "IoAttachDeviceToDeviceStack returned %p, expected %p\n", ret, dev2);
    ok(dev1->AttachedDevice == dev2, "dev1->AttachedDevice = %p, expected %p\n",
            dev1->AttachedDevice, dev2);
    ok(dev2->AttachedDevice == dev3, "dev2->AttachedDevice = %p, expected %p\n",
            dev2->AttachedDevice, dev3);
    ok(!dev3->AttachedDevice, "dev3->AttachedDevice = %p\n", dev3->AttachedDevice);
    ok(dev1->StackSize == 1, "dev1->StackSize = %d\n", dev1->StackSize);
    ok(dev2->StackSize == 2, "dev2->StackSize = %d\n", dev2->StackSize);
    ok(dev3->StackSize == 3, "dev3->StackSize = %d\n", dev3->StackSize);

    IoDetachDevice(dev1);
    ok(!dev1->AttachedDevice, "dev1->AttachedDevice = %p\n", dev1->AttachedDevice);
    ok(dev2->AttachedDevice == dev3, "dev2->AttachedDevice = %p\n", dev2->AttachedDevice);

    IoDetachDevice(dev2);
    ok(!dev2->AttachedDevice, "dev2->AttachedDevice = %p\n", dev2->AttachedDevice);
    ok(dev1->StackSize == 1, "dev1->StackSize = %d\n", dev1->StackSize);
    ok(dev2->StackSize == 2, "dev2->StackSize = %d\n", dev2->StackSize);
    ok(dev3->StackSize == 3, "dev3->StackSize = %d\n", dev3->StackSize);

    IoDeleteDevice(dev1);
    IoDeleteDevice(dev2);
    IoDeleteDevice(dev3);
}

static void test_object_name(void)
{
    static const WCHAR event_nameW[] = L"\\wine_test_event";
    static const WCHAR device_nameW[] = L"\\Device\\WineTestDriver";
    char buffer[1024];
    OBJECT_NAME_INFORMATION *name = (OBJECT_NAME_INFORMATION *)buffer;
    OBJECT_ATTRIBUTES attr;
    UNICODE_STRING string;
    ULONG ret_size;
    HANDLE handle;
    KEVENT *event;
    NTSTATUS ret;

    ret_size = 0;
    ret = ObQueryNameString(lower_device, name, 0, &ret_size);
    ok(ret == STATUS_INFO_LENGTH_MISMATCH, "got status %#lx\n", ret);
    ok(ret_size == sizeof(*name) + sizeof(device_nameW), "got size %lu\n", ret_size);

    ret_size = 0;
    ret = ObQueryNameString(lower_device, name, sizeof(buffer), &ret_size);
    ok(!ret, "got status %#lx\n", ret);
    ok(!wcscmp(name->Name.Buffer, device_nameW), "got name %ls\n", name->Name.Buffer);
    ok(ret_size == sizeof(*name) + sizeof(device_nameW), "got size %lu\n", ret_size);
    ok(name->Name.Length == wcslen(device_nameW) * sizeof(WCHAR), "got length %u\n", name->Name.Length);
    ok(name->Name.MaximumLength == sizeof(device_nameW), "got maximum length %u\n", name->Name.MaximumLength);

    event = IoCreateSynchronizationEvent(NULL, &handle);
    ok(!!event, "failed to create event\n");

    ret_size = 0;
    ret = ObQueryNameString(event, name, sizeof(buffer), &ret_size);
    ok(!ret, "got status %#lx\n", ret);
    ok(!name->Name.Buffer, "got name %ls\n", name->Name.Buffer);
    ok(ret_size == sizeof(*name), "got size %lu\n", ret_size);
    ok(!name->Name.Length, "got length %u\n", name->Name.Length);
    ok(!name->Name.MaximumLength, "got maximum length %u\n", name->Name.MaximumLength);

    ret = ZwClose(handle);
    ok(!ret, "got status %#lx\n", ret);

    RtlInitUnicodeString(&string, event_nameW);
    InitializeObjectAttributes(&attr, &string, OBJ_KERNEL_HANDLE, NULL, NULL);
    ret = ZwCreateEvent(&handle, 0, &attr, NotificationEvent, TRUE);
    ok(!ret, "got status %#lx\n", ret);
    ret = ObReferenceObjectByHandle(handle, 0, *pExEventObjectType, KernelMode, (void **)&event, NULL);
    ok(!ret, "got status %#lx\n", ret);

    ret_size = 0;
    ret = ObQueryNameString(event, name, sizeof(buffer), &ret_size);
    ok(!ret, "got status %#lx\n", ret);
    ok(!wcscmp(name->Name.Buffer, event_nameW), "got name %ls\n", name->Name.Buffer);
    ok(ret_size == sizeof(*name) + sizeof(event_nameW), "got size %lu\n", ret_size);
    ok(name->Name.Length == wcslen(event_nameW) * sizeof(WCHAR), "got length %u\n", name->Name.Length);
    ok(name->Name.MaximumLength == sizeof(event_nameW), "got maximum length %u\n", name->Name.MaximumLength);

    ObDereferenceObject(event);
    ret = ZwClose(handle);
    ok(!ret, "got status %#lx\n", ret);

    ret_size = 0;
    ret = ObQueryNameString(KeGetCurrentThread(), name, sizeof(buffer), &ret_size);
    ok(!ret, "got status %#lx\n", ret);
    ok(!name->Name.Buffer, "got name %ls\n", name->Name.Buffer);
    ok(ret_size == sizeof(*name), "got size %lu\n", ret_size);
    ok(!name->Name.Length, "got length %u\n", name->Name.Length);
    ok(!name->Name.MaximumLength, "got maximum length %u\n", name->Name.MaximumLength);

    ret_size = 0;
    ret = ObQueryNameString(IoGetCurrentProcess(), name, sizeof(buffer), &ret_size);
    ok(!ret, "got status %#lx\n", ret);
    ok(!name->Name.Buffer, "got name %ls\n", name->Name.Buffer);
    ok(ret_size == sizeof(*name), "got size %lu\n", ret_size);
    ok(!name->Name.Length, "got length %u\n", name->Name.Length);
    ok(!name->Name.MaximumLength, "got maximum length %u\n", name->Name.MaximumLength);
}

static PIO_WORKITEM work_item;

static void WINAPI main_test_task(DEVICE_OBJECT *device, void *context)
{
    IRP *irp = context;

    test_current_thread(TRUE);
    test_critical_region(FALSE);
    test_call_driver(device);
    test_cancel_irp(device);
    test_stack_limits();
    test_completion();

    irp->IoStatus.Status = STATUS_SUCCESS;
    irp->IoStatus.Information = 0;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
}

#if defined(__i386__) || defined(__x86_64__)
static void test_executable_pool(void)
{
    static const unsigned char bytes[] =
            { 0xb8, 0xef, 0xbe, 0xad, 0xde, 0xc3 }; /* mov $0xdeadbeef,%eax ; ret */
    static const ULONG tag = 0x74736574; /* test */
    int (*func)(void);
    int ret;

    func = ExAllocatePoolWithTag(NonPagedPool, sizeof(bytes), tag);
    ok(!!func, "Got NULL memory.\n");

    memcpy(func, bytes, sizeof(bytes));
    ret = func();
    ok(ret == 0xdeadbeef, "Got %#x.\n", ret);

    ExFreePoolWithTag(func, tag);
}
#endif

struct kernel_memory_worker_context
{
    KEVENT done;
    volatile LONG failed;
    unsigned int index;
};

static PVOID (WINAPI *pExAllocatePool2)(POOL_FLAGS, SIZE_T, ULONG);
static NTSTATUS (WINAPI *pZwQueryVirtualMemory)(HANDLE, const void *, MEMORY_INFORMATION_CLASS,
        void *, SIZE_T, SIZE_T *);

#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
LONG WINAPI kernel_memory_nx_filter(EXCEPTION_POINTERS *exception, void *frame)
{
    const EXCEPTION_RECORD *record = exception->ExceptionRecord;
    const void *target = *(void **)((char *)frame + 32);

    return record->ExceptionCode == STATUS_ACCESS_VIOLATION && record->NumberParameters >= 2
            && record->ExceptionInformation[0] == 8
            && record->ExceptionInformation[1] == (ULONG_PTR)target
            && record->ExceptionAddress == target
            ? EXCEPTION_EXECUTE_HANDLER : EXCEPTION_CONTINUE_SEARCH;
}

NTSTATUS WINAPI kernel_memory_execute_nx(void *address);
__ASM_GLOBAL_FUNC(kernel_memory_execute_nx,
    "subq $40,%rsp\n\t"
    ".seh_stackalloc 40\n\t"
    ".seh_endprologue\n"
    "movq %rcx,32(%rsp)\n\t"
    ".Lkmem_call_begin:\n\t"
    "call *%rcx\n"
    /* The return PC must precede the epilogue so the caller's frame handler
     * participates when the indirect target faults. Successful execution
     * returns STATUS_SUCCESS, independently of the target's return value. */
    "xorl %eax,%eax\n\t"
    ".Lkmem_call_end:\n\t"
    "addq $40,%rsp\n\t"
    "ret\n\t"
    ".Lkmem_call_recover:\n\t"
    "movl $0xc0000005,%eax\n\t"
    "addq $40,%rsp\n\t"
    "ret\n\t"
    ".seh_handler __C_specific_handler,@except\n\t"
    ".seh_handlerdata\n\t"
    ".long 1\n\t"
    ".rva .Lkmem_call_begin,.Lkmem_call_end,kernel_memory_nx_filter,.Lkmem_call_recover\n\t"
    ".text");
#endif

static void test_kernel_memory_mapping(const void *ptr, const char *name)
{
    MEMORY_BASIC_INFORMATION info;
    SIZE_T returned;
    NTSTATUS status;

    if (!ptr)
    {
        ok(FALSE, "%s address is NULL\n", name);
        return;
    }
    if (!pZwQueryVirtualMemory)
    {
        win_skip("ZwQueryVirtualMemory is unavailable; mapping type for %s was not checked.\n", name);
        return;
    }

    memset(&info, 0, sizeof(info));
    status = pZwQueryVirtualMemory((HANDLE)(LONG_PTR)-1, ptr, MemoryBasicInformation,
            &info, sizeof(info), &returned);
    ok(!status, "ZwQueryVirtualMemory(%s) failed: %#lx\n", name, status);
    if (!status)
    {
        ok(returned == sizeof(info), "ZwQueryVirtualMemory(%s) returned %Iu bytes\n", name, returned);
        ok(info.State == MEM_COMMIT, "%s state is %#lx\n", name, info.State);
        ok(info.Type == MEM_MAPPED, "%s is not backed by a mapped section (type %#lx)\n", name, info.Type);
    }
}

static void WINAPI kernel_memory_worker(void *arg)
{
    struct kernel_memory_worker_context *context = arg;
    unsigned int i, j;
    BYTE *ptr;

    for (i = 0; i < 250; ++i)
    {
        SIZE_T size = 1 + ((i * 37 + context->index * 19) % 511);

        ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, size, 0x6d656d4b);
        if (!ptr)
        {
            InterlockedExchange(&context->failed, 1);
            break;
        }
        for (j = 0; j < size; ++j) ptr[j] = (BYTE)(context->index ^ i ^ j);
        for (j = 0; j < size; ++j)
            if (ptr[j] != (BYTE)(context->index ^ i ^ j)) InterlockedExchange(&context->failed, 1);
        ExFreePoolWithTag(ptr, 0x6d656d4b);
    }

    KeSetEvent(&context->done, IO_NO_INCREMENT, FALSE);
    PsTerminateSystemThread(STATUS_SUCCESS);
}

static void test_shared_kernel_memory(IRP *request_irp, DEVICE_OBJECT *device)
{
    static const unsigned char code[] = {0xb8, 0xef, 0xbe, 0xad, 0xde, 0xc3};
    static const ULONG tag = 0x6d656d4b; /* Kmem */
    struct kernel_memory_worker_context *workers;
    HANDLE threads[4] = {0};
    BYTE *ptr, *again, *blocks[128];
    SIZE_T sizes[] = {1, 7, 16, 128, 1024};
    unsigned int i, j, allocated = 0;
    NTSTATUS status;
    int (*func)(void);
    BOOL workers_finished = TRUE;
    IRP *allocated_irp;
    MDL *allocated_mdl;

    pExAllocatePool2 = get_proc_address("ExAllocatePool2");
    ok(!!pExAllocatePool2, "ExAllocatePool2 is unavailable\n");
    if (!pExAllocatePool2) return;

    pZwQueryVirtualMemory = get_proc_address("ZwQueryVirtualMemory");
    test_kernel_memory_mapping(request_irp->AssociatedIrp.SystemBuffer, "IRP system buffer");
    test_kernel_memory_mapping(request_irp, "IOCTL IRP");
    test_kernel_memory_mapping(device, "device object");
    test_kernel_memory_mapping(driver_obj, "driver object");

    ptr = ExAllocatePoolWithTag(NonPagedPool, 48, tag);
    ok(!!ptr, "Legacy nonpaged pool wrapper failed to allocate\n");
    if (ptr)
    {
        test_kernel_memory_mapping(ptr, "legacy nonpaged pool allocation");
        ExFreePoolWithTag(ptr, tag);
    }

    ptr = ExAllocatePool(NonPagedPool, 32);
    ok(!!ptr, "Legacy untagged pool wrapper failed to allocate\n");
    if (ptr) ExFreePool(ptr);

    allocated_irp = IoAllocateIrp(1, FALSE);
    ok(!!allocated_irp, "IoAllocateIrp failed in shared-memory test\n");
    if (allocated_irp)
    {
        test_kernel_memory_mapping(allocated_irp, "allocated IRP");
        IoFreeIrp(allocated_irp);
    }

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, 4096, tag);
    ok(!!ptr, "Failed to allocate MDL test buffer\n");
    if (ptr)
    {
        allocated_mdl = IoAllocateMdl(ptr, 4096, FALSE, FALSE, NULL);
        ok(!!allocated_mdl, "IoAllocateMdl failed in shared-memory test\n");
        if (allocated_mdl)
        {
            test_kernel_memory_mapping(allocated_mdl, "allocated MDL");
            IoFreeMdl(allocated_mdl);
        }
        ExFreePoolWithTag(ptr, tag);
    }

    ok(!pExAllocatePool2(0, 16, tag), "Zero pool flags unexpectedly allocated memory\n");
    ok(!pExAllocatePool2(POOL_FLAG_NON_PAGED, 0, tag), "Zero-size pool allocation unexpectedly succeeded\n");
    ok(!pExAllocatePool2(POOL_FLAG_NON_PAGED, 16, 0), "Zero-tag pool allocation unexpectedly succeeded\n");
    ok(!pExAllocatePool2(POOL_FLAG_NON_PAGED | POOL_FLAG_USE_QUOTA, 16, tag),
            "Unsupported quota pool flag unexpectedly allocated memory\n");
    ok(!pExAllocatePool2(POOL_FLAG_NON_PAGED | POOL_FLAG_SESSION, 16, tag),
            "Unsupported session pool flag unexpectedly allocated memory\n");
    ok(!ExAllocatePoolWithTag((POOL_TYPE)32, 16, tag), "Unsupported legacy pool type unexpectedly allocated memory\n");

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, 128, tag);
    ok(!!ptr, "Failed to allocate ordinary nonpaged pool\n");
    if (ptr)
    {
        test_kernel_memory_mapping(ptr, "nonpaged pool allocation");
        for (i = 0; i < 128; ++i) ok(!ptr[i], "Default pool2 allocation byte %u is %#x, expected zero\n", i, ptr[i]);
        memset(ptr, 0xa5, 128);
        ExFreePoolWithTag(ptr, tag);

        again = pExAllocatePool2(POOL_FLAG_NON_PAGED, 128, tag);
        ok(!!again, "Failed to reallocate ordinary nonpaged pool\n");
        if (again)
        {
            for (i = 0; i < 128; ++i)
                ok(!again[i], "Reallocated pool2 byte %u is %#x, expected zero\n", i, again[i]);
            ExFreePoolWithTag(again, tag);
        }
    }

    ptr = pExAllocatePool2(POOL_FLAG_PAGED, 64, tag);
    ok(!!ptr, "Failed to allocate paged pool2 memory\n");
    if (ptr)
    {
        test_kernel_memory_mapping(ptr, "paged pool allocation");
        ExFreePoolWithTag(ptr, tag);
    }

#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, sizeof(code), tag);
    ok(!!ptr, "Failed to allocate NX pool2 memory\n");
    if (ptr)
    {
        memcpy(ptr, code, sizeof(code));
        status = kernel_memory_execute_nx(ptr);
        ok(status == STATUS_ACCESS_VIOLATION, "NX pool execution returned %#lx instead of an access violation\n", status);
        ExFreePoolWithTag(ptr, tag);
    }
#else
    win_skip("Guarded NX execution fixture requires native x64 SEH.\n");
#endif

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED | POOL_FLAG_CACHE_ALIGNED, 65, tag);
    ok(!!ptr, "Failed to allocate cache-aligned pool\n");
    if (ptr)
    {
        ok(!((ULONG_PTR)ptr & 63), "Cache-aligned allocation %p is not 64-byte aligned\n", ptr);
        ExFreePoolWithTag(ptr, tag);
    }

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, 4096, tag);
    ok(!!ptr, "Failed to allocate page-sized pool\n");
    if (ptr)
    {
        ok(!((ULONG_PTR)ptr & 4095), "Page-sized allocation %p is not page aligned\n", ptr);
        ExFreePoolWithTag(ptr, tag);
    }

    for (i = 0; i < ARRAY_SIZE(sizes); ++i)
    {
        ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, sizes[i], tag);
        ok(!!ptr, "Failed to allocate %Iu-byte subpage pool\n", sizes[i]);
        if (!ptr) continue;
        ok(((ULONG_PTR)ptr & 4095) + sizes[i] <= 4096,
                "%Iu-byte allocation %p crosses a page boundary\n", sizes[i], ptr);
        ExFreePoolWithTag(ptr, tag);
    }

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED | POOL_FLAG_UNINITIALIZED, 128, tag);
    ok(!!ptr, "Failed to allocate explicitly uninitialized pool\n");
    if (ptr)
    {
        memset(ptr, 0x5a, 128);
        ExFreePoolWithTag(ptr, tag);
    }

#if defined(__i386__) || defined(__x86_64__)
    func = pExAllocatePool2(POOL_FLAG_NON_PAGED_EXECUTE, sizeof(code), tag);
    ok(!!func, "Failed to allocate executable pool2 memory\n");
    if (func)
    {
        memcpy(func, code, sizeof(code));
        ok(func() == 0xdeadbeef, "Executable pool2 returned unexpected value\n");
#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
        status = kernel_memory_execute_nx(func);
        ok(!status, "Guarded executable pool execution returned %#lx\n", status);
#endif
        ExFreePoolWithTag(func, tag);
    }

#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
    ptr = ExAllocatePoolWithTag((POOL_TYPE)(NonPagedPool | POOL_NX_ALLOCATION), sizeof(code), tag);
    ok(!!ptr, "Failed to allocate legacy NX pool memory\n");
    if (ptr)
    {
        memcpy(ptr, code, sizeof(code));
        status = kernel_memory_execute_nx(ptr);
        ok(status == STATUS_ACCESS_VIOLATION, "Legacy NX pool execution returned %#lx instead of an access violation\n", status);
        ExFreePoolWithTag(ptr, tag);
    }
#endif
#endif

    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, ~(SIZE_T)0, tag);
    ok(!ptr, "Overflow-sized allocation unexpectedly succeeded (%p)\n", ptr);

    /* The experimental NX arena is bounded. Exhaust it with a finite number
     * of large requests, then free every block and prove allocation recovers. */
    memset(blocks, 0, sizeof(blocks));
    for (allocated = 0; allocated < ARRAY_SIZE(blocks); ++allocated)
    {
        blocks[allocated] = pExAllocatePool2(POOL_FLAG_NON_PAGED, 512 * 1024, tag);
        if (!blocks[allocated]) break;
    }
    trace("Experimental NX-pool exhaustion threshold: attempted %u allocations of 512 KiB (64 MiB total).\n",
            allocated);
    ok(allocated < ARRAY_SIZE(blocks), "128 bounded 512-KiB allocations did not exhaust the arena\n");
    for (i = 0; i < allocated; ++i) ExFreePoolWithTag(blocks[i], tag);
    ptr = pExAllocatePool2(POOL_FLAG_NON_PAGED, 1024 * 1024, tag);
    ok(!!ptr, "Pool did not coalesce and recover after bounded exhaustion\n");
    if (ptr) ExFreePoolWithTag(ptr, tag);

    workers = pExAllocatePool2(POOL_FLAG_NON_PAGED, 4 * sizeof(*workers), tag);
    ok(!!workers, "Failed to allocate concurrent allocation contexts\n");
    if (!workers) return;
    memset(workers, 0, 4 * sizeof(*workers));
    for (i = 0; i < 4; ++i)
    {
        KeInitializeEvent(&workers[i].done, NotificationEvent, FALSE);
        workers[i].index = i;
        threads[i] = create_rundown_thread(kernel_memory_worker, &workers[i]);
    }
    for (i = 0; i < 4; ++i)
    {
        if (!threads[i]) continue;
        status = wait_single(&workers[i].done, -10000 * 10000);
        ok(!status, "Pool allocation worker %u did not complete: %#lx\n", i, status);
        if (status) driver_obj->DriverUnload = NULL;
    }
    for (i = 0; i < 4; ++i)
    {
        if (threads[i] && !join_rundown_thread(threads[i]))
        {
            driver_obj->DriverUnload = NULL;
            workers_finished = FALSE;
        }
        if (threads[i] && !workers[i].failed) continue;
        if (threads[i]) ok(!workers[i].failed, "Pool allocation worker %u observed data corruption or allocation failure\n", i);
    }
    if (workers_finished) ExFreePoolWithTag(workers, tag);
    else trace("Retaining shared allocation worker state because a worker did not join.\n");
}

static void test_affinity(void)
{
    KAFFINITY (WINAPI *pKeSetSystemAffinityThreadEx)(KAFFINITY affinity);
    void (WINAPI *pKeRevertToUserAffinityThreadEx)(KAFFINITY affinity);
    ULONG (WINAPI *pKeQueryActiveProcessorCountEx)(USHORT);
    KAFFINITY (WINAPI *pKeQueryActiveProcessors)(void);
    KAFFINITY mask, mask_all_cpus;
    ULONG cpu_count, count;

    pKeQueryActiveProcessorCountEx = get_proc_address("KeQueryActiveProcessorCountEx");
    if (!pKeQueryActiveProcessorCountEx)
    {
        win_skip("KeQueryActiveProcessorCountEx is not available.\n");
        return;
    }

    pKeQueryActiveProcessors = get_proc_address("KeQueryActiveProcessors");
    ok(!!pKeQueryActiveProcessors, "KeQueryActiveProcessors is not available.\n");

    pKeSetSystemAffinityThreadEx = get_proc_address("KeSetSystemAffinityThreadEx");
    ok(!!pKeSetSystemAffinityThreadEx, "KeSetSystemAffinityThreadEx is not available.\n");

    pKeRevertToUserAffinityThreadEx = get_proc_address("KeRevertToUserAffinityThreadEx");
    ok(!!pKeRevertToUserAffinityThreadEx, "KeRevertToUserAffinityThreadEx is not available.\n");

    count = pKeQueryActiveProcessorCountEx(1);
    ok(!count, "Got unexpected count %lu.\n", count);

    cpu_count = pKeQueryActiveProcessorCountEx(0);
    ok(cpu_count, "Got unexpected cpu_count %lu.\n", cpu_count);

    count = pKeQueryActiveProcessorCountEx(ALL_PROCESSOR_GROUPS);
    ok(count == cpu_count, "Got unexpected count %lu.\n", count);

    if (cpu_count >= 8 * sizeof(KAFFINITY))
        mask_all_cpus = ~(KAFFINITY)0;
    else
        mask_all_cpus = ((KAFFINITY)1 << cpu_count) - 1;

    mask = pKeQueryActiveProcessors();
    ok(mask == mask_all_cpus, "Got unexpected mask %#Ix.\n", mask);

    pKeRevertToUserAffinityThreadEx(0x2);

    mask = pKeSetSystemAffinityThreadEx(0);
    ok(!mask, "Got unexpected mask %#Ix.\n", mask);

    pKeRevertToUserAffinityThreadEx(0x2);

    mask = pKeSetSystemAffinityThreadEx(0x1);
    ok(mask == 0x2, "Got unexpected mask %#Ix.\n", mask);

    mask = pKeSetSystemAffinityThreadEx(~(KAFFINITY)0);
    ok(mask == 0x1, "Got unexpected mask %#Ix.\n", mask);

    pKeRevertToUserAffinityThreadEx(~(KAFFINITY)0);
    mask = pKeSetSystemAffinityThreadEx(0x1);
    ok(mask == mask_all_cpus, "Got unexpected mask %#Ix.\n", mask);

    pKeRevertToUserAffinityThreadEx(0);

    mask = pKeSetSystemAffinityThreadEx(0x1);
    ok(!mask, "Got unexpected mask %#Ix.\n", mask);

    KeRevertToUserAffinityThread();

    mask = pKeSetSystemAffinityThreadEx(0x1);
    ok(!mask, "Got unexpected mask %#Ix.\n", mask);

    KeRevertToUserAffinityThread();
}

struct test_dpc_func_context
{
    volatile LONG call_count;
    volatile LONG selected_count;
    volatile DEFERRED_REVERSE_BARRIER sync_barrier_start_value, sync_barrier_mid_value, sync_barrier_end_value;
    volatile LONG done_barrier_start_value;
};

static BOOLEAN (WINAPI *pKeSignalCallDpcSynchronize)(void *barrier);
static void (WINAPI *pKeSignalCallDpcDone)(void *barrier);

static void WINAPI test_dpc_func(PKDPC Dpc, void *context, void *cpu_count,
        void *reverse_barrier)
{
    DEFERRED_REVERSE_BARRIER *barrier = reverse_barrier;
    struct test_dpc_func_context *data = context;

    InterlockedIncrement(&data->call_count);

    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_start_value.Barrier,
            *(volatile LONG *)&barrier->Barrier, 0);
    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_start_value.TotalProcessors,
            *(volatile LONG *)&barrier->TotalProcessors, 0);

    if (pKeSignalCallDpcSynchronize(reverse_barrier))
        InterlockedIncrement(&data->selected_count);

    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_mid_value.Barrier,
            *(volatile LONG *)&barrier->Barrier, 0);
    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_mid_value.TotalProcessors,
            *(volatile LONG *)&barrier->TotalProcessors, 0);

    data->done_barrier_start_value =  *(volatile LONG *)cpu_count;

    if (pKeSignalCallDpcSynchronize(reverse_barrier))
        InterlockedIncrement(&data->selected_count);

    pKeSignalCallDpcSynchronize(reverse_barrier);
    pKeSignalCallDpcSynchronize(reverse_barrier);

    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_end_value.Barrier,
            *(volatile LONG *)&barrier->Barrier, 0);
    InterlockedCompareExchange((volatile LONG*)&data->sync_barrier_end_value.TotalProcessors,
            *(volatile LONG *)&barrier->TotalProcessors, 0);

    pKeSignalCallDpcDone(cpu_count);
}

static void test_dpc(void)
{
    void (WINAPI *pKeGenericCallDpc)(PKDEFERRED_ROUTINE routine, void *context);
    void (WINAPI *pKeInitializeDpc)(PKDPC dpc, PKDEFERRED_ROUTINE routine, void *context);
    struct test_dpc_func_context data;
    KAFFINITY cpu_mask;
    ULONG cpu_count;
    struct _KDPC dpc = {0};

    pKeInitializeDpc = get_proc_address("KeInitializeDpc");
    if(!pKeInitializeDpc)
    {
        win_skip("KeInitializeDpc is not available.\n");
        return;
    }

    pKeInitializeDpc(&dpc, test_dpc_func, &data);

    ok(dpc.Number == 0, "Got unexpected Dpc Number %u.\n", dpc.Number);
    todo_wine ok(dpc.Type == 0x13, "Got unexpected Dpc Type %u.\n", dpc.Type);
    todo_wine ok(dpc.Importance == MediumImportance, "Got unexpected Dpc Importance %u.\n", dpc.Importance);
    ok(dpc.DeferredRoutine == test_dpc_func, "Got unexpected Dpc DeferredRoutine %p.\n", dpc.DeferredRoutine);
    ok(dpc.DeferredContext == &data, "Got unexpected Dpc DeferredContext %p.\n", dpc.DeferredContext);

    pKeGenericCallDpc = get_proc_address("KeGenericCallDpc");
    if (!pKeGenericCallDpc)
    {
        win_skip("KeGenericCallDpc is not available.\n");
        return;
    }

    pKeSignalCallDpcDone = get_proc_address("KeSignalCallDpcDone");
    ok(!!pKeSignalCallDpcDone, "KeSignalCallDpcDone is not available.\n");
    pKeSignalCallDpcSynchronize = get_proc_address("KeSignalCallDpcSynchronize");
    ok(!!pKeSignalCallDpcSynchronize, "KeSignalCallDpcSynchronize is not available.\n");


    cpu_mask = KeQueryActiveProcessors();
    cpu_count = 0;
    while (cpu_mask)
    {
        if (cpu_mask & 1)
            ++cpu_count;

        cpu_mask >>= 1;
    }

    memset(&data, 0, sizeof(data));

    KeSetSystemAffinityThread(0x1);

    pKeGenericCallDpc(test_dpc_func, &data);
    ok(data.call_count == cpu_count, "Got unexpected call_count %lu.\n", data.call_count);
    ok(data.selected_count == 2, "Got unexpected selected_count %lu.\n", data.selected_count);
    ok(data.sync_barrier_start_value.Barrier == cpu_count,
            "Got unexpected sync_barrier_start_value.Barrier %ld.\n",
            data.sync_barrier_start_value.Barrier);
    ok(data.sync_barrier_start_value.TotalProcessors == cpu_count,
            "Got unexpected sync_barrier_start_value.TotalProcessors %ld.\n",
            data.sync_barrier_start_value.TotalProcessors);

    ok(data.sync_barrier_mid_value.Barrier == (0x80000000 | cpu_count),
            "Got unexpected sync_barrier_mid_value.Barrier %ld.\n",
            data.sync_barrier_mid_value.Barrier);
    ok(data.sync_barrier_mid_value.TotalProcessors == cpu_count,
            "Got unexpected sync_barrier_mid_value.TotalProcessors %ld.\n",
            data.sync_barrier_mid_value.TotalProcessors);

    ok(data.sync_barrier_end_value.Barrier == cpu_count,
            "Got unexpected sync_barrier_end_value.Barrier %ld.\n",
            data.sync_barrier_end_value.Barrier);
    ok(data.sync_barrier_end_value.TotalProcessors == cpu_count,
            "Got unexpected sync_barrier_end_value.TotalProcessors %ld.\n",
            data.sync_barrier_end_value.TotalProcessors);

    ok(data.done_barrier_start_value == cpu_count, "Got unexpected done_barrier_start_value %ld.\n", data.done_barrier_start_value);

    KeRevertToUserAffinityThread();
}

static void test_process_memory(const struct main_test_input *test_input)
{
    NTSTATUS (WINAPI *pMmCopyVirtualMemory)(PEPROCESS fromprocess, void *fromaddress, PEPROCESS toprocess,
            void *toaddress, SIZE_T bufsize, KPROCESSOR_MODE mode, SIZE_T *copied);
    char buffer[sizeof(teststr)];
    ULONG64 modified_value;
    PEPROCESS process;
    KAPC_STATE state;
    NTSTATUS status;
    SIZE_T size;
    BYTE *base;

    pMmCopyVirtualMemory = get_proc_address("MmCopyVirtualMemory");

    status = PsLookupProcessByProcessId((HANDLE)(ULONG_PTR)test_input->process_id, &process);
    ok(status == STATUS_SUCCESS, "Got unexpected status %#lx.\n", status);

    if (status)
        return;

    if (0) /* Crashes on Windows. */
        PsGetProcessSectionBaseAddress(NULL);

    base = PsGetProcessSectionBaseAddress(process);
    ok(!!base, "Got NULL base address.\n");

    ok(process == PsGetCurrentProcess(), "Got unexpected process %p, PsGetCurrentProcess() %p.\n",
            process, PsGetCurrentProcess());

    modified_value = 0xdeadbeeffeedcafe;
    if (pMmCopyVirtualMemory)
    {
        size = 0xdeadbeef;
        status = pMmCopyVirtualMemory(process, base + test_input->teststr_offset, PsGetCurrentProcess(),
                buffer, sizeof(buffer), UserMode, &size);
        todo_wine ok(status == STATUS_ACCESS_VIOLATION, "Got unexpected status %#lx.\n", status);
        ok(!size, "Got unexpected size %#Ix.\n", size);

        memset(buffer, 0, sizeof(buffer));
        size = 0xdeadbeef;
        if (0)  /* Passing NULL for the copied size address hangs Windows. */
            pMmCopyVirtualMemory(process, base + test_input->teststr_offset, PsGetCurrentProcess(),
                                 buffer, sizeof(buffer), KernelMode, NULL);
        status = pMmCopyVirtualMemory(process, base + test_input->teststr_offset, PsGetCurrentProcess(),
                buffer, sizeof(buffer), KernelMode, &size);
        todo_wine ok(status == STATUS_SUCCESS, "Got unexpected status %#lx.\n", status);
        todo_wine ok(size == sizeof(buffer), "Got unexpected size %Iu.\n", size);
        todo_wine ok(!strcmp(buffer, teststr), "Got unexpected test string.\n");
    }
    else
    {
       win_skip("MmCopyVirtualMemory is not available.\n");
    }

    if (!winetest_platform_is_wine)
    {
        KeStackAttachProcess((PKPROCESS)process, &state);
        todo_wine ok(!strcmp(teststr, (char *)(base + test_input->teststr_offset)),
                "Strings do not match.\n");
        *test_input->modified_value = modified_value;
        KeUnstackDetachProcess(&state);
    }
    ObDereferenceObject(process);
}

#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
/* Native x64 table-based SEH also works in an ordinary Windows kernel driver.
 * Do not use Wine's TEB-based exception registration in this fixture. */
LONG WINAPI attachment_exception_filter(EXCEPTION_POINTERS *exception, void *frame)
{
    return exception->ExceptionRecord->ExceptionCode == STATUS_ACCESS_VIOLATION
            ? EXCEPTION_EXECUTE_HANDLER : EXCEPTION_CONTINUE_SEARCH;
}

NTSTATUS WINAPI attachment_read_byte(const volatile BYTE *address, BYTE *value);
__ASM_GLOBAL_FUNC(attachment_read_byte,
    "subq $40,%rsp\n\t"
    ".seh_stackalloc 40\n\t"
    ".seh_endprologue\n"
    ".Lattachment_load_begin:\n\t"
    "movzbl (%rcx),%eax\n"
    ".Lattachment_load_end:\n\t"
    "movb %al,(%rdx)\n\t"
    "xorl %eax,%eax\n\t"
    "addq $40,%rsp\n\t"
    "ret\n"
    ".Lattachment_recover:\n\t"
    "movl $0xc0000005,%eax\n\t"
    "addq $40,%rsp\n\t"
    "ret\n\t"
    ".seh_handler __C_specific_handler,@except\n\t"
    ".seh_handlerdata\n\t"
    ".long 1\n\t"
    ".rva .Lattachment_load_begin,.Lattachment_load_end,attachment_exception_filter,.Lattachment_recover\n\t"
    ".text");

struct attachment_probe_context
{
    IRP *irp;
    IO_STACK_LOCATION *io_stack;
    void *system_buffer;
    PEPROCESS caller_process;
    PKTHREAD thread;
    PEPROCESS processes[2];
    ULONGLONG *pool_cookie;
    volatile ULONGLONG *stack_cookie;
    ULONGLONG *kapc_guard[2][2];
};

struct attachment_state_frame
{
    ULONGLONG before;
    KAPC_STATE state;
    ULONGLONG after;
};

static void observe_attachment(const struct attachment_input *input,
        struct attachment_observation *observation, struct attachment_probe_context *context,
        KAPC_STATE *state_a, KAPC_STATE *state_b, unsigned int depth)
{
    PEPROCESS current_process = PsGetCurrentProcess();
    PKTHREAD current_thread = KeGetCurrentThread();
    struct attachment_input *system_input = context->system_buffer;
    ULONG state = 0;

    if (input->flags & ATTACHMENT_INPUT_STRICT_STATE)
    {
        /* The opt-in contract probe uses ordinary compiler-generated loads
         * in each admitted address space; only the deliberately absent caller
         * mapping uses the guarded helper. */
        observation->common_value = *(volatile BYTE *)(ULONG_PTR)input->common_address;
        observation->common_status = STATUS_SUCCESS;
        if (depth)
        {
            observation->target_value = *(volatile BYTE *)(ULONG_PTR)input->target_address;
            observation->target_status = STATUS_SUCCESS;
        }
        else
            observation->target_status = attachment_read_byte((void *)input->target_address,
                    &observation->target_value);
    }
    else
    {
        observation->common_status = attachment_read_byte((void *)input->common_address,
                &observation->common_value);
        observation->target_status = attachment_read_byte((void *)input->target_address,
                &observation->target_value);
    }
    observation->requestor_process_id = (ULONG_PTR)PsGetCurrentProcessId();
    observation->current_process_id = (ULONG_PTR)PsGetProcessId(current_process);
    observation->current_process = (ULONG_PTR)current_process;
    observation->current_thread_id = (ULONG_PTR)PsGetCurrentThreadId();
    observation->current_thread = (ULONG_PTR)current_thread;
    observation->process_reference[0] = (ULONG_PTR)context->processes[0];
    observation->process_reference[1] = (ULONG_PTR)context->processes[1];
    observation->kapc_state[0] = (ULONG_PTR)state_a;
    observation->kapc_state[1] = (ULONG_PTR)state_b;
    if (depth >= 1) observation->kapc_process[0] = (ULONG_PTR)state_a->Process;
    if (depth >= 2) observation->kapc_process[1] = (ULONG_PTR)state_b->Process;
    observation->irp = (ULONG_PTR)context->irp;
    observation->io_stack = (ULONG_PTR)IoGetCurrentIrpStackLocation(context->irp);
    observation->system_buffer = (ULONG_PTR)context->system_buffer;
    observation->driver_global = (ULONG_PTR)&attachment_driver_cookie;
    observation->pool_allocation = (ULONG_PTR)context->pool_cookie;
    if (context->stack_cookie)
    {
        observation->stack_local = (ULONG_PTR)context->stack_cookie;
        observation->stack_cookie = *context->stack_cookie;
    }

    if (attachment_driver_cookie == 0x474c4f42414c3031ull) state |= ATTACHMENT_STATE_GLOBAL;
    if (context->pool_cookie && *context->pool_cookie == 0x504f4f4c434f4f4bull) state |= ATTACHMENT_STATE_POOL;
    if (context->stack_cookie && *context->stack_cookie == 0x535441434b303031ull) state |= ATTACHMENT_STATE_STACK;
    if (context->irp && IoGetCurrentIrpStackLocation(context->irp) == context->io_stack
            && context->irp->AssociatedIrp.SystemBuffer == context->system_buffer)
        state |= ATTACHMENT_STATE_IRP;
    if (system_input->requestor_process_id == input->requestor_process_id
            && system_input->common_address == input->common_address
            && system_input->target_address == input->target_address)
        state |= ATTACHMENT_STATE_SYSTEM_BUFFER;
    if (context->processes[0] && context->processes[1]
            && PsGetProcessId(context->processes[0]) == (HANDLE)(ULONG_PTR)input->process_id[0]
            && PsGetProcessId(context->processes[1]) == (HANDLE)(ULONG_PTR)input->process_id[1])
        state |= ATTACHMENT_STATE_PROCESS_REFS;
    if ((ULONG_PTR)PsGetCurrentProcessId() == input->requestor_process_id
            && current_thread == context->thread
            && (ULONG_PTR)PsGetCurrentThreadId() == (ULONG_PTR)PsGetThreadId((PETHREAD)context->thread))
        state |= ATTACHMENT_STATE_THREAD;
    if (*context->kapc_guard[0][0] == 0x4b41504347554131ull
            && *context->kapc_guard[0][1] == 0x4b41504347554132ull
            && *context->kapc_guard[1][0] == 0x4b41504347554231ull
            && *context->kapc_guard[1][1] == 0x4b41504347554232ull)
        state |= ATTACHMENT_STATE_KAPC_STORAGE;
    observation->kernel_state = state;
}
#endif

static NTSTATUS test_process_attachment(IRP *irp, IO_STACK_LOCATION *stack)
{
#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
    struct attachment_input input;
    struct attachment_output output = {0};
    struct attachment_probe_context context = {0};
    PEPROCESS processes[2] = {NULL, NULL};
    struct attachment_state_frame state_a, state_b;
    BYTE value = 0x7e;
    ULONGLONG *pool_cookie = NULL;
    volatile ULONGLONG stack_cookie = 0;
    BOOL strict_state;
    unsigned int i;
    NTSTATUS status;

    if (stack->Parameters.DeviceIoControl.InputBufferLength != sizeof(input)
            || stack->Parameters.DeviceIoControl.OutputBufferLength < sizeof(output))
        return STATUS_BUFFER_TOO_SMALL;
    input = *(struct attachment_input *)irp->AssociatedIrp.SystemBuffer;
    strict_state = !!(input.flags & ATTACHMENT_INPUT_STRICT_STATE);
    if (input.flags & ATTACHMENT_INPUT_RAISE_AFTER_ATTACH)
    {
        KAPC_STATE fault_state;
        PEPROCESS fault_process;
        HANDLE attached_process_id, expected_process_id;

        status = PsLookupProcessByProcessId((HANDLE)(ULONG_PTR)input.process_id[0], &fault_process);
        if (status) return status;
        KeStackAttachProcess((PKPROCESS)fault_process, &fault_state);
        attached_process_id = PsGetProcessId(PsGetCurrentProcess());
        expected_process_id = (HANDLE)(ULONG_PTR)input.process_id[0];
        ObDereferenceObject(fault_process);
        trace("E05 uncaught-fault checkpoint: attached process %p, expected %p, raising %#lx\n",
                attached_process_id, expected_process_id, STATUS_ACCESS_VIOLATION);
        if (attached_process_id != expected_process_id) RtlRaiseStatus(STATUS_INVALID_DEVICE_STATE);
        RtlRaiseStatus(STATUS_ACCESS_VIOLATION);
        return STATUS_ACCESS_VIOLATION;
    }
    output.valid_status = attachment_read_byte(&value, &output.valid_value);
    output.fault_status = attachment_read_byte(NULL, &value);
    for (i = 0; i < 2; ++i)
        output.lookup_status[i] = PsLookupProcessByProcessId((HANDLE)(ULONG_PTR)input.process_id[i],
                &processes[i]);

    context.irp = irp;
    context.io_stack = stack;
    context.system_buffer = irp->AssociatedIrp.SystemBuffer;
    context.caller_process = PsGetCurrentProcess();
    context.thread = KeGetCurrentThread();
    context.processes[0] = processes[0];
    context.processes[1] = processes[1];
    context.stack_cookie = strict_state ? &stack_cookie : NULL;
    context.kapc_guard[0][0] = &state_a.before;
    context.kapc_guard[0][1] = &state_a.after;
    context.kapc_guard[1][0] = &state_b.before;
    context.kapc_guard[1][1] = &state_b.after;

    if (strict_state && !output.lookup_status[0] && !output.lookup_status[1])
    {
        pool_cookie = ExAllocatePoolWithTag(NonPagedPool, sizeof(*pool_cookie), 0x45544135);
        if (pool_cookie) *pool_cookie = 0x504f4f4c434f4f4bull;
        attachment_driver_cookie = 0x474c4f42414c3031ull;
        stack_cookie = 0x535441434b303031ull;
        context.pool_cookie = pool_cookie;
        memset(&state_a, 0, sizeof(state_a));
        memset(&state_b, 0, sizeof(state_b));
    }
    state_a.before = 0x4b41504347554131ull;
    state_a.after = 0x4b41504347554132ull;
    state_b.before = 0x4b41504347554231ull;
    state_b.after = 0x4b41504347554232ull;

    if (!output.valid_status && output.valid_value == 0x7e
            && output.fault_status == STATUS_ACCESS_VIOLATION
            && !output.lookup_status[0] && !output.lookup_status[1])
    {
        observe_attachment(&input, &output.observations[0], &context, &state_a.state, &state_b.state, 0);
        KeStackAttachProcess((PKPROCESS)processes[0], &state_a.state);
        observe_attachment(&input, &output.observations[1], &context, &state_a.state, &state_b.state, 1);
        if (input.flags & ATTACHMENT_INPUT_FAULT_AFTER_ATTACH)
            output.observations[1].attached_fault_status = attachment_read_byte(
                    (void *)(input.target_address + 0x10000), &value);
        KeStackAttachProcess((PKPROCESS)processes[1], &state_b.state);
        observe_attachment(&input, &output.observations[2], &context, &state_a.state, &state_b.state, 2);
        KeUnstackDetachProcess(&state_b.state);
        observe_attachment(&input, &output.observations[3], &context, &state_a.state, &state_b.state, 1);
        KeUnstackDetachProcess(&state_a.state);
        observe_attachment(&input, &output.observations[4], &context, &state_a.state, &state_b.state, 0);
    }
    /* No assertion, logging, allocation or I/O is performed while attached.
     * Each guarded read returns normally even after an access violation. */
    for (i = 0; i < 2; ++i)
        if (processes[i]) ObDereferenceObject(processes[i]);
    if (pool_cookie) ExFreePoolWithTag(pool_cookie, 0x45544135);
    *(struct attachment_output *)irp->AssociatedIrp.SystemBuffer = output;
    irp->IoStatus.Information = sizeof(output);
    return STATUS_SUCCESS;
#else
    return STATUS_NOT_SUPPORTED;
#endif
}

#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
static BOOL concurrent_attachment_wait_value(volatile LONG64 *address, LONG64 expected)
{
    LARGE_INTEGER delay;
    unsigned int i;

    delay.QuadPart = -10000;
    for (i = 0; i < 5000; ++i)
    {
        if (InterlockedCompareExchange64(address, 0, 0) == expected) return TRUE;
        KeDelayExecutionThread(KernelMode, FALSE, &delay);
    }
    InterlockedExchange(&concurrent_attachment_failed, 1);
    return FALSE;
}

static ULONGLONG concurrent_attachment_exchange64(volatile LONG64 *address, ULONGLONG value)
{
    LONG64 previous = InterlockedCompareExchange64(address, 0, 0), observed;

    do
    {
        observed = InterlockedCompareExchange64(address, value, previous);
        if (observed == previous) return previous;
        previous = observed;
    } while (TRUE);
}

static BOOL concurrent_attachment_wait_count(volatile LONG *address, LONG expected)
{
    LARGE_INTEGER delay;
    unsigned int i;

    delay.QuadPart = -10000;
    for (i = 0; i < 5000; ++i)
    {
        if (InterlockedCompareExchange(address, 0, 0) == expected) return TRUE;
        KeDelayExecutionThread(KernelMode, FALSE, &delay);
    }
    InterlockedExchange(&concurrent_attachment_failed, 1);
    return FALSE;
}

static BOOL concurrent_attachment_barrier(struct concurrent_attachment_output *output, unsigned int barrier)
{
    LARGE_INTEGER delay;
    unsigned int i;
    LONG arrivals;

    if (barrier >= CONCURRENT_ATTACHMENT_BARRIERS) return FALSE;
    arrivals = InterlockedIncrement(&concurrent_attachment_arrivals[barrier]);
    if (arrivals > 2) InterlockedExchange(&concurrent_attachment_failed, 1);
    delay.QuadPart = -10000;
    for (i = 0; i < 5000; ++i)
    {
        arrivals = InterlockedCompareExchange(&concurrent_attachment_arrivals[barrier], 0, 0);
        if (arrivals == 2 && !InterlockedCompareExchange(&concurrent_attachment_failed, 0, 0))
        {
            output->barrier_mask |= 1u << barrier;
            return TRUE;
        }
        if (InterlockedCompareExchange(&concurrent_attachment_failed, 0, 0)) return FALSE;
        KeDelayExecutionThread(KernelMode, FALSE, &delay);
    }
    InterlockedExchange(&concurrent_attachment_failed, 1);
    return FALSE;
}

static ULONGLONG *concurrent_attachment_get_pool(void)
{
    LARGE_INTEGER delay;
    LONG state;
    unsigned int i;

    state = InterlockedCompareExchange(&concurrent_attachment_pool_state, 1, 0);
    if (!state)
    {
        ULONGLONG *pool = ExAllocatePoolWithTag(NonPagedPool, sizeof(*pool), 0x45434f4e);
        if (pool)
        {
            *pool = 0x504f4f4c434f4f4bull;
            concurrent_attachment_pool = pool;
            InterlockedExchange(&concurrent_attachment_pool_state, 2);
            return pool;
        }
        InterlockedExchange(&concurrent_attachment_pool_state, 3);
        return NULL;
    }

    delay.QuadPart = -10000;
    for (i = 0; i < 5000; ++i)
    {
        state = InterlockedCompareExchange(&concurrent_attachment_pool_state, 0, 0);
        if (state == 2) return concurrent_attachment_pool;
        if (state == 3) return NULL;
        KeDelayExecutionThread(KernelMode, FALSE, &delay);
    }
    return NULL;
}

static void observe_concurrent_attachment(const struct concurrent_attachment_input *input,
        struct concurrent_attachment_observation *observation, IRP *irp, IO_STACK_LOCATION *stack,
        struct concurrent_attachment_input *system_input, PEPROCESS *processes,
        PEPROCESS caller_process, KAPC_STATE *kapc_state, ULONGLONG *pool, volatile ULONGLONG *stack_cookie,
        PKTHREAD thread, BOOL attached, ULONG read_count)
{
    PEPROCESS current_process = PsGetCurrentProcess();
    PKTHREAD current_thread = KeGetCurrentThread();
    ULONG state = 0;

    observation->common_value = *(volatile BYTE *)input->common_address;
    observation->common_status = STATUS_SUCCESS;
    if (attached)
    {
        observation->target_value = *(volatile BYTE *)input->target_address;
        observation->target_status = STATUS_SUCCESS;
    }
    else
        observation->target_status = attachment_read_byte((void *)input->target_address,
                &observation->target_value);
    observation->requestor_process_id = (ULONG_PTR)PsGetCurrentProcessId();
    observation->requestor_thread_id = (ULONG_PTR)PsGetCurrentThreadId();
    observation->current_process_id = (ULONG_PTR)PsGetProcessId(current_process);
    observation->current_process = (ULONG_PTR)current_process;
    observation->caller_process = (ULONG_PTR)caller_process;
    observation->current_thread_id = (ULONG_PTR)PsGetCurrentThreadId();
    observation->current_thread = (ULONG_PTR)current_thread;
    observation->process_reference[0] = (ULONG_PTR)processes[0];
    observation->process_reference[1] = (ULONG_PTR)processes[1];
    observation->kapc_state = (ULONG_PTR)kapc_state;
    if (attached) observation->kapc_process = (ULONG_PTR)kapc_state->Process;
    observation->irp = (ULONG_PTR)irp;
    observation->io_stack = (ULONG_PTR)IoGetCurrentIrpStackLocation(irp);
    observation->system_buffer = (ULONG_PTR)irp->AssociatedIrp.SystemBuffer;
    observation->driver_global = (ULONG_PTR)&concurrent_attachment_global;
    observation->pool_allocation = (ULONG_PTR)pool;
    observation->stack_local = (ULONG_PTR)stack_cookie;
    observation->stack_cookie = *stack_cookie;
    observation->global_value = InterlockedCompareExchange64(&concurrent_attachment_global, 0, 0);
    observation->pool_value = pool ? InterlockedCompareExchange64((volatile LONG64 *)pool, 0, 0) : 0;
    observation->read_count = read_count;

    if (attachment_driver_cookie == 0x474c4f42414c3031ull) state |= ATTACHMENT_STATE_GLOBAL;
    if (pool && (*pool == 0x504f4f4c434f4f4bull || *pool == 0x504f4f4c41303031ull
            || *pool == 0x504f4f4c42303031ull)) state |= ATTACHMENT_STATE_POOL;
    if (*stack_cookie == 0x434f4e435354414bull) state |= ATTACHMENT_STATE_STACK;
    if (irp && IoGetCurrentIrpStackLocation(irp) == stack
            && irp->AssociatedIrp.SystemBuffer == system_input)
        state |= ATTACHMENT_STATE_IRP;
    if (system_input->requestor_process_id == input->requestor_process_id
            && system_input->common_address == input->common_address
            && system_input->target_address == input->target_address
            && system_input->lane == input->lane
            && system_input->requestor_thread_id == input->requestor_thread_id)
        state |= ATTACHMENT_STATE_SYSTEM_BUFFER;
    if (processes[0] && processes[1]
            && PsGetProcessId(processes[0]) == (HANDLE)(ULONG_PTR)input->process_id[0]
            && PsGetProcessId(processes[1]) == (HANDLE)(ULONG_PTR)input->process_id[1])
        state |= ATTACHMENT_STATE_PROCESS_REFS;
    if ((ULONG_PTR)PsGetCurrentProcessId() == input->requestor_process_id
            && (ULONG_PTR)PsGetCurrentThreadId() == input->requestor_thread_id
            && current_thread == thread
            && (ULONG_PTR)PsGetCurrentThreadId() == (ULONG_PTR)PsGetThreadId((PETHREAD)current_thread))
        state |= ATTACHMENT_STATE_THREAD;
    if (kapc_state && (!attached || kapc_state->Process == caller_process))
        state |= ATTACHMENT_STATE_KAPC_STORAGE;
    observation->kernel_state = state;
}

static NTSTATUS reset_concurrent_attachment(void)
{
    unsigned int i;

    if (concurrent_attachment_pool) ExFreePoolWithTag(concurrent_attachment_pool, 0x45434f4e);
    concurrent_attachment_pool = NULL;
    concurrent_attachment_pool_state = 0;
    concurrent_attachment_global = 0;
    concurrent_attachment_failed = 0;
    concurrent_attachment_fault_started = 0;
    for (i = 0; i < CONCURRENT_ATTACHMENT_BARRIERS; ++i) concurrent_attachment_arrivals[i] = 0;
    return STATUS_SUCCESS;
}

static NTSTATUS test_concurrent_attachment(IRP *irp, IO_STACK_LOCATION *stack)
{
    LARGE_INTEGER delay;
    struct concurrent_attachment_input input;
    struct concurrent_attachment_output output = {0};
    struct concurrent_attachment_input *system_input = irp->AssociatedIrp.SystemBuffer;
    PEPROCESS processes[2] = {NULL, NULL};
    KAPC_STATE kapc_state;
    PEPROCESS caller_process = PsGetCurrentProcess();
    volatile ULONGLONG stack_cookie = 0x434f4e435354414bull;
    PKTHREAD thread = KeGetCurrentThread();
    ULONGLONG *pool;
    unsigned int i, reads;
    NTSTATUS status = STATUS_SUCCESS;

    if (stack->Parameters.DeviceIoControl.InputBufferLength != sizeof(input)
            || stack->Parameters.DeviceIoControl.OutputBufferLength < sizeof(output))
        return STATUS_BUFFER_TOO_SMALL;
    input = *system_input;
    memset(&kapc_state, 0, sizeof(kapc_state));
    if (input.lane > 1 || input.flags & ~CONCURRENT_ATTACHMENT_INPUT_FAULT)
        return STATUS_INVALID_PARAMETER;
    for (i = 0; i < 2; ++i)
    {
        output.lookup_status[i] = PsLookupProcessByProcessId((HANDLE)(ULONG_PTR)input.process_id[i], &processes[i]);
        if (output.lookup_status[i]) { status = output.lookup_status[i]; goto done; }
    }
    pool = concurrent_attachment_get_pool();
    if (!pool) { status = STATUS_INSUFFICIENT_RESOURCES; goto done; }
    attachment_driver_cookie = 0x474c4f42414c3031ull;
    if (!concurrent_attachment_barrier(&output, 0)) { status = STATUS_TIMEOUT; goto done; }

    KeStackAttachProcess((PKPROCESS)processes[input.lane], &kapc_state);
    observe_concurrent_attachment(&input, &output.observations[0], irp, stack, system_input,
            processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, 0);
    if (!concurrent_attachment_barrier(&output, 1))
    {
        KeUnstackDetachProcess(&kapc_state);
        status = STATUS_TIMEOUT;
        goto done;
    }

    if (input.flags & CONCURRENT_ATTACHMENT_INPUT_FAULT)
    {
        if (!input.lane)
        {
            for (i = 0; i < 2; ++i)
            {
                ObDereferenceObject(processes[i]);
                processes[i] = NULL;
            }
            InterlockedExchange(&concurrent_attachment_fault_started, 1);
            RtlRaiseStatus(STATUS_ACCESS_VIOLATION);
            status = STATUS_ACCESS_VIOLATION;
            KeUnstackDetachProcess(&kapc_state);
            goto done;
        }
        delay.QuadPart = -10000;
        for (reads = 0; reads < 5000; ++reads)
        {
            BYTE common_value = *(volatile BYTE *)input.common_address;
            BYTE target_value = *(volatile BYTE *)input.target_address;
            if (common_value != 0xb2 || target_value != 0xd4)
                InterlockedExchange(&concurrent_attachment_failed, 1);
            if (InterlockedCompareExchange(&concurrent_attachment_fault_started, 0, 0))
                ++output.fault_peer_reads;
            KeDelayExecutionThread(KernelMode, FALSE, &delay);
        }
        observe_concurrent_attachment(&input, &output.observations[1], irp, stack, system_input,
                processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE,
                output.fault_peer_reads);
        KeUnstackDetachProcess(&kapc_state);
        status = InterlockedCompareExchange(&concurrent_attachment_failed, 0, 0)
                ? STATUS_DATA_ERROR : STATUS_SUCCESS;
        goto done;
    }

    if (!input.lane)
    {
        concurrent_attachment_exchange64((volatile LONG64 *)pool, 0x504f4f4c41303031ll);
        concurrent_attachment_exchange64(&concurrent_attachment_global, 0x474c4f42414c4131ll);
    }
    else if (!concurrent_attachment_wait_value(&concurrent_attachment_global, 0x474c4f42414c4131ll)
            || InterlockedCompareExchange64((volatile LONG64 *)pool, 0, 0) != 0x504f4f4c41303031ll)
    {
        InterlockedExchange(&concurrent_attachment_failed, 1);
    }
    if (input.lane)
    {
        concurrent_attachment_exchange64((volatile LONG64 *)pool, 0x504f4f4c42303031ll);
        concurrent_attachment_exchange64(&concurrent_attachment_global, 0x474c4f42414c4231ll);
    }
    else if (!concurrent_attachment_wait_value(&concurrent_attachment_global, 0x474c4f42414c4231ll)
            || InterlockedCompareExchange64((volatile LONG64 *)pool, 0, 0) != 0x504f4f4c42303031ll)
    {
        InterlockedExchange(&concurrent_attachment_failed, 1);
    }
    if (!concurrent_attachment_barrier(&output, 2)) { status = STATUS_TIMEOUT; goto detach_done; }
    observe_concurrent_attachment(&input, &output.observations[0], irp, stack, system_input,
            processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, 0);

    if (!input.lane)
    {
        KeUnstackDetachProcess(&kapc_state);
        observe_concurrent_attachment(&input, &output.observations[1], irp, stack, system_input,
                processes, caller_process, &kapc_state, pool, &stack_cookie, thread, FALSE, 0);
        if (!concurrent_attachment_barrier(&output, 3)) { status = STATUS_TIMEOUT; goto done; }
        KeStackAttachProcess((PKPROCESS)processes[1], &kapc_state);
    }
    else
    {
        if (!concurrent_attachment_wait_count(&concurrent_attachment_arrivals[3], 1))
            { status = STATUS_TIMEOUT; goto detach_done; }
        delay.QuadPart = -10000;
        for (reads = 0; reads < 64; ++reads)
        {
            if (*(volatile BYTE *)input.common_address != 0xb2
                    || *(volatile BYTE *)input.target_address != 0xd4)
                InterlockedExchange(&concurrent_attachment_failed, 1);
            ++output.observations[0].read_count;
            KeDelayExecutionThread(KernelMode, FALSE, &delay);
        }
        observe_concurrent_attachment(&input, &output.observations[1], irp, stack, system_input,
                processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, 64);
        if (!concurrent_attachment_barrier(&output, 3)) { status = STATUS_TIMEOUT; goto detach_done; }
    }
    observe_concurrent_attachment(&input, &output.observations[2], irp, stack, system_input,
            processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, output.observations[0].read_count);
    if (!concurrent_attachment_barrier(&output, 4)) { status = STATUS_TIMEOUT; goto detach_done; }

    if (input.lane)
    {
        KeUnstackDetachProcess(&kapc_state);
        observe_concurrent_attachment(&input, &output.observations[3], irp, stack, system_input,
                processes, caller_process, &kapc_state, pool, &stack_cookie, thread, FALSE, 0);
        if (!concurrent_attachment_barrier(&output, 5)) { status = STATUS_TIMEOUT; goto done; }
        KeStackAttachProcess((PKPROCESS)processes[0], &kapc_state);
    }
    else
    {
        if (!concurrent_attachment_wait_count(&concurrent_attachment_arrivals[5], 1))
            { status = STATUS_TIMEOUT; goto detach_done; }
        delay.QuadPart = -10000;
        for (reads = 0; reads < 64; ++reads)
        {
            if (*(volatile BYTE *)input.common_address != 0xb2
                    || *(volatile BYTE *)input.target_address != 0xd4)
                InterlockedExchange(&concurrent_attachment_failed, 1);
            ++output.observations[2].read_count;
            KeDelayExecutionThread(KernelMode, FALSE, &delay);
        }
        observe_concurrent_attachment(&input, &output.observations[3], irp, stack, system_input,
                processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, 64);
        if (!concurrent_attachment_barrier(&output, 5)) { status = STATUS_TIMEOUT; goto detach_done; }
    }
    observe_concurrent_attachment(&input, &output.observations[4], irp, stack, system_input,
            processes, caller_process, &kapc_state, pool, &stack_cookie, thread, TRUE, 0);
    if (!concurrent_attachment_barrier(&output, 6)) { status = STATUS_TIMEOUT; goto detach_done; }

    KeUnstackDetachProcess(&kapc_state);
    observe_concurrent_attachment(&input, &output.observations[5], irp, stack, system_input,
            processes, caller_process, &kapc_state, pool, &stack_cookie, thread, FALSE, 0);
    if (!concurrent_attachment_barrier(&output, 7)) { status = STATUS_TIMEOUT; goto done; }
    if (InterlockedCompareExchange(&concurrent_attachment_failed, 0, 0)) status = STATUS_DATA_ERROR;
    goto done;

detach_done:
    KeUnstackDetachProcess(&kapc_state);
done:
    for (i = 0; i < 2; ++i) if (processes[i]) ObDereferenceObject(processes[i]);
    if (status == STATUS_SUCCESS)
    {
        *(struct concurrent_attachment_output *)irp->AssociatedIrp.SystemBuffer = output;
        irp->IoStatus.Information = sizeof(output);
    }
    return status;
}
#endif

static void test_permanence(void)
{
    OBJECT_ATTRIBUTES attr;
    HANDLE handle, handle2;
    UNICODE_STRING str;
    NTSTATUS status;

    RtlInitUnicodeString(&str, L"\\BaseNamedObjects\\wine_test_dir");
    InitializeObjectAttributes(&attr, &str, 0, 0, NULL);
    status = ZwCreateDirectoryObject( &handle, GENERIC_ALL, &attr );
    ok(!status, "got %#lx\n", status);
    status = ZwClose( handle );
    ok(!status, "got %#lx\n", status);
    status = ZwOpenDirectoryObject( &handle, 0, &attr );
    ok(status == STATUS_OBJECT_NAME_NOT_FOUND, "got %#lx\n", status);

    attr.Attributes = OBJ_PERMANENT;
    status = ZwCreateDirectoryObject( &handle, GENERIC_ALL, &attr );
    ok(!status, "got %#lx\n", status);
    status = ZwClose( handle );
    ok(!status, "got %#lx\n", status);

    attr.Attributes = 0;
    status = ZwOpenDirectoryObject( &handle, DIRECTORY_ALL_ACCESS, &attr );
    ok(!status, "got %#lx\n", status);
    status = ZwMakeTemporaryObject( handle );
    ok(!status, "got %#lx\n", status);
    status = ZwMakeTemporaryObject( handle );
    ok(!status, "got %#lx\n", status);
    status = ZwClose( handle );
    ok(!status, "got %#lx\n", status);
    status = ZwOpenDirectoryObject( &handle, 0, &attr );
    ok(status == STATUS_OBJECT_NAME_NOT_FOUND, "got %#lx\n", status);

    status = ZwCreateDirectoryObject( &handle, GENERIC_ALL, &attr );
    ok(!status, "got %#lx\n", status);
    attr.Attributes = OBJ_PERMANENT;
    status = ZwOpenDirectoryObject( &handle2, DIRECTORY_ALL_ACCESS, &attr );
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    status = ZwClose( handle2 );
    ok(!status, "got %#lx\n", status);
    status = ZwClose( handle );
    ok(!status, "got %#lx\n", status);
    attr.Attributes = 0;
    status = ZwOpenDirectoryObject( &handle, 0, &attr );
    ok(status == STATUS_OBJECT_NAME_NOT_FOUND, "got %#lx\n", status);
    if (!status) ZwClose( handle );
}

static void test_driver_object_extension(void)
{
    NTSTATUS (WINAPI *pIoAllocateDriverObjectExtension)(PDRIVER_OBJECT, PVOID, ULONG, PVOID *);
    PVOID (WINAPI *pIoGetDriverObjectExtension)(PDRIVER_OBJECT, PVOID);
    NTSTATUS status;
    void *driver_obj_ext = NULL;
    void *get_obj_ext = NULL;

    pIoAllocateDriverObjectExtension = get_proc_address("IoAllocateDriverObjectExtension");
    pIoGetDriverObjectExtension = get_proc_address("IoGetDriverObjectExtension");

    if (!pIoAllocateDriverObjectExtension)
    {
        win_skip("IoAllocateDriverObjectExtension is not available.\n");
        return;
    }

    status = pIoAllocateDriverObjectExtension(driver_obj, NULL, 100, &driver_obj_ext);
    todo_wine ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    todo_wine ok(driver_obj_ext != NULL, "got NULL\n");

    get_obj_ext = pIoGetDriverObjectExtension(driver_obj, NULL);
    todo_wine ok(get_obj_ext == driver_obj_ext && get_obj_ext != NULL, "got %p != %p\n", get_obj_ext, driver_obj_ext);

    status = pIoAllocateDriverObjectExtension(driver_obj, NULL, 100, &driver_obj_ext);
    todo_wine ok(status == STATUS_OBJECT_NAME_COLLISION, "got %#lx\n", status);
    ok(driver_obj_ext == NULL, "got %p\n", driver_obj_ext);

    get_obj_ext = pIoGetDriverObjectExtension(driver_obj, (void *)0xdead);
    ok(get_obj_ext == NULL, "got %p\n", get_obj_ext);
}

static void test_default_security(void)
{
    PSECURITY_DESCRIPTOR sd = NULL;
    NTSTATUS status;
    PSID group = NULL, owner = NULL;
    BOOLEAN isdefault, present;
    PACL acl = NULL;
    PACCESS_ALLOWED_ACE ace;
    SID_IDENTIFIER_AUTHORITY auth = { SECURITY_NULL_SID_AUTHORITY };
    SID_IDENTIFIER_AUTHORITY authwine7 = { SECURITY_NT_AUTHORITY };
    PSID sid1, sid2, sidwin7;
    BOOL ret;

    status = FltBuildDefaultSecurityDescriptor(&sd, STANDARD_RIGHTS_ALL);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    if (status != STATUS_SUCCESS)
    {
        win_skip("Skipping FltBuildDefaultSecurityDescriptor tests\n");
        return;
    }
    ok(sd != NULL, "Failed to return descriptor\n");

    status = RtlGetGroupSecurityDescriptor(sd, &group, &isdefault);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    ok(group == NULL, "group isn't NULL\n");

    status = RtlGetOwnerSecurityDescriptor(sd, &owner, &isdefault);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    ok(owner == NULL, "owner isn't NULL\n");

    status = RtlGetDaclSecurityDescriptor(sd, &present, &acl, &isdefault);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    ok(acl != NULL, "acl is NULL\n");
    ok(acl->AceCount == 2, "got %d\n", acl->AceCount);

    sid1 = ExAllocatePool(NonPagedPool, RtlLengthRequiredSid(2));
    status = RtlInitializeSid(sid1, &auth, 2);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    *RtlSubAuthoritySid(sid1, 0)  = SECURITY_BUILTIN_DOMAIN_RID;
    *RtlSubAuthoritySid(sid1, 1) = DOMAIN_GROUP_RID_ADMINS;

    sidwin7 = ExAllocatePool(NonPagedPool, RtlLengthRequiredSid(2));
    status = RtlInitializeSid(sidwin7, &authwine7, 2);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);
    *RtlSubAuthoritySid(sidwin7, 0)  = SECURITY_BUILTIN_DOMAIN_RID;
    *RtlSubAuthoritySid(sidwin7, 1) = DOMAIN_ALIAS_RID_ADMINS;

    sid2 = ExAllocatePool(NonPagedPool, RtlLengthRequiredSid(1));
    RtlInitializeSid(sid2, &auth, 1);
    *RtlSubAuthoritySid(sid2, 0)  = SECURITY_LOCAL_SYSTEM_RID;

    /* SECURITY_BUILTIN_DOMAIN_RID */
    status = RtlGetAce(acl, 0, (void**)&ace);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);

    ok(ace->Header.AceType == ACCESS_ALLOWED_ACE_TYPE, "got %#x\n", ace->Header.AceType);
    ok(ace->Header.AceFlags == 0, "got %#x\n", ace->Header.AceFlags);
    ok(ace->Mask == STANDARD_RIGHTS_ALL, "got %#lx\n", ace->Mask);

    ret = RtlEqualSid(sid1, (PSID)&ace->SidStart) || RtlEqualSid(sidwin7, (PSID)&ace->SidStart);
    ok(ret, "SID not equal\n");

    /* SECURITY_LOCAL_SYSTEM_RID */
    status = RtlGetAce(acl, 1, (void**)&ace);
    ok(status == STATUS_SUCCESS, "got %#lx\n", status);

    ok(ace->Header.AceType == ACCESS_ALLOWED_ACE_TYPE, "got %#x\n", ace->Header.AceType);
    ok(ace->Header.AceFlags == 0, "got %#x\n", ace->Header.AceFlags);
    ok(ace->Mask == STANDARD_RIGHTS_ALL, "got %#lx\n", ace->Mask);

    ret = RtlEqualSid(sid2, (PSID)&ace->SidStart) || RtlEqualSid(sidwin7, (PSID)&ace->SidStart);
    ok(ret, "SID not equal\n");

    ExFreePool(sid1);
    ExFreePool(sid2);

    FltFreeSecurityDescriptor(sd);
}

static NTSTATUS main_test(DEVICE_OBJECT *device, IRP *irp, IO_STACK_LOCATION *stack)
{
    void *buffer = irp->AssociatedIrp.SystemBuffer;
    struct main_test_input *test_input = buffer;

    if (!buffer)
        return STATUS_ACCESS_VIOLATION;

    pExEventObjectType = get_proc_address("ExEventObjectType");
    ok(!!pExEventObjectType, "ExEventObjectType not found\n");

    pIoFileObjectType = get_proc_address("IoFileObjectType");
    ok(!!pIoFileObjectType, "IofileObjectType not found\n");

    pPsThreadType = get_proc_address("PsThreadType");
    ok(!!pPsThreadType, "IofileObjectType not found\n");

    pPsInitialSystemProcess = get_proc_address("PsInitialSystemProcess");
    ok(!!pPsInitialSystemProcess, "PsInitialSystemProcess not found\n");

    test_irp_struct(irp, device);
    test_current_thread(FALSE);
    test_critical_region(TRUE);
    test_mdl_map();
    test_init_funcs();
    test_load_driver();
    test_sync();
    run_thread(fast_mutex_thread, NULL);
    test_queue();
    test_version();
    test_data_exports();
    test_query_modules();
#ifdef __x86_64__
    test_user_shared_data_access();
    test_execution_context();
#endif
    test_stack_callout();
    test_lookaside_list();
    test_ob_reference();
    test_resource();
    if (!test_rundown()) return STATUS_UNSUCCESSFUL;
    test_lookup_thread();
    test_IoAttachDeviceToDeviceStack();
    test_object_name();
#if defined(__i386__) || defined(__x86_64__)
    test_executable_pool();
#endif
    test_affinity();
    test_dpc();
    test_process_memory(test_input);
    test_permanence();
    test_driver_object_extension();
    test_default_security();

    IoMarkIrpPending(irp);
    IoQueueWorkItem(work_item, main_test_task, DelayedWorkQueue, irp);

    return STATUS_PENDING;
}

static NTSTATUS test_basic_ioctl(IRP *irp, IO_STACK_LOCATION *stack, ULONG_PTR *info)
{
    ULONG length = min(stack->Parameters.DeviceIoControl.OutputBufferLength, sizeof(teststr));
    char *buffer = irp->AssociatedIrp.SystemBuffer;

    if (!buffer)
        return STATUS_ACCESS_VIOLATION;

    memcpy(buffer, teststr, length);
    *info = length;

    return STATUS_SUCCESS;
}

static NTSTATUS get_dword(IRP *irp, IO_STACK_LOCATION *stack, ULONG_PTR *info, DWORD value)
{
    ULONG length = stack->Parameters.DeviceIoControl.OutputBufferLength;
    char *buffer = irp->AssociatedIrp.SystemBuffer;

    if (!buffer)
        return STATUS_ACCESS_VIOLATION;

    if (length < sizeof(DWORD))
        return STATUS_BUFFER_TOO_SMALL;

    *(DWORD*)buffer = value;
    *info = sizeof(DWORD);
    return STATUS_SUCCESS;
}

static NTSTATUS get_fscontext(IRP *irp, IO_STACK_LOCATION *stack, ULONG_PTR *info)
{
    ULONG length = stack->Parameters.DeviceIoControl.OutputBufferLength;
    char *buffer = irp->AssociatedIrp.SystemBuffer;
    struct file_context *context = stack->FileObject->FsContext;

    if (!buffer)
        return STATUS_ACCESS_VIOLATION;

    if (length < sizeof(DWORD))
        return STATUS_BUFFER_TOO_SMALL;

    *(DWORD*)buffer = context->id;
    *info = sizeof(DWORD);
    return STATUS_SUCCESS;
}

static NTSTATUS return_status(IRP *irp, IO_STACK_LOCATION *stack, ULONG code)
{
    ULONG input_length = stack->Parameters.DeviceIoControl.InputBufferLength;
    ULONG output_length = stack->Parameters.DeviceIoControl.OutputBufferLength;
    const struct return_status_params *input_buffer;
    struct return_status_params params;
    void *output_buffer;

    if (code == IOCTL_WINETEST_RETURN_STATUS_NEITHER)
    {
        input_buffer = stack->Parameters.DeviceIoControl.Type3InputBuffer;
        output_buffer = irp->UserBuffer;
    }
    else if (code == IOCTL_WINETEST_RETURN_STATUS_DIRECT)
    {
        input_buffer = irp->AssociatedIrp.SystemBuffer;
        output_buffer = MmGetSystemAddressForMdlSafe(irp->MdlAddress, NormalPagePriority);
    }
    else
    {
        input_buffer = irp->AssociatedIrp.SystemBuffer;
        output_buffer = irp->AssociatedIrp.SystemBuffer;
    }

    if (!input_buffer || !output_buffer)
    {
        irp->IoStatus.Status = STATUS_ACCESS_VIOLATION;
        IoCompleteRequest(irp, IO_NO_INCREMENT);
        return STATUS_ACCESS_VIOLATION;
    }

    if (input_length < sizeof(params) || output_length < 6)
    {
        irp->IoStatus.Status = STATUS_BUFFER_TOO_SMALL;
        IoCompleteRequest(irp, IO_NO_INCREMENT);
        return STATUS_BUFFER_TOO_SMALL;
    }

    params = *input_buffer;

    if (params.ret_status == STATUS_PENDING && !params.pending)
    {
        /* this causes kernel hangs under certain conditions */
        irp->IoStatus.Status = STATUS_INVALID_PARAMETER;
        IoCompleteRequest(irp, IO_NO_INCREMENT);
        return STATUS_INVALID_PARAMETER;
    }

    if (params.pending)
        IoMarkIrpPending(irp);

    /* intentionally report the wrong information (and status) */
    memcpy(output_buffer, "ghijkl", 6);
    irp->IoStatus.Information = 3;
    irp->IoStatus.Status = params.iosb_status;
    IoCompleteRequest(irp, IO_NO_INCREMENT);

    return params.ret_status;
}

static NTSTATUS test_load_driver_ioctl(IRP *irp, IO_STACK_LOCATION *stack, ULONG_PTR *info)
{
    BOOL *load = irp->AssociatedIrp.SystemBuffer;
    UNICODE_STRING name;

    if (!load)
        return STATUS_ACCESS_VIOLATION;

    *info = 0;

    RtlInitUnicodeString(&name, driver2_path);
    if (*load)
        return ZwLoadDriver(&name);
    else
        return ZwUnloadDriver(&name);
}

static NTSTATUS completion_ioctl(DEVICE_OBJECT *device, IRP *irp, IO_STACK_LOCATION *stack)
{
    if (device == upper_device)
    {
        ok(irp->CurrentLocation == 2, "Got current location %u.\n", irp->CurrentLocation);
        ok(!irp->PendingReturned, "Got pending flag %u.\n", irp->PendingReturned);
        ok(stack->Control == (SL_INVOKE_ON_CANCEL | SL_INVOKE_ON_ERROR | SL_INVOKE_ON_SUCCESS),
                "Got control flags %#x.\n", stack->Control);
        stack = IoGetNextIrpStackLocation(irp);
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);
        stack = irp->Tail.Overlay.CurrentStackLocation + 1; /* previous location */
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);

        IoCopyCurrentIrpStackLocationToNext(irp);
        IoSetCompletionRoutine(irp, completion_cb, upper_device, TRUE, TRUE, TRUE);
        return IoCallDriver(lower_device, irp);
    }
    else
    {
        ok(device == lower_device, "Got wrong device.\n");
        ok(irp->CurrentLocation == 1, "Got current location %u.\n", irp->CurrentLocation);
        ok(!irp->PendingReturned, "Got pending flag %u.\n", irp->PendingReturned);
        ok(stack->Control == (SL_INVOKE_ON_CANCEL | SL_INVOKE_ON_ERROR | SL_INVOKE_ON_SUCCESS),
                "Got control flags %#x.\n", stack->Control);
        stack = irp->Tail.Overlay.CurrentStackLocation + 1; /* previous location */
        ok(stack->Control == (SL_INVOKE_ON_CANCEL | SL_INVOKE_ON_ERROR | SL_INVOKE_ON_SUCCESS),
                "Got control flags %#x.\n", stack->Control);
        stack = irp->Tail.Overlay.CurrentStackLocation + 2; /* top location */
        ok(!stack->Control, "Got control flags %#x.\n", stack->Control);

        if (completion_lower_pending)
        {
            IoMarkIrpPending(irp);
            return STATUS_PENDING;
        }
        else
        {
            irp->IoStatus.Status = STATUS_SUCCESS;
            IoCompleteRequest(irp, IO_NO_INCREMENT);
            return STATUS_SUCCESS;
        }
    }
}

static NTSTATUS WINAPI driver_Create(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *irpsp = IoGetCurrentIrpStackLocation( irp );
    struct file_context *context = ExAllocatePool(PagedPool, sizeof(*context));

    if (!context)
    {
        irp->IoStatus.Status = STATUS_NO_MEMORY;
        IoCompleteRequest(irp, IO_NO_INCREMENT);
        return STATUS_NO_MEMORY;
    }

    context->id = ++create_count;
    context->namelen = min(irpsp->FileObject->FileName.Length, sizeof(context->name));
    memcpy(context->name, irpsp->FileObject->FileName.Buffer, context->namelen);
    irpsp->FileObject->FsContext = context;

    last_created_file = irpsp->FileObject;
    create_caller_thread = KeGetCurrentThread();
    create_irp_thread = irp->Tail.Overlay.Thread;

    irp->IoStatus.Status = STATUS_SUCCESS;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    return STATUS_SUCCESS;
}

static void cancel_complete(IRP *irp)
{
    irp->IoStatus.Status = STATUS_SUCCESS;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
}

static NTSTATUS WINAPI driver_IoControl(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *stack = IoGetCurrentIrpStackLocation(irp);
    NTSTATUS status = STATUS_NOT_SUPPORTED;
    unsigned int i;

    switch (stack->Parameters.DeviceIoControl.IoControlCode)
    {
        case IOCTL_WINETEST_BASIC_IOCTL:
            status = test_basic_ioctl(irp, stack, &irp->IoStatus.Information);
            break;
        case IOCTL_WINETEST_MAIN_TEST:
            status = main_test(device, irp, stack);
            break;
        case IOCTL_WINETEST_PROCESS_ATTACHMENT:
            status = test_process_attachment(irp, stack);
            break;
        case IOCTL_WINETEST_CONCURRENT_RESET:
#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
            status = reset_concurrent_attachment();
#else
            status = STATUS_NOT_SUPPORTED;
#endif
            break;
        case IOCTL_WINETEST_CONCURRENT_ATTACHMENT:
#if defined(__x86_64__) && defined(__WINE_PE_BUILD)
            status = test_concurrent_attachment(irp, stack);
#else
            status = STATUS_NOT_SUPPORTED;
#endif
            break;
        case IOCTL_WINETEST_SHARED_KERNEL_MEMORY:
            test_shared_kernel_memory(irp, device);
            status = STATUS_SUCCESS;
            break;
        case IOCTL_WINETEST_LOAD_DRIVER:
            status = test_load_driver_ioctl(irp, stack, &irp->IoStatus.Information);
            break;
        case IOCTL_WINETEST_RESET_CANCEL:
            ok(!queued_async_count, "expected no queued asyncs left\n");
            cancel_cnt = 0;
            status = STATUS_SUCCESS;
            break;
        case IOCTL_WINETEST_TEST_CANCEL:
            thread_id = PsGetCurrentThreadId();
            IoSetCancelRoutine(irp, cancel_ioctl_irp);
            IoMarkIrpPending(irp);
            return STATUS_PENDING;
        case IOCTL_WINETEST_QUEUE_ASYNC:
            if (queued_async_count >= ARRAY_SIZE(queued_async_irps))
            {
                ok(FALSE, "unexpected queued_async_count %u\n", queued_async_count);
                status = ERROR_TOO_MANY_CMDS;
                break;
            }
            queued_async_irps[queued_async_count++] = irp;
            IoMarkIrpPending(irp);
            return STATUS_PENDING;
        case IOCTL_WINETEST_COMPLETE_ASYNC:
            /* complete the pending IRPs gathered from
             * IOCTL_WINETEST_QUEUE_ASYNC */
            for (i = 0; i < queued_async_count; i++)
            {
                cancel_complete(queued_async_irps[i]);
                queued_async_irps[i] = NULL;
            }
            queued_async_count = 0;
            status = STATUS_SUCCESS;
            break;
        case IOCTL_WINETEST_GET_CANCEL_COUNT:
            status = get_dword(irp, stack, &irp->IoStatus.Information, cancel_cnt);
            break;
        case IOCTL_WINETEST_GET_CREATE_COUNT:
            status = get_dword(irp, stack, &irp->IoStatus.Information, create_count);
            break;
        case IOCTL_WINETEST_GET_CLOSE_COUNT:
            status = get_dword(irp, stack, &irp->IoStatus.Information, close_count);
            break;
        case IOCTL_WINETEST_GET_FSCONTEXT:
            status = get_fscontext(irp, stack, &irp->IoStatus.Information);
            break;
        case IOCTL_WINETEST_RETURN_STATUS_BUFFERED:
        case IOCTL_WINETEST_RETURN_STATUS_DIRECT:
        case IOCTL_WINETEST_RETURN_STATUS_NEITHER:
            return return_status(irp, stack, stack->Parameters.DeviceIoControl.IoControlCode);
        case IOCTL_WINETEST_DETACH:
            IoDetachDevice(lower_device);
            status = STATUS_SUCCESS;
            break;
        case IOCTL_WINETEST_COMPLETION:
            return completion_ioctl(device, irp, stack);
        default:
            break;
    }

    if (status != STATUS_PENDING)
    {
        irp->IoStatus.Status = status;
        IoCompleteRequest(irp, IO_NO_INCREMENT);
    }
    return status;
}

static NTSTATUS WINAPI driver_FlushBuffers(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *irpsp = IoGetCurrentIrpStackLocation(irp);
    ok(device == lower_device, "Expected device %p, got %p.\n", lower_device, device);
    ok(irpsp->DeviceObject == device, "device != DeviceObject\n");
    ok(irp->Tail.Overlay.Thread == (PETHREAD)KeGetCurrentThread(),
       "IRP thread is not the current thread\n");
    IoMarkIrpPending(irp);
    return STATUS_PENDING;
}

static void WINAPI blocking_irp_task(DEVICE_OBJECT *device, void *context)
{
    LARGE_INTEGER timeout;
    IRP *irp = context;

    timeout.QuadPart = -100 * 10000;
    KeDelayExecutionThread( KernelMode, FALSE, &timeout );

    irp->IoStatus.Status = STATUS_SUCCESS;
    irp->IoStatus.Information = 0;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
}

static void WINAPI blocking_irp_failure_task(DEVICE_OBJECT *device, void *context)
{
    LARGE_INTEGER timeout;
    IRP *irp = context;

    timeout.QuadPart = -100 * 10000;
    KeDelayExecutionThread( KernelMode, FALSE, &timeout );

    irp->IoStatus.Status = STATUS_DEVICE_NOT_READY;
    irp->IoStatus.Information = 0;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
}

static BOOL compare_file_name(const struct file_context *context, const WCHAR *expect)
{
    return context->namelen == wcslen(expect) * sizeof(WCHAR)
            && !kmemcmp(context->name, expect, context->namelen);
}

static NTSTATUS WINAPI driver_QueryInformation(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *stack = IoGetCurrentIrpStackLocation(irp);
    NTSTATUS ret;

    switch (stack->Parameters.QueryFile.FileInformationClass)
    {
    case FileNameInformation:
    {
        const struct file_context *context = stack->FileObject->FsContext;
        FILE_NAME_INFORMATION *info = irp->AssociatedIrp.SystemBuffer;
        ULONG len;

        if (stack->Parameters.QueryFile.Length < sizeof(*info))
        {
            ret = STATUS_INFO_LENGTH_MISMATCH;
            break;
        }

        if (compare_file_name(context, L"\\notimpl"))
        {
            ret = STATUS_NOT_IMPLEMENTED;
            break;
        }
        else if (compare_file_name(context, L""))
        {
            ret = STATUS_INVALID_DEVICE_REQUEST;
            break;
        }
        else if (compare_file_name(context, L"\\badparam"))
        {
            ret = STATUS_INVALID_PARAMETER;
            break;
        }
        else if (compare_file_name(context, L"\\genfail"))
        {
            ret = STATUS_UNSUCCESSFUL;
            break;
        }
        else if (compare_file_name(context, L"\\badtype"))
        {
            ret = STATUS_OBJECT_TYPE_MISMATCH;
            break;
        }

        len = stack->Parameters.QueryFile.Length - FIELD_OFFSET(FILE_NAME_INFORMATION, FileName);
        if (len < context->namelen)
            ret = STATUS_BUFFER_OVERFLOW;
        else
        {
            len = context->namelen;
            ret = STATUS_SUCCESS;
        }
        irp->IoStatus.Information = FIELD_OFFSET(FILE_NAME_INFORMATION, FileName) + len;
        info->FileNameLength = context->namelen;
        memcpy(info->FileName, context->name, len);
        break;
    }

    default:
        ret = STATUS_NOT_IMPLEMENTED;
        break;
    }

    irp->IoStatus.Status = ret;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    return ret;
}

static NTSTATUS WINAPI driver_QueryVolumeInformation(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *stack = IoGetCurrentIrpStackLocation(irp);
    ULONG length = stack->Parameters.QueryVolume.Length;
    NTSTATUS ret;

    switch (stack->Parameters.QueryVolume.FsInformationClass)
    {
    case FileFsVolumeInformation:
    {
        FILE_FS_VOLUME_INFORMATION *info = irp->AssociatedIrp.SystemBuffer;
        static const WCHAR label[] = L"WineTestDriver";
        ULONG serial = 0xdeadbeef;

        if (length < sizeof(FILE_FS_VOLUME_INFORMATION))
        {
            ret = STATUS_INFO_LENGTH_MISMATCH;
            break;
        }

        info->VolumeCreationTime.QuadPart = 0;
        info->VolumeSerialNumber = serial;
        info->VolumeLabelLength = min( lstrlenW(label) * sizeof(WCHAR),
                                       length - offsetof( FILE_FS_VOLUME_INFORMATION, VolumeLabel ) );
        info->SupportsObjects = TRUE;
        memcpy( info->VolumeLabel, label, info->VolumeLabelLength );

        irp->IoStatus.Information = offsetof( FILE_FS_VOLUME_INFORMATION, VolumeLabel ) + info->VolumeLabelLength;
        ret = STATUS_SUCCESS;
        break;
    }

    case FileFsSizeInformation:
    {
        IoMarkIrpPending(irp);
        IoQueueWorkItem(work_item, blocking_irp_task, DelayedWorkQueue, irp);
        return STATUS_PENDING;
    }

    case FileFsFullSizeInformation:
    {
        IoMarkIrpPending(irp);
        IoQueueWorkItem(work_item, blocking_irp_failure_task, DelayedWorkQueue, irp);
        return STATUS_PENDING;
    }

    default:
        ret = STATUS_NOT_IMPLEMENTED;
        break;
    }

    irp->IoStatus.Status = ret;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    return ret;
}

static NTSTATUS WINAPI driver_Close(DEVICE_OBJECT *device, IRP *irp)
{
    IO_STACK_LOCATION *stack = IoGetCurrentIrpStackLocation(irp);
    ++close_count;
    if (stack->FileObject->FsContext)
        ExFreePool(stack->FileObject->FsContext);
    irp->IoStatus.Status = STATUS_SUCCESS;
    IoCompleteRequest(irp, IO_NO_INCREMENT);
    return STATUS_SUCCESS;
}

static VOID WINAPI driver_Unload(DRIVER_OBJECT *driver)
{
    UNICODE_STRING linkW;

    DbgPrint("unloading driver\n");

    IoFreeWorkItem(work_item);
    work_item = NULL;

    RtlInitUnicodeString(&linkW, L"\\DosDevices\\WineTestDriver");
    IoDeleteSymbolicLink(&linkW);

    IoDeleteDevice(upper_device);
    IoDeleteDevice(lower_device);

    winetest_cleanup();
}

NTSTATUS WINAPI DriverEntry(DRIVER_OBJECT *driver, PUNICODE_STRING registry)
{
    UNICODE_STRING nameW, linkW;
    NTSTATUS status;
    void *obj;

    if ((status = winetest_init()))
        return status;

    DbgPrint("loading driver\n");

    driver_obj = driver;

    /* Allow unloading of the driver */
    driver->DriverUnload = driver_Unload;

    /* Set driver functions */
    driver->MajorFunction[IRP_MJ_CREATE]            = driver_Create;
    driver->MajorFunction[IRP_MJ_DEVICE_CONTROL]    = driver_IoControl;
    driver->MajorFunction[IRP_MJ_FLUSH_BUFFERS]     = driver_FlushBuffers;
    driver->MajorFunction[IRP_MJ_QUERY_INFORMATION] = driver_QueryInformation;
    driver->MajorFunction[IRP_MJ_QUERY_VOLUME_INFORMATION] = driver_QueryVolumeInformation;
    driver->MajorFunction[IRP_MJ_CLOSE]             = driver_Close;

    RtlInitUnicodeString(&nameW, L"IoDriverObjectType");
    pIoDriverObjectType = MmGetSystemRoutineAddress(&nameW);

    RtlInitUnicodeString(&nameW, L"\\Driver\\WineTestDriver");
    status = ObReferenceObjectByName(&nameW, 0, NULL, 0, *pIoDriverObjectType, KernelMode, NULL, &obj);
    ok(!status, "got %#lx\n", status);
    ok(obj == driver, "expected %p, got %p\n", driver, obj);
    ObDereferenceObject(obj);

    RtlInitUnicodeString(&nameW, L"\\Device\\WineTestDriver");
    RtlInitUnicodeString(&linkW, L"\\DosDevices\\WineTestDriver");

    status = IoCreateDevice(driver, 0, &nameW, FILE_DEVICE_UNKNOWN, FILE_DEVICE_SECURE_OPEN, FALSE, &lower_device);
    ok(!status, "failed to create device, status %#lx\n", status);
    status = IoCreateSymbolicLink(&linkW, &nameW);
    ok(!status, "failed to create link, status %#lx\n", status);
    lower_device->Flags &= ~DO_DEVICE_INITIALIZING;

    RtlInitUnicodeString(&nameW, L"\\Device\\WineTestUpper");
    status = IoCreateDevice(driver, 0, &nameW, FILE_DEVICE_UNKNOWN, FILE_DEVICE_SECURE_OPEN, FALSE, &upper_device);
    ok(!status, "failed to create device, status %#lx\n", status);

    IoAttachDeviceToDeviceStack(upper_device, lower_device);
    upper_device->Flags &= ~DO_DEVICE_INITIALIZING;

    work_item = IoAllocateWorkItem(lower_device);
    ok(work_item != NULL, "work_item = NULL\n");

    return STATUS_SUCCESS;
}
