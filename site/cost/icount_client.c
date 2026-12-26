/* icount_client.c : a DynamoRIO client that counts the instructions a program executes.
 *
 * DynamoRIO runs the program from a code cache: before a basic block (a piece of straight code
 * that ends with a jump, call, return or system call) runs for the first time, DynamoRIO copies
 * it and shows the copy to this client. We count its n instructions once and insert a single
 * instruction, "add n to a counter of this thread", at the start of the copy. The program does
 * not see the insertion. A system call is one instruction and the work of the operating system
 * is not counted; "rep movs" is one instruction too. All this is as with a hardware counter of
 * user-space instructions.
 *
 * The client also changes the answers of the instruction cpuid, so that the program behaves in
 * the same way, and executes the same instructions, on every machine; see "answers" below.
 *
 * Every thread has its own counters, so no locks are needed. It has 16 of them and each block
 * uses the one chosen by its address: an "add" to a place in memory has to wait for the
 * previous "add" to the same place, and with one counter these waits make a run half as long again.
 *
 * The results are written to the file descriptor whose number is the argument of the client.
 * It is opened by count.py and inherited by all the processes. (A file name would not do: the
 * sandbox in which lake runs the kernel has a read-only file system.) Each line is one write:
 *     start PID      a process, or a new program after execve, has begun
 *     exec PID N     it is about to call execve
 *     wait PID N     it is about to wait for a child
 *     end PID N      it has ended
 *     lost PID       something happened that this client cannot count
 * N is the number of instructions since the previous line of this PID that has a number, so the
 * sum of all N is the count of the whole process tree. A process that was killed or that got
 * away from DynamoRIO has no "end", and count.py then refuses the result. (The line "wait" is
 * for the first process of the sandbox, which may be killed when it has nothing left to do.)
 */
#include <syscall.h>
#include "dr_api.h"
#include "drmgr.h"
#include "drreg.h"

#define COUNTERS 16                 /* counters of a thread */
#define THREADS 4096                /* threads of a process at the same time, at most */
#define SLOTS (COUNTERS + 1)        /* and one more place, for the cpuid instruction */

static file_t out;                  /* where the lines go */
static process_id_t pid;            /* this process */
static reg_id_t seg;                /* the counters of a thread are at seg:[off], */
static uint off;                    /*   in its thread-local storage */
static void *lock;                  /* protects the variables below */
static uint64 *running[THREADS];    /* where the counters of the running threads are */
static uint64 ended;                /* sum of the counters of the threads that have ended */
static uint64 written;              /* sum of the numbers written so far */

static uint64
sum(uint64 *counters)
{
    uint64 s = 0;
    int i;
    for (i = 0; i < COUNTERS; i++)
        s += counters[i];
    return s;
}

/* Write a line with the number of instructions since the last such line. */
static void
write_count(const char *what)
{
    uint64 all;
    int i;
    dr_mutex_lock(lock);
    all = ended;
    for (i = 0; i < THREADS; i++) {
        if (running[i] != NULL)
            all += sum(running[i]);
    }
    dr_fprintf(out, "%s %d %llu\n", what, (int)pid, (unsigned long long)(all - written));
    written = all;
    dr_mutex_unlock(lock);
}

/* Which processor the program sees. The C library (memcpy, strlen, ...) and GMP choose their code
 * by what the instruction cpuid says about features, model and caches, and the count would
 * depend on the machine. So we change the answers to those of one processor, an AMD EPYC 7763,
 * reduced to the features that all x86-64 servers since 2017 have (AVX2, but no AVX-512).
 * cpuid gets a number (leaf) in eax and answers in eax, ebx, ecx, edx: of each answer we keep the
 * bits of "keep" and set those of "set". The feature ERMS is left out on purpose: with it, the C
 * library copies up to half a megabyte with one "rep movsb", which counts as one instruction, so a
 * lot of work would count as almost nothing. Other leaves (such as the size of the area where the
 * registers are saved) keep the true answer; they do not matter for the choice. */
#define ALL 0xffffffff
static const struct {
    uint leaf, keep[4], set[4];
} answers[] = {
    { 0, { 0, 0, 0, 0 }, { 0x10, 0x68747541, 0x444d4163, 0x69746e65 } }, /* "AuthenticAMD" */
    { 1, { 0, ALL, 0x7ed83203, ALL }, { 0x00a00f11, 0, 0, 0 } },         /* family 25, model 1 */
    { 4, { 0, 0, 0, 0 }, { 0, 0, 0, 0 } },                               /* only for Intel */
    { 7, { 0, 0x00080129, 0, 0 }, { 0, 0, 0, 0 } },         /* AVX2, BMI1, BMI2, ADX */
    { 0x80000000, { 0, 0, 0, 0 }, { 0x80000008, 0x68747541, 0x444d4163, 0x69746e65 } },
    { 0x80000005, { 0, 0, 0, 0 }, { 0, 0, 0x20080140, 0x20080140 } },    /* 32 KB level 1 */
    { 0x80000006, { 0, 0, 0, 0 }, { 0, 0, 0x02006140, 0x01009140 } },    /* 512 KB, 32 MB */
    { 0x80000008, { ALL, 0, 0, 0 }, { 0, 0, 0x3003, 0 } },               /* 4 threads */
    { 0x8000001d, { 0, 0, 0, 0 }, { 0, 0, 0, 0 } },         /* use the two leaves above */
};

/* Before cpuid: remember the leaf. */
static void
before_cpuid(void)
{
    dr_mcontext_t mc = { sizeof(mc), DR_MC_INTEGER };
    dr_get_mcontext(dr_get_current_drcontext(), &mc);
    ((uint64 *)((byte *)dr_get_dr_segment_base(seg) + off))[COUNTERS] = mc.xax;
}

/* After cpuid: change its answer. */
static void
after_cpuid(void)
{
    uint leaf = (uint)((uint64 *)((byte *)dr_get_dr_segment_base(seg) + off))[COUNTERS];
    dr_mcontext_t mc = { sizeof(mc), DR_MC_INTEGER };
    size_t i;
    dr_get_mcontext(dr_get_current_drcontext(), &mc);
    for (i = 0; i < sizeof(answers) / sizeof(answers[0]); i++) {
        if (answers[i].leaf == leaf) {
            mc.xax = (mc.xax & answers[i].keep[0]) | answers[i].set[0];
            mc.xbx = (mc.xbx & answers[i].keep[1]) | answers[i].set[1];
            mc.xcx = (mc.xcx & answers[i].keep[2]) | answers[i].set[2];
            mc.xdx = (mc.xdx & answers[i].keep[3]) | answers[i].set[3];
        }
    }
    dr_set_mcontext(dr_get_current_drcontext(), &mc);
}

/* The number of instructions of a block; DynamoRIO passes it on to insert_event as data. */
static dr_emit_flags_t
analysis_event(void *dc, void *tag, instrlist_t *block, bool for_trace, bool translating,
               void **data)
{
    ptr_uint_t n = 0;
    instr_t *in;
    for (in = instrlist_first_app(block); in != NULL; in = instr_get_next_app(in))
        n++;
    *data = (void *)n;
    return DR_EMIT_DEFAULT;
}

/* DynamoRIO calls this for each instruction of the block; we act at the first one, and at cpuid.
 * The inserted "add" changes the arithmetic flags, so drreg saves them where they are in use. */
static dr_emit_flags_t
insert_event(void *dc, void *tag, instrlist_t *block, instr_t *in, bool for_trace,
             bool translating, void *data)
{
    int i = (int)(((ptr_uint_t)dr_fragment_app_pc(tag) >> 3) % COUNTERS);
    if (instr_get_opcode(in) == OP_cpuid) {
        dr_insert_clean_call_ex(dc, block, in, before_cpuid, DR_CLEANCALL_READS_APP_CONTEXT, 0);
        dr_insert_clean_call_ex(dc, block, instr_get_next(in), after_cpuid,
                                DR_CLEANCALL_READS_APP_CONTEXT |
                                DR_CLEANCALL_WRITES_APP_CONTEXT, 0);
    }
    if (!drmgr_is_first_instr(dc, in))
        return DR_EMIT_DEFAULT;
    if (drreg_reserve_aflags(dc, block, in) != DRREG_SUCCESS)
        dr_fprintf(out, "lost %d\n", (int)pid);
    instrlist_meta_preinsert(block, in, INSTR_CREATE_add(dc,
        opnd_create_far_base_disp(seg, DR_REG_NULL, DR_REG_NULL, 0, off + 8 * i, OPSZ_8),
        OPND_CREATE_INT32((int)(ptr_uint_t)data)));
    drreg_unreserve_aflags(dc, block, in);
    return DR_EMIT_DEFAULT;
}

/* A new thread. (The memory of its counters may have been used before: set them to 0.) */
static void
thread_init_event(void *dc)
{
    uint64 *mine = (uint64 *)((byte *)dr_get_dr_segment_base(seg) + off);
    int i;
    for (i = 0; i < COUNTERS; i++)
        mine[i] = 0;
    dr_mutex_lock(lock);
    for (i = 0; i < THREADS && running[i] != NULL; i++)
        ;
    if (i < THREADS)
        running[i] = mine;
    /* A child made by vfork is a "thread" with another process id: we do not support this. */
    if (i == THREADS || dr_get_process_id() != pid)
        dr_fprintf(out, "lost %d\n", (int)pid);
    dr_mutex_unlock(lock);
}

static void
thread_exit_event(void *dc)
{
    uint64 *mine = (uint64 *)((byte *)dr_get_dr_segment_base(seg) + off);
    int i;
    dr_mutex_lock(lock);
    for (i = 0; i < THREADS; i++) {
        if (running[i] == mine) {
            running[i] = NULL;
            ended += sum(mine);
        }
    }
    dr_mutex_unlock(lock);
}

static void
exit_event(void)
{
    write_count("end");
}

/* A child made by fork has one thread and a copy of our variables: start again from 0. (The lock
 * is new, because another thread of the parent may have held the old one.) */
static void
fork_event(void *dc)
{
    int i;
    for (i = 0; i < THREADS; i++)
        running[i] = NULL;
    ended = written = 0;
    lock = dr_mutex_create();
    pid = dr_get_process_id();
    thread_init_event(dc);
    dr_fprintf(out, "start %d\n", (int)pid);
}

/* The system calls before which we write the count. execve replaces the program, and our
 * variables with it; a process that waits for a child may be killed soon after. */
static bool
is_interesting(void *dc, int nr)
{
    return nr == SYS_execve || nr == SYS_execveat || nr == SYS_wait4;
}

static bool
syscall_event(void *dc, int nr)
{
    if (is_interesting(dc, nr))
        write_count(nr == SYS_wait4 ? "wait" : "exec");
    return true;
}

DR_EXPORT void
dr_client_main(client_id_t id, int argc, const char *argv[])
{
    drreg_options_t ops = { sizeof(ops), 1, false };
    char path[32];
    int fd = 0;
    const char *p;
    for (p = argc == 2 ? argv[1] : ""; *p >= '0' && *p <= '9'; p++)
        fd = 10 * fd + (*p - '0');
    /* Open the file behind the descriptor once more, for the client alone: bwrap closes all the
     * descriptors that it does not know, but DynamoRIO does not let a program close this one. */
    dr_snprintf(path, sizeof(path), "/proc/self/fd/%d", fd);
    out = fd < 3 ? INVALID_FILE : dr_open_file(path, DR_FILE_WRITE_APPEND);
    pid = dr_get_process_id();
    lock = dr_mutex_create();
    if (out == INVALID_FILE || !drmgr_init() || drreg_init(&ops) != DRREG_SUCCESS ||
        !dr_raw_tls_calloc(&seg, &off, SLOTS, 0)) {
        dr_fprintf(STDERR, "icount_client: cannot start\n");
        dr_abort();
    }
    dr_fprintf(out, "start %d\n", (int)pid);
    dr_register_exit_event(exit_event);
    dr_register_fork_init_event(fork_event);
    dr_register_filter_syscall_event(is_interesting);
    drmgr_register_pre_syscall_event(syscall_event);
    drmgr_register_thread_init_event(thread_init_event);
    drmgr_register_thread_exit_event(thread_exit_event);
    drmgr_register_bb_instrumentation_event(analysis_event, insert_event, NULL);
}
