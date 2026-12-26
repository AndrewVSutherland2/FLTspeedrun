#!/usr/bin/env python3
"""Tests of the real instruction counter: small C programs, counted as the judge counts Lean's kernel.

  judge/cost/setup.sh TOOLS                        (once)
  python3 -I judge/tests/real_counter.py TOOLS

Each program takes the place of lake in cost/count.py.  So DynamoRIO, the client icount_client.c and the
evaluation of its lines are those of the judge.  This needs gcc, as setup.sh does, but neither Lean nor
bubblewrap, and TOOLS can be anywhere.  ci.yml runs it; it takes a few seconds.
"""
import os, subprocess, sys, tempfile
from pathlib import Path

JUDGE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(JUDGE / "cost"))
import count

FAILED = []

# work() executes 100 million instructions.  TEST is the name of the test, a string.
PROGRAM = r"""
#define _GNU_SOURCE
#include <cpuid.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static sem_t done;

/* The processor that the client shows, whatever the real one is: an AMD EPYC 7763 without ERMS. */
static int processor(void)
{
    unsigned a, b, c, d, model;
    __cpuid(1, model, b, c, d);
    __cpuid_count(7, 0, a, b, c, d);
    return model == 0x00a00f11 && !(b >> 9 & 1) /* ERMS */ && !(b >> 16 & 1) /* AVX-512 */;
}

static void copy(int times, size_t size)
{
    char *a = malloc(size), *b = malloc(size);
    memset(a, 1, size);
    while (times--) {
        memcpy(b, a, size);
        __asm__ volatile ("" : : "r"(b) : "memory");          /* so that no copy is left out */
    }
}

static void work(void)
{
    long n = 50000000;
    __asm__ volatile ("1: dec %0\n jnz 1b" : "+r"(n) : : "cc");
}

static void *thread(void *stay)
{
    work();
    sem_post(&done);
    while (stay)
        pause();
    return NULL;
}

int main(int argc, char **argv)
{
    int i, status = 0;
    pid_t pid = 0;
    pthread_t t[3];
    if (argc == 2) {                                  /* the program that "exec" starts */
        work();
        return 0;
    }
    sem_init(&done, 0, 0);
    if (!strcmp(TEST, "processor")) {
        if (!processor())
            return 1;
    } else if (!strcmp(TEST, "large")) {
        copy(1000, 1 << 20);
    } else if (!strcmp(TEST, "small")) {
        copy(4000, 1 << 18);
    } else if (!strcmp(TEST, "vfork")) {
        if ((pid = vfork()) == 0)
            _exit(0);
    } else if (!strcmp(TEST, "exec")) {
        if ((pid = fork()) == 0) {
            work();
            execl(argv[0], argv[0], "child", NULL);
            _exit(1);
        }
    } else {                                          /* "threads" end, those of "exit_group" do not */
        for (i = 0; i < 3; i++)
            pthread_create(&t[i], NULL, thread, strcmp(TEST, "threads") ? &done : NULL);
        work();
        for (i = 0; i < 3; i++)
            sem_wait(&done);
        for (i = 0; i < 3 && !strcmp(TEST, "threads"); i++)
            pthread_join(t[i], NULL);
    }
    if (pid && (waitpid(pid, &status, 0) != pid || status))
        return 1;
    puts("Your solution is okay!");
    fflush(stdout);
    syscall(SYS_exit_group, 0);
}
"""


def counted(tools, tmp, test):
    """The count of the program for this test, or the reason why there is none."""
    lean = tmp / test
    for d in ("bin", "work"):
        (lean / d).mkdir(parents=True)
    subprocess.run(["gcc", "-O1", "-Wall", "-Werror", "-pthread", '-DTEST="%s"' % test, "-o", lean / "bin" / "lake", "-x", "c", "-"],
                   input=PROGRAM, text=True, check=True)
    try:
        return count.run(tools, lean, JUDGE / "challenge", tmp / "export.ndjson", lean / "work")
    except count.Refused as e:
        return str(e)


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: real_counter.py TOOLS")
    tools = Path(sys.argv[1]).resolve(strict=True)
    million = 10 ** 6
    with tempfile.TemporaryDirectory(prefix="real-counter-") as tmp:
        for test, what, least, most in (
                ("processor", "the program sees the processor that icount_client.c describes", 1, million),
                # Some C libraries copy with one instruction ("rep movsb") if the processor says that it is good at
                # it (ERMS).  Most do so only below half a megabyte.
                ("large", "1000 copies of 1 MiB with memcpy are counted in full", 50 * million, 200 * million),
                ("small", "4000 copies of 256 KiB with memcpy are counted in full", 50 * million, 200 * million),
                ("exec", "the instructions of a child, before and after its execve", 200 * million, 210 * million),
                ("threads", "the instructions of four threads", 400 * million, 410 * million),
                ("exit_group", "those of threads that still run when the process ends", 400 * million, 410 * million),
                ("vfork", "a child made by vfork is refused", None, None)):
            n = counted(tools, Path(tmp), test)
            ok = least <= n <= most if least and type(n) is int else not least and "reports a problem: lost" in str(n)
            print("%s  %s: %s" % ("PASS" if ok else "FAIL", what, n if type(n) is str else format(n, ",")))
            if not ok:
                FAILED.append(test)
    print("%d tests FAILED" % len(FAILED) if FAILED else "all tests passed")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
