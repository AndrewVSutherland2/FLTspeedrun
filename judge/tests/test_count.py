#!/usr/bin/env python3
"""Tests for the count of the instructions (run_kernels.py --counter, cost/count.py, cost/setup.sh) that
need neither Lean nor DynamoRIO: small programs stand in for them.  real_counter.py tests the real counter.

  python3 -I judge/tests/test_count.py
"""
import contextlib, io, json, os, shutil, subprocess, sys, tempfile, time
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE); sys.path.insert(0, os.path.join(JUDGE, "cost"))
import count, run_kernels

FAILED = []; COUNT = [0]
with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as _f:
    CFG = json.load(_f)


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:600] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


# ---- count.py: when the lines of the counter make a count (icount_client.c says what they mean)
# lake is process 100. It starts 101, which becomes bwrap; 1 and 2 are in the sandbox.
GOOD = ["start 100", "wait 100 10", "start 101", "exec 101 1", "start 101", "start 1", "wait 101 20", "start 2",
        "wait 1 300", "end 2 5000", "end 1 4", "end 101 2", "wait 100 30", "end 100 7"]


def total(lines):
    try:
        return count.total(list(lines), 100)
    except count.Refused as e:
        return str(e)


def without(line):
    return [s for s in GOOD if s != line]


def test_total():
    for what, lines, want in (
            ("one process", ["start 100", "end 100 7"], 7),
            ("all processes, from their start to their end", GOOD, 5374),
            ("an execve that failed: the process goes on", ["start 100", "exec 100 1", "exec 100 2", "end 100 3"], 6),
            ("a process number that is used again", GOOD + ["start 101", "end 101 1000"], 6374),
            ("process 1 of the sandbox may be killed while it waits", without("end 1 4"), 5370)):
        check("count: " + what, total(lines) == want, total(lines))
    for what, lines, why in (
            ("process 1 killed at another time", [s for s in GOOD if s not in ("end 1 4", "wait 1 300")],
             "the count of process 1 was lost (its last line is 'start')"),
            ("another process killed while it waits", without("end 101 2"),
             "the count of process 101 was lost (its last line is 'wait')"),
            ("the kernel killed", without("end 2 5000"), "the count of process 2 was lost"),
            ("lake killed", without("end 100 7"), "the count of process 100 was lost"),
            ("the client reports a loss", GOOD[:5] + ["lost 101"] + GOOD[5:], "reports a problem: lost 101"),
            ("no line at all", [], "the counter did not start"),
            ("another first process", ["start 101", "end 101 7"], "the counter did not start"),
            ("an end without a start", without("start 2"), "process 2: 'end' after 'None'"),
            ("two ends", GOOD + ["end 100 7"], "process 100: 'end' after 'end'"),
            ("two starts", ["start 100"] + GOOD, "process 100: 'start' after 'start'")):
        check("no count: " + what, why in str(total(lines)), total(lines))
    bad = ["", " ", "end 2", "start 2 5", "end 2 -5", "end 2 5.0", "end 2 5 6", "end  2 5", " end 2 5", "end 2 5 ",
           "end 2 5\n", "END 2 5", "end two 5", "end 2 0x5", "end 2 " + chr(0x665), "stop 2 5", "::error::x"]
    got = [total(GOOD[:k] + [b] + GOOD[k:]) for b in bad for k in (0, 9, len(GOOD))]
    check("no count: a line that the counter does not write", all("counter reports a problem" in str(g) for g in got), got)
    check("such a line is shown without control characters",
          total([chr(27) + "[31m" + chr(0x202e) + "x" * 200]).endswith("problem: ?[31m?" + "x" * 74))


# ---- count.py as a whole, with a program in the place of drrun that acts for lake too
DRRUN = """#!/bin/sh
# drrun -quiet -disable_traces -c CLIENT FD -- LAKE comparator ...
fd=$5
echo "start $$" >> /proc/self/fd/$fd
%s
"""


def test_count_py(tmp):
    if not shutil.which("bwrap", path="/usr/bin:/bin"):
        if os.environ.get("CI"):                  # ci.yml installs it: these tests must not be left out there
            check("count.py as a whole: bubblewrap is installed", False)
        else:
            print("SKIP  count.py as a whole: it needs bubblewrap")
        return
    lean = os.path.join(tmp, "lean"); tools = os.path.join(lean, "tools")
    os.makedirs(os.path.join(tools, "bin64"))
    export = os.path.join(tmp, "e.ndjson"); out = os.path.join(tmp, "result.json")
    open(export, "w").close()
    drrun = os.path.join(tools, "bin64", "drrun")
    okay = "echo 'Your solution is okay!'\n"

    def run(body, tools=tools):
        with open(drrun, "w") as f:
            f.write(DRRUN % body)
        os.chmod(drrun, 0o755)
        with open(out, "w") as f:
            f.write("an older result")
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "cost", "count.py"), "--tools", tools, "--lean", lean,
                            "--challenge", os.path.join(JUDGE, "challenge"), "--export", export, "--out", out],
                           stdin=subprocess.DEVNULL, capture_output=True, text=True)
        return p.returncode, open(out).read() if os.path.exists(out) else None, p.stderr

    end = 'echo "end $$ 1234" >> /proc/self/fd/$fd\n'
    rc, text, err = run(okay + end)
    check("count.py: an accepted export", rc == 0 and json.loads(text) == {"instructions": 1234, "accepted": True}, (rc, text, err))
    for what, body, why in (
            ("the kernel does not accept", "echo '::error::no'\n" + end + "exit 1", "not accepted (exit status 1)"),
            ("another last line", okay + "echo more\n" + end, "not accepted (exit status 0)"),
            ("no end", okay, "was lost"), ("a line of somebody else", okay + "echo x >> /proc/self/fd/$fd\n" + end, "a problem: x"),
            ("killed", okay + end + "kill -9 $$", "not accepted (exit status -9)")):
        rc, text, err = run(body)
        check("count.py: no result, and an older one is gone: " + what, rc == 1 and text is None and why in err
              and not any(line.startswith("::") for line in err.splitlines()), (rc, text, err))
    hidden = tempfile.mkdtemp(dir=tmp)
    rc, text, err = run(okay + end, tools=hidden)
    check("count.py: a counter that the sandbox of lake hides", rc == 1 and text is None and "sandbox hides" in err, (rc, err))


# ---- run_kernels.run_count: limits, and what is taken for a count.  Here a program stands in for count.py.
STAND_IN = """import json, os, subprocess, sys, time
out = sys.argv[sys.argv.index("--out") + 1]
def leave(x):
    with open(out, "w") as f: f.write(x if isinstance(x, str) else json.dumps(x))
%s
"""


def gone(pid):
    """Whether a process has ended (a zombie that nobody has waited for yet has)."""
    for _ in range(50):
        try:
            with open("/proc/%d/stat" % pid) as f:
                if f.read().rsplit(")", 1)[1].split()[0] == "Z":
                    return True
        except OSError:
            return True
        time.sleep(0.1)
    return False


def test_run_count(tmp):
    os.makedirs(os.path.join(tmp, "cost"))
    here, run_kernels.HERE = run_kernels.HERE, tmp
    os.environ["GH_TOKEN"] = "secret"
    cfg = json.loads(json.dumps(CFG))
    note = os.path.join(tmp, "note")

    def run(body, seconds=60, memory=2000, record=False):
        with open(os.path.join(tmp, "cost", "count.py"), "w") as f:
            f.write(STAND_IN % body)
        # the limit that does not apply is so long that its use would be noticed
        cfg["judging"].update({"count_seconds": 999, "record_count_seconds": 999, "record_" * record + "count_seconds": seconds})
        cfg["limits"]["memory_mb"] = memory
        out = tempfile.mkdtemp(dir=tmp)
        rep, result, detail, n = run_kernels.run_count(cfg, "/lean", "/export", out, "/tools", *[True] * record)
        check("  nothing but the log is left behind", os.listdir(out) == ["count.log"], os.listdir(out))
        return result, detail, n, rep

    try:
        r = run("leave({'instructions': 1311256721542, 'accepted': True})")
        check("run_count: a count", r[:3] == ("pass", "accepted, 1,311,256,721,542 instructions", 1311256721542), r)
        r = run("open(%r, 'w').write(json.dumps([sorted(os.environ), sys.argv[1:]])); sys.exit('no count')" % note)
        env, argv = json.load(open(note))
        check("run_count: the environment holds no token", set(env) <= {"PATH", "TMPDIR", "LC_CTYPE"}, env)
        check("run_count: the challenge export of the judge is used",
              argv[argv.index("--challenge") + 1] == os.path.join(tmp, "challenge"), argv)
        for what, body in (("exit status 1", "sys.exit('count.py: no count: not accepted')"),
                           ("exit status 1 with a number", "leave({'instructions': 5, 'accepted': True}); sys.exit('no count')"),
                           ("killed with a number", "leave({'instructions': 5, 'accepted': True}); os.kill(os.getpid(), 9)"),
                           ("no file", ""), ("not JSON", "leave('{')"), ("not an object", "leave([5])"),
                           ("not accepted", "leave({'instructions': 5, 'accepted': False})"),
                           ("accepted: 1", "leave({'instructions': 5, 'accepted': 1})"),
                           ("no number", "leave({'accepted': True})"), ("null", "leave({'instructions': None, 'accepted': True})"),
                           ("zero", "leave({'instructions': 0, 'accepted': True})"),
                           ("negative", "leave({'instructions': -5, 'accepted': True})"),
                           ("a fraction", "leave({'instructions': 5.0, 'accepted': True})"),
                           ("true", "leave({'instructions': True, 'accepted': True})"),
                           ("text", "leave({'instructions': '5', 'accepted': True})")):
            r = run(body)
            check("run_count: no count, and no limit: " + what, r[0] == "error" and r[1] and "accepted," not in r[1] and r[2] is None, r)
        # A limit ends all processes, also one in a session of its own, and a number that was left does not count.
        child = ("leave({'instructions': 5, 'accepted': True})\n"
                 "p = subprocess.Popen([sys.executable, '-c', %r], start_new_session=True)\n"
                 "open(" + repr(note) + ", 'w').write(str(p.pid))\ntime.sleep(60)")
        for record in (False, True):
            t = time.monotonic()
            r = run(child % "import time; time.sleep(60)", seconds=2, record=record)
            check("run_count: the time limit" + ", of the record run" * record, r[:3] == ("timeout", "no number within the time limit of 2 s", None)
                  and time.monotonic() - t < 30, r)
            check("run_count: no process is left after it", gone(int(open(note).read())))
        r = run(child % "import time; x = b'x' * (400 << 20); time.sleep(60)", memory=200)
        check("run_count: the memory limit, over all processes", r[:3] == ("memory", "no number within the memory limit of 200 MB", None), r)
        check("run_count: no process is left after it", gone(int(open(note).read())))
    finally:
        run_kernels.HERE = here
        del os.environ["GH_TOKEN"]


# ---- run_kernels.py --counter: its exit status and its report
def test_report(tmp):
    export = os.path.join(tmp, "e.ndjson"); seen = []

    def run(*options, change=False):
        with open(export, "w") as f:
            f.write("an export\n")

        def canned(cfg, tc, path, out, tools, record):
            seen.append((path, tools, record))
            if change:
                with open(path, "a") as f:
                    f.write("one more line\n")
            return dict.fromkeys(("wall_seconds", "cpu_seconds", "peak_memory_mb", "max_process_rss_mb", "exit_code", "signal"), 0), "pass", "accepted", 5

        out = tempfile.mkdtemp(dir=tmp)
        with mock.patch.multiple(run_kernels, run_count=canned, toolchain_dir=lambda *a: ("/lean", "Lean"), tool_output=lambda *a: None), \
                mock.patch.object(run_kernels.sandbox, "self_test", lambda *a: 0), \
                mock.patch.object(sys, "argv", ["run_kernels.py", "--export", export, "--out", out, "--counter", "/tools", *options]), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            rc = run_kernels.main()
        with open(os.path.join(out, "kernels.json"), encoding="utf-8") as f:
            return rc, json.load(f)

    rc, r = run()
    check("run_kernels.py --counter: the report has the number", rc == 0 and r["instructions"] == 5 and r["count"]["result"] == "pass"
          and r["error"] is None and seen == [(export, "/tools", False)], (rc, r, seen))
    rc, r = run("--record")
    check("run_kernels.py --counter --record: the record run", rc == 0 and seen[1:] == [(export, "/tools", True)], (rc, seen))
    rc, r = run(change=True)
    check("run_kernels.py --counter: no number if the export changed during the count", rc == 2 and "instructions" not in r
          and r["error"] == "the export changed while the instructions were counted", (rc, r))


# ---- cost/setup.sh, with programs in the place of those that it calls.  Each writes its name into the file "calls".
def test_setup(tmp):
    calls = os.path.join(tmp, "calls"); dest = os.path.join(tmp, "tools"); work = os.path.join(tmp, "tmp"); os.makedirs(work)

    def run(**programs):
        bin = tempfile.mkdtemp(dir=tmp)
        for name, body in dict({"curl": 'shift $(($# - 2)); echo junk > "$1"', "tar": "", "gcc": ""}, **programs).items():
            with open(os.path.join(bin, name), "w") as f:
                f.write('#!/bin/bash\necho "%s $*" >> %s\n%s\n' % (name, calls, body))
            os.chmod(os.path.join(bin, name), 0o755)
        open(calls, "w").close()
        p = subprocess.run([os.path.join(JUDGE, "cost", "setup.sh"), dest], stdin=subprocess.DEVNULL, capture_output=True, text=True,
                           env={"PATH": bin + ":/usr/bin:/bin", "TMPDIR": work})
        with open(calls) as f:
            return p.returncode, f.read().splitlines(), p.stderr

    rc, said, err = run(curl="exit 28")
    check("setup.sh: a download that fails", rc == 28 and len(said) == 1 and not os.path.exists(dest), (rc, said, err))
    options = said[0].split()
    check("setup.sh: only https, and limits on the time", all(o in options for o in ("--connect-timeout", "--max-time", "--speed-time"))
          and options[options.index("--proto") + 1] == "=https", options)
    rc, said, err = run()
    check("setup.sh: another archive than the pinned one is not opened", rc != 0 and [s.split()[0] for s in said] == ["curl"]
          and not os.path.exists(dest), (rc, said, err))
    # the archive is accepted, but the client cannot be compiled
    unpack = ('for x; do case $last in -C) d=$x;; esac; last=$x; done; mkdir -p "$d/bin64" "$d/lib64/release"\n'
              'touch "$d/License.txt" "$d/bin64/drrun" "$d/lib64/release/libdynamorio.so" "$d/lib64/release/libdrpreload.so"')
    broken = {"sha256sum": "", "tar": unpack, "gcc": 'ls "%s" >> %s; exit 1' % (dest, calls)}
    for empty in (False, True):                   # DEST may exist if it is empty
        if empty:
            os.makedirs(dest)
        rc, said, err = run(**broken)
        check("setup.sh: a failure after the download leaves nothing, so it can be repeated" + " (DEST was empty)" * empty,
              rc == 1 and "bin64" in said and not os.path.exists(dest) and os.listdir(work) == [], (rc, said, err))
    os.makedirs(dest); open(os.path.join(dest, "file"), "w").close()
    rc, said, err = run()
    check("setup.sh: a directory with content is refused before anything is loaded, and kept", rc == 2 and said == []
          and "not an empty directory" in err and os.listdir(dest) == ["file"], (rc, said, err))


def main():
    test_total()
    with tempfile.TemporaryDirectory(prefix="test-count-") as tmp:
        test_count_py(tmp)
    with tempfile.TemporaryDirectory(prefix="test-count-") as tmp:
        test_run_count(tmp)
    with tempfile.TemporaryDirectory(prefix="test-count-") as tmp:
        test_report(tmp)
    with tempfile.TemporaryDirectory(prefix="test-count-") as tmp:
        test_setup(tmp)
    with open(os.path.join(JUDGE, "cost", "setup.sh"), encoding="utf-8") as f:
        version = [line.split("=", 1)[1].strip() for line in f if line.startswith("version=")]
    check("config.json names the counter that setup.sh installs", ["DynamoRIO " + v for v in version] == [CFG["judging"]["counter"]],
          (version, CFG["judging"]["counter"]))
    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
