#!/usr/bin/env python3
"""
run_kernels.py -- check an export with the required kernels, one at a time (RULES.md 4.4, 6).

  run_kernels.sh --export FILE --out DIR [--only ID[,ID...]] [--also ID[,ID...]]
                 [--keep-going] [--record] [--board NAME] [--config FILE]
  run_kernels.sh --export FILE --out DIR --counter TOOLS [--record] [--board NAME] [--config FILE]

All programs are the ones bundled with the judging toolchain (Lean v4.36.0).  With --board the
judging toolchain, the challenge export and the kernels are those of the base of this board, if it
has one of its own (judge/cfg.py).  Required (config.json, judging.kernels):

  lean       lake comparator --challenge-from-export judge/challenge/challenge.ndjson
                             --solution-from-export FILE
             Compares the statement of the theorem, and every declaration the statement
             depends on, with the frozen challenge export; walks the axioms of the proof
             (only the three permitted ones); replays the whole export in Lean's kernel.
             lake builds its own bubblewrap sandbox for the kernel.
  con-ron    con-ron --jobs=N FILE, in the sandbox of sandbox.py.

Optional (judging.optional_kernels; run only when named with --also, after the required
ones; their results are listed under "optional" and never change "all_pass" or the exit
status):

  con-leche  con-leche --jobs=N FILE, in the sandbox of sandbox.py.  Too slow on the
             baseline proof to be required (well over an hour with 4 workers).
  nanoda     nanoda_bin with a configuration file (permitted axioms; any other axiom in
             the file is an error; explicit thread count), in the sandbox of sandbox.py.
             Its worker stack is fixed, and it aborts on some large shared proof terms.

Which kernels are required is decided by config.json alone; the three runners below
serve either list.

With --counter no kernel is run in this way.  Instead Lean's kernel (the whole command "lake
comparator" as above) is run once under the instruction counter in TOOLS, which cost/setup.sh
installed: cost/count.py, with a time limit of its own (config.json, judging.count_seconds, or
judging.record_count_seconds with --record, which is for the record run after the merge) and the
memory limit of a kernel.  The report then has "count", with the same fields as a kernel, and
"instructions", the number, or null if there is none.  The result is pass, timeout, memory, or
error for everything else: the kernel did not accept the export, or the counter failed.

Each kernel has a wall-clock limit and a memory limit (config.json: limits.kernel_seconds, or
kernel_seconds of the board, or with --record its record_kernel_seconds) and an explicit
thread count; none is ever run with its default.  The kernels are trusted programs
reading an untrusted file; the sandbox is a second line of defence.

DIR receives kernels.json and one log per kernel.  For each kernel:
  result   pass     the kernel accepted the export
           fail     the kernel REJECTED the export (its own verdict)
           timeout  the time limit was reached without a verdict
           error    the kernel did not reach a verdict for another reason: out of memory,
                    a crash, or it declined the input ("detail" says which)
           not-run  an earlier kernel did not pass (without --keep-going)
Only "pass" is a pass; a timeout or an error is neither a pass nor a rejection.
Exit status: 0 every kernel passed (or there is a count); 1 at least one did not (or there is
none); 2 the kernels could not be run at all (missing toolchain, sandbox or challenge export: nothing was learned).
"""
import argparse, hashlib, json, os, shutil, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sandbox
from cfg import for_board
from build_export import toolchain_dir, tool_output

OK_LINE = "Your solution is okay!"


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def classify(rep, fail_codes):
    """Map a sandbox report to (result, detail).  fail_codes: the exit statuses by which
    the kernel itself says 'rejected'.  Everything that is not a verdict of the kernel is
    'timeout' or 'error'."""
    s = rep["status"]
    if s == "ok":
        return "pass", "accepted"
    if s == "timeout":
        return "timeout", "no verdict within %d s" % rep["limits"]["seconds"]
    if s == "memory":
        return "error", "out of memory: more than %d MB" % rep["limits"]["memory_mb"]
    if s == "exit" and rep["exit_code"] in fail_codes:
        return "fail", "rejected (exit status %d)" % rep["exit_code"]
    if s == "exit" and rep["exit_code"] > 128:   # bwrap reports a child killed by signal N as 128 + N
        return "error", "crashed (signal %d inside the sandbox)" % (rep["exit_code"] - 128)
    if s == "exit":
        return "error", "exit status %d, which is not a verdict" % rep["exit_code"]
    if s == "signal":
        return "error", "crashed or was killed (signal %d)" % rep["signal"]
    return "error", rep.get("error") or s


def kernel_seconds(cfg, board, record=False):
    """The time limit of each kernel: the board's own, or the general one.  record: after the merge."""
    own = cfg["boards"][board] if board else {}
    return (own.get("record_kernel_seconds") if record else None) or own.get("kernel_seconds") or cfg["limits"]["kernel_seconds"]


def last_line(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        lines = [l for l in f.read()[-20000:].splitlines() if l.strip()]
    return lines[-1][:300] if lines else ""


def run_lean(cfg, tc, export, out, limits):
    """Lean's kernel, statement comparison and axiom walk: lake comparator on two exports."""
    d = os.path.join(out, "lean"); os.makedirs(d)
    shutil.copyfile(os.path.join(HERE, "challenge", "comparator.json"), os.path.join(d, "comparator.json"))
    with open(os.path.join(d, "lean-toolchain"), "w") as f:
        f.write(cfg["judging"]["toolchain"] + "\n")
    with open(os.path.join(d, "lake-manifest.json"), "w") as f:      # lake wants one; there are no packages
        json.dump({"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "judge",
                   "lakeDir": ".lake"}, f)
    log = os.path.join(out, "lean.log")
    rep = sandbox.run_command(
        [os.path.join(tc, "bin", "lake"), "comparator", "--config", "comparator.json",
         "--challenge-from-export", os.path.join(HERE, cfg["challenge"]["export"]),
         "--solution-from-export", export],
        sandbox=False, chdir=d, env=[("PATH", "%s/bin:/usr/bin:/bin" % tc), ("HOME", d)],
        seconds=limits["kernel_seconds"], memory_mb=limits["memory_mb"], stack_unlimited=True,
        stdout=log, stderr=log)
    # lake comparator: 0 accepted, 1 rejected, 2 could not start
    result, detail = classify(rep, (1,))
    if result == "pass" and last_line(log) != OK_LINE:
        result, detail = "error", "exit status 0 without the closing line %r" % OK_LINE
    if result == "fail":
        detail = "rejected by lake comparator: " + last_line(log)
    return rep, result, detail


def run_nanoda(cfg, tc, export, out, limits, threads):
    d = os.path.join(out, "nanoda"); os.makedirs(d)
    with open(os.path.join(d, "nanoda.json"), "w") as f:
        json.dump({"use_stdin": False, "export_file_path": "/judge/export.ndjson",
                   "permitted_axioms": cfg["allowed_axioms"], "unpermitted_axiom_hard_error": True,
                   "num_threads": threads, "nat_extension": True, "string_extension": True,
                   "print_success_message": True}, f, indent=1)
    log = os.path.join(out, "nanoda.log")
    rep = sandbox.run_command(
        ["/judge/toolchain/bin/nanoda_bin", "/work/nanoda.json"], chdir="/work",
        binds=[("ro", tc, "/judge/toolchain"), ("ro", export, "/judge/export.ndjson"), ("rw", d, "/work")],
        env=[("PATH", "/judge/toolchain/bin:/usr/bin")],
        seconds=limits["kernel_seconds"], memory_mb=limits["memory_mb"], stack_unlimited=True,
        stdout=log, stderr=log)
    # nanoda has no exit status that means only "rejected": it returns 1 for an error it
    # reports, 2 for input it cannot parse and 101 when it panics, which is also how it
    # refuses a declaration that does not type-check.  All three count as a rejection
    # here, with nanoda's last line of output as the reason.
    result, detail = classify(rep, (1, 2, 101))
    if result == "fail":
        detail = "rejected or aborted (exit status %d): %s" % (rep["exit_code"], last_line(log))
    return rep, result, detail


def run_conron(cfg, tc, export, out, limits, threads, program="con-ron"):
    d = os.path.join(out, program); os.makedirs(d)
    log = os.path.join(out, program + ".log")
    rep = sandbox.run_command(
        ["/judge/toolchain/bin/" + program, "--jobs=%d" % threads, "/judge/export.ndjson"], chdir="/work",
        binds=[("ro", tc, "/judge/toolchain"), ("ro", export, "/judge/export.ndjson"), ("rw", d, "/work")],
        env=[("PATH", "/judge/toolchain/bin:/usr/bin")],
        seconds=limits["kernel_seconds"], memory_mb=limits["memory_mb"], stack_unlimited=True,
        stdout=log, stderr=log)
    # con-ron and con-leche: 0 accepted, 1 rejected, 2 declined (for example a use of sorryAx),
    # 3 usage or internal error, which includes running out of their own fuel on a long computation
    result, detail = classify(rep, (1,))
    if rep["status"] == "exit" and rep["exit_code"] in (1, 2, 3):
        detail = "%s (exit status %d): %s" % ({1: "rejected", 2: "declined the input, no verdict", 3: "gave up, no verdict"}[rep["exit_code"]],
                                               rep["exit_code"], last_line(log))
    return rep, result, detail


def run_conleche(cfg, tc, export, out, limits, threads):
    """con-leche, the Lean original of con-ron (same command line and exit statuses)."""
    return run_conron(cfg, tc, export, out, limits, threads, program="con-leche")


def run_count(cfg, tc, export, out, tools, record=False):
    """The score of a board ranked by instructions: cost/count.py, watched like a kernel.
    record: this is the record run, which has more time, as for the build (build_export.py).
    Returns (sandbox report, result, detail, number of instructions or None)."""
    d = os.path.join(out, "count"); os.makedirs(d)
    log = os.path.join(out, "count.log"); number = os.path.join(d, "count.json")
    rep = sandbox.run_command(
        [sys.executable, "-I", os.path.join(HERE, "cost", "count.py"), "--tools", tools, "--lean", tc,
         "--challenge", os.path.dirname(os.path.join(HERE, cfg["challenge"]["export"])),
         "--export", export, "--out", number],
        sandbox=False, chdir=d, env=[("PATH", "/usr/bin:/bin"), ("TMPDIR", d)],      # its files stay in d
        seconds=cfg["judging"]["record_count_seconds" if record else "count_seconds"],
        memory_mb=cfg["limits"]["memory_mb"], stack_unlimited=True, stdout=log, stderr=log)
    n = None
    if rep["status"] == "ok":
        try:
            with open(number, encoding="utf-8") as f:
                c = json.load(f)
            if c["accepted"] is True and type(c["instructions"]) is int and c["instructions"] > 0:
                n = c["instructions"]
        except (OSError, ValueError, KeyError, TypeError):
            pass
    shutil.rmtree(d, ignore_errors=True)
    if n is not None:
        return rep, "pass", "accepted, {:,} instructions".format(n), n
    if rep["status"] == "timeout":
        return rep, "timeout", "no number within the time limit of %d s" % rep["limits"]["seconds"], None
    if rep["status"] == "memory":
        return rep, "memory", "no number within the memory limit of %d MB" % rep["limits"]["memory_mb"], None
    if rep["status"] == "ok":
        return rep, "error", "count.py ended without a usable number", None
    return rep, "error", last_line(log) or classify(rep, ())[1], None


def clear(out, name):
    """Remove what an earlier run left under this name."""
    for stale in (os.path.join(out, name), os.path.join(out, name + ".log")):
        if os.path.isdir(stale):
            shutil.rmtree(stale)
        elif os.path.exists(stale):
            os.remove(stale)


def facts(name, rep, result, detail):
    """What the report says about one run, which it also prints."""
    print("run_kernels: %s: %s (%s), %.0f s, %d MB" % (name, result, detail, rep["wall_seconds"], rep["peak_memory_mb"]),
          flush=True)
    return {"result": result, "detail": detail, "seconds": rep["wall_seconds"], "cpu_seconds": rep["cpu_seconds"],
            "peak_memory_mb": rep["peak_memory_mb"], "max_process_rss_mb": rep["max_process_rss_mb"],
            "exit_code": rep["exit_code"], "signal": rep["signal"]}


RUNNERS = {"lean": run_lean, "nanoda": run_nanoda, "con-ron": run_conron, "con-leche": run_conleche}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--export", required=True); ap.add_argument("--out", required=True)
    ap.add_argument("--only", help="comma-separated ids of required kernels (default: all, in the configured order)")
    ap.add_argument("--also", help="comma-separated ids of optional kernels to run as well (not binding)")
    ap.add_argument("--keep-going", action="store_true", help="run the remaining kernels after one did not pass")
    ap.add_argument("--counter", metavar="TOOLS", help="count the instructions of Lean's kernel instead (cost/setup.sh TOOLS)")
    ap.add_argument("--record", action="store_true", help="the time limits of the record run after the merge, where there are any")
    ap.add_argument("--board", metavar="NAME", help="the board, for the base that it names")
    ap.add_argument("--config", default=os.environ.get("FLT_JUDGE_CONFIG") or os.path.join(HERE, "config.json"))
    a = ap.parse_args()
    with open(a.config, "rb") as f:
        raw = f.read()
    cfg = json.loads(raw.decode("utf-8"))
    if a.board is not None and a.board not in cfg["boards"]:
        ap.error("--board must be one of: %s" % ", ".join(cfg["boards"]))
    cfg = for_board(cfg, a.board)
    export = os.path.abspath(a.export); out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    report = {"config_sha256": hashlib.sha256(raw).hexdigest(), "all_pass": False, "error": None, "kernels": [], "optional": [],
              "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}

    def finish(code, error=None):
        report["error"] = error
        with open(os.path.join(out, "kernels.json"), "w", encoding="utf-8") as f:
            json.dump(report, f, indent=1); f.write("\n")
        if error:
            print("run_kernels: %s" % error, file=sys.stderr)
        return code

    tc, version = toolchain_dir(cfg, "judging")
    if tc is None:
        return finish(2, "the judging toolchain %s was not found (got: %s)" % (cfg["judging"]["toolchain"], version))
    challenge = os.path.join(HERE, cfg["challenge"]["export"])
    if not os.path.isfile(challenge) or sha256_file(challenge) != cfg["challenge"]["sha256"]:
        return finish(2, "judge/%s is missing or is not the frozen challenge export" % cfg["challenge"]["export"])
    if not os.path.isfile(export):
        return finish(2, "no export at %s" % export)
    if sandbox.self_test("bwrap") != 0:
        return finish(2, "the bubblewrap sandbox does not work on this machine")
    before = sha256_file(export)
    report["export"] = {"sha256": before, "bytes": os.path.getsize(export)}
    report["toolchain"] = {"name": cfg["judging"]["toolchain"], "lean": version,
                           "nanoda": (tool_output([os.path.join(tc, "bin", "nanoda_bin"), "--help"]) or "").split("\n")[0]}
    if a.counter:
        name = "Count of the instructions"
        print("run_kernels: %s ..." % name, flush=True)
        clear(out, "count")
        rep, result, detail, n = run_count(cfg, tc, export, out, os.path.abspath(a.counter), a.record)
        report["count"] = dict({"id": "count", "name": name, "threads": 1, "log": "count.log"},
                               **facts(name, rep, result, detail))
        if sha256_file(export) != before:
            return finish(2, "the export changed while the instructions were counted")
        report["instructions"] = n
        return finish(0 if n is not None else 1)
    wanted = a.only.split(",") if a.only else [k["id"] for k in cfg["judging"]["kernels"]]
    also = a.also.split(",") if a.also else []
    optional = [k for k in cfg["judging"].get("optional_kernels", []) if k["id"] in also]
    unknown = sorted(set(also) - set(k["id"] for k in optional))
    if unknown:
        return finish(2, "not an optional kernel of the configuration: %s" % ", ".join(unknown))
    limits = dict(cfg["limits"], kernel_seconds=kernel_seconds(cfg, a.board, a.record))
    stopped = False
    for k in cfg["judging"]["kernels"] + optional:
        binding = k not in optional
        if binding and k["id"] not in wanted:
            continue
        entry = {"id": k["id"], "name": k["name"], "threads": k["threads"], "result": "not-run", "detail": None,
                 "seconds": 0, "cpu_seconds": 0, "peak_memory_mb": 0, "max_process_rss_mb": 0,
                 "exit_code": None, "signal": None, "log": k["id"] + ".log"}
        report["kernels" if binding else "optional"].append(entry)
        if stopped:                               # a required kernel did not pass: nothing more is run
            continue
        clear(out, k["id"])
        print("run_kernels: %s ..." % k["name"], flush=True)
        if k["id"] == "lean":
            rep, result, detail = run_lean(cfg, tc, export, out, limits)
        else:
            rep, result, detail = RUNNERS[k["id"]](cfg, tc, export, out, limits, k["threads"])
        entry.update(facts(k["name"], rep, result, detail))
        if result != "pass" and binding and not a.keep_going:
            stopped = True
    if sha256_file(export) != before:
        return finish(2, "the export changed while the kernels were running")
    results = [e["result"] for e in report["kernels"]]
    report["all_pass"] = bool(results) and all(r == "pass" for r in results) and len(results) == len(cfg["judging"]["kernels"])
    return finish(0 if report["all_pass"] else 1)


if __name__ == "__main__":
    sys.exit(main())
