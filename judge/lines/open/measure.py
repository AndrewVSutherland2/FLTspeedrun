#!/usr/bin/env python3
"""
measure.py -- the formatted lines of a proof that defines syntax, for information (.github/workflows/formatted.yml).

  measure.py --tag TAG --proof DIR --base DIR --counter DIR --out RESULT.json [--work DIR]

  --tag TAG      the record, such as tokens-0043; it is copied into the result and has no other use
  --proof DIR    the proof directory of the record: its files, extracted from git objects (check_source.py --extract)
  --base DIR     the base of the board "lines", prepared by judge/setup_base.sh (FLT_JUDGE_BOARD=lines)
  --counter DIR  the counter, installed by judge/lines/open/setup.sh
  --out FILE     receives {"tag": TAG, "lines": N, "own": K}; the output of the counter is kept next to it (FILE.count, FILE.log)
  --work DIR     scratch directory; must not exist (default: a new one next to FILE)

The judge does not use this program or its counter, and no record depends on them.  The board "lines" has its own counter
(judge/lines/measure.py), which refuses a file that defines syntax and runs no code of it.  This one has to execute the
definitions, so CODE OF THE PROOF RUNS IN IT.  Therefore:
  * it runs in the sandbox, exactly as the judge's counter does (run_counter of judge/lines/measure.py): no network, an
    empty environment, the files, the base and the counter read-only, and limits on time, on the memory of the processes and
    on the size of a file; count.py also limits the number of processes.  A proof can still exhaust the machine, for example
    with many files; then its own count fails;
  * what it prints is read here, outside the sandbox, as untrusted data: two whole numbers within a range, or nothing.
Such code can still make the numbers of its own proof wrong.  It must not see another proof: one run is for one record.

Exit status: 0 there is a result; 1 this proof cannot be counted; 2 something is missing on this machine.
Standard library only.
"""
import argparse, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, JUDGE)
import sandbox
from build_export import stage, toolchain_dir
from cfg import for_board, load
from lines import measure as judged

NAME = "fltlines-open 1"        # with the version of Lean, it is in formatted.json; another way of counting needs another name
BOARD = "lines"                 # whose base is used: the layout is that of its version of Lean
# As "line_counter" in judge/config.json, with more time.
SPEC = {"command": ["/judge/counter/count", "/work", "--processes", "512"], "jobs": 4, "file_seconds": 300, "seconds": 1800, "memory_mb": 14000, "output_mb": 1}
MAX_LINES, MAX_OWN = 10 ** 7, 10 ** 5
TAG = re.compile(r"[a-z]{1,20}-[0-9]{4}")


def read_answer(raw, files):
    """(lines, own) from what the counter printed (bytes), or NoCount."""
    try:
        d = json.loads(raw.decode("utf-8"), object_pairs_hook=judged.once)
    except (ValueError, RecursionError) as e:
        raise judged.NoCount("the output of the counter is not one JSON object: %s" % e)
    if not isinstance(d, dict) or set(d) != {"lines", "own", "files"} or not all(type(x) is int for x in d.values()):
        raise judged.NoCount("the output of the counter does not have the agreed form")
    if d["files"] != files:
        raise judged.NoCount("the counter counted %d of %d files" % (d["files"], files))
    if not (1 <= d["lines"] <= MAX_LINES and 0 <= d["own"] <= MAX_OWN):
        raise judged.NoCount("%d lines and %d own commands are not plausible" % (d["lines"], d["own"]))
    return d["lines"], d["own"]


def measure(a, spec=SPEC):
    """(lines, own, the report of the sandbox).  NoCount: this proof has no count.  Broken: something is missing here."""
    cfg = for_board(load()[0], BOARD)
    tc, version = toolchain_dir(cfg, "build")
    if tc is None:
        raise judged.Broken("the pinned toolchain %s was not found (got: %s)" % (cfg["build"]["toolchain"], version))
    packages = os.path.join(os.path.abspath(a.base), ".lake", "packages")
    if not os.path.isfile(os.path.join(a.base, ".flt-base-ok")) or not os.path.isdir(packages):
        raise judged.Broken("%s is not a base directory (run judge/setup_base.sh with FLT_JUDGE_BOARD=%s)" % (a.base, BOARD))
    if not os.path.isfile(os.path.join(a.counter, "count")):
        raise judged.Broken("no counter at %s (run judge/lines/open/setup.sh)" % a.counter)
    if sandbox.self_test("bwrap") != 0:
        raise judged.Broken("the bubblewrap sandbox does not work on this machine")
    if a.work and os.path.exists(a.work):
        raise judged.Broken("the work directory %s already exists" % a.work)
    out = os.path.abspath(a.out)
    work = os.path.abspath(a.work) if a.work else tempfile.mkdtemp(prefix="lines-", dir=os.path.dirname(out))
    try:
        ws, tmp = os.path.join(work, "ws"), os.path.join(work, "tmp")
        os.makedirs(ws); os.makedirs(tmp)
        try:
            files = stage(a.proof, ws, cfg)["files"]
        except ValueError as e:
            raise judged.NoCount(str(e))
        rep, raw = judged.run_counter(spec, cfg, tc, packages, os.path.abspath(a.counter), ws, tmp, out + ".count", out + ".log", False)
    finally:
        # not shutil.rmtree, which gives up with an exception at a thousand nested directories: code of the proof can make them
        subprocess.run(["rm", "-rf", "--", work], stderr=subprocess.DEVNULL)
    if raw is None:
        raise judged.NoCount("the counter ended with %s after %d s, with at most %d MB of memory: %s" % (
            rep["status"], rep["wall_seconds"], rep["peak_memory_mb"], ascii(judged.last_line(out + ".log"))))
    return read_answer(raw, files) + (rep,)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--tag", "--proof", "--base", "--counter", "--out"):
        ap.add_argument(name, required=True)
    ap.add_argument("--work")
    a = ap.parse_args(argv)
    if not TAG.fullmatch(a.tag):
        ap.error("--tag must be the tag of a record")
    for old in (a.out, a.out + ".count", a.out + ".log"):
        if os.path.exists(old):
            os.remove(old)
    try:
        lines, own, rep = measure(a)
    except judged.NoCount as e:
        print("measure: %s: no count: %s" % (a.tag, str(e)[:500]), file=sys.stderr)
        return 1
    except (judged.Broken, OSError) as e:
        print("measure: %s" % e, file=sys.stderr)
        return 2
    with open(a.out, "w", encoding="utf-8") as f:
        json.dump({"tag": a.tag, "lines": lines, "own": own}, f); f.write("\n")
    print("measure: %s: %d lines, %d own commands, in %d s with at most %d MB of memory" % (a.tag, lines, own, rep["wall_seconds"], rep["peak_memory_mb"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
