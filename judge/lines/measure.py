#!/usr/bin/env python3
"""
measure.py -- the score of the leaderboard "lines", counted from the source, for judge.py --line-report.

  measure.py --board NAME --proof DIR --base DIR --counter DIR --out REPORT.json
             [--work DIR] [--record] [--config FILE]

  --board NAME   the board (judge/config.json); it must be ranked by "lines"
  --proof DIR    the proof directory: its files, extracted from git objects (check_source.py --extract)
  --base DIR     the base of the board, prepared by judge/setup_base.sh (FLT_JUDGE_BOARD=NAME)
  --counter DIR  the counter, installed by judge/lines/setup.sh
  --out FILE     receives the report; the output of the counter is kept next to it (FILE.count, FILE.log)
  --work DIR     scratch directory; must not exist (default: a new one next to FILE)
  --record       this is the record run, after the merge: record_seconds instead of seconds

Nothing of a build is used: the caller gives the source, and this program runs before the export of
the build is there.  Steps:
  1. The rules that need no Lean (source_rules.py).  If one is broken, the counter does not run.
  2. A fresh directory receives the permitted Lean files and the judge's own Lake files, as for a build.
  3. The counter runs in the sandbox of judge/sandbox.py: no network, everything read-only except /tmp,
     an empty environment, and the limits of the configuration on time, memory and output.
  4. Its answer is read as data, outside the sandbox, and its numbers must be plausible.

The counter reads hostile files, with Lean's parser and formatter.  If a file ever made it run code, that code
would be alone in the sandbox and could at most forge the answer.  Therefore the numbers are compared with what
this process finds itself ("plausible" in the configuration): there is a smallest number of lines and of
tokens, the tokens must agree up to a few percent with the count of judge/flttokens.py, which only reads text, and
there is a largest number of tokens for each line.  Anything else is an error, and somebody has to look at it.

THE COUNTER is one command (config.json, "line_counter": "command"), which judge/lines/counter/ has the
source of.  It gets the options --jobs N and --file-seconds S from the configuration, and in the sandbox it finds
  /work               the Lean files of the proof directory (also its working directory)
  /judge/counter      the directory --counter
  /judge/toolchain    the build toolchain of the base (its bin is the first entry of PATH)
  /judge/packages     the packages of the base, compiled; LEAN_PATH names them and the toolchain's library
and it exits with status 0 and prints one JSON object with exactly these keys:
  "score"        the number of lines, a positive integer, or null
  "tokens"       the number of tokens, a positive integer, or null
  "violations"   a list of objects {"rule", "file", "line", "word", "message"}: strings, and line a
                 number of at least 0.  It must not be empty if one of the numbers is null.
  "names"        {"unnamed": N, "files": {FILE: [NAME, ...]}}: the names that the counter saw declared in
                 each file, and the number of instances that Lean gives a name to.  See names.py.
If there are violations, the directory is refused, and the numbers are dropped.  Any other output, any
other exit status, and a limit that is reached mean that there is no count: the report has "error" then, and
the verdict of the judge is "error", never a score.

The report has "board", "ok", "lines", "tokens", "code_lines" (the lines of code of the files as they are, by
check_source.py; for information), "violations" (the first of them), "counts" (all of them, by rule), "problem" (a
string if the files cannot be read or are not permitted), "error" (a string if there is no count), "names",
"tokens_here" (the count of flttokens.py), "counter" (name, seconds, peak_memory_mb) and "config_sha256".
Exit status: 0 there is a report; 2 there is none: something is missing on this machine.
Standard library only.
"""
import argparse, hashlib, json, os, re, shutil, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import flttokens as ft
import sandbox
from check_source import count_lines
from build_export import stage, toolchain_dir
from cfg import for_board
from lines import source_rules

MAX_NUMBER = 10 ** 9
MAX_VIOLATIONS = 100            # violations in the report; all are counted
MAX_FILE_MB = 64                # any file that the counter writes, such as its text of one file
KEYS = {"score", "tokens", "violations", "names"}
TEXT = {"rule": 40, "file": 300, "word": 200, "message": 300}       # longer strings are cut


class Broken(Exception):
    """What the counter needs is not there: no statement about the submission, and no report."""


class NoCount(Broken):
    """The counter failed or reached a limit: a report with "error"."""


def once(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError("a key occurs twice")
    return d


def read_answer(raw):
    """The answer of the counter (bytes): (lines, tokens, violations, names), or NoCount."""
    try:
        d = json.loads(raw.decode("utf-8"), object_pairs_hook=once)
    except (ValueError, RecursionError) as e:
        raise NoCount("the output of the counter is not one JSON object: %s" % e)
    if not isinstance(d, dict) or set(d) != KEYS or not isinstance(d["violations"], list):
        raise NoCount("the output of the counter does not have the keys %s" % ", ".join(sorted(KEYS)))
    for k in ("score", "tokens"):
        if d[k] is not None and not (type(d[k]) is int and 0 < d[k] <= MAX_NUMBER):
            raise NoCount("the counter gave no usable number for %s" % k)
    for v in d["violations"]:
        if not (isinstance(v, dict) and set(v) == set(TEXT) | {"line"} and all(isinstance(v[k], str) for k in TEXT)
                and type(v["line"]) is int and 0 <= v["line"] <= MAX_NUMBER
                and re.fullmatch(r"[a-z][a-z0-9_-]{0,39}", v["rule"])):
            raise NoCount("the counter gave a violation that is not of the agreed form")
    if not d["violations"] and (d["score"] is None or d["tokens"] is None):
        raise NoCount("the counter gave neither numbers nor a violation")
    n = d["names"]
    if not (isinstance(n, dict) and set(n) == {"unnamed", "files"} and type(n["unnamed"]) is int and n["unnamed"] >= 0 and isinstance(n["files"], dict)
            and all(isinstance(x, list) and all(isinstance(y, str) for y in x) for x in n["files"].values())):
        raise NoCount("the counter gave no usable list of names")
    return d["score"], d["tokens"], d["violations"], n


def implausible(lines, tokens, here, limits):
    """Why these numbers cannot be true, or None.  here: the tokens that this process counted."""
    if lines < limits["min_lines"]:
        return "fewer than %d lines" % limits["min_lines"]
    if tokens < limits["min_tokens"]:
        return "fewer than %d tokens" % limits["min_tokens"]
    if 100 * abs(tokens - here) > limits["tokens_percent"] * here:
        return "flttokens.py counts %d tokens, which differs by more than %d%%" % (here, limits["tokens_percent"])
    if tokens > limits["tokens_per_line"] * lines:
        return "more than %d tokens for each line" % limits["tokens_per_line"]
    return None


def lean_path(cfg, packages):
    """The library directories in the sandbox, in the order of the manifest."""
    path = ["/judge/toolchain/lib/lean"]
    for p in cfg["build"]["packages"]:
        if os.path.isdir(os.path.join(packages, p["name"], ".lake", "build", "lib", "lean")):
            path.append("/judge/packages/%s/.lake/build/lib/lean" % p["name"])
    return ":".join(path)


def run_counter(spec, cfg, toolchain, packages, counter, ws, tmp, answer, log, record):
    """The counter on the workspace.  Returns (report of the sandbox, the answer in bytes or None)."""
    limit = spec["output_mb"]
    each = spec["record_file_seconds" if record else "file_seconds"]
    rep = sandbox.run_command(
        spec["command"] + ["--jobs", str(spec["jobs"]), "--file-seconds", str(each)], chdir="/work",
        seconds=spec["record_seconds" if record else "seconds"], memory_mb=spec["memory_mb"], file_mb=max(limit, MAX_FILE_MB), stack_unlimited=True, stdout=answer, stderr=log,
        binds=[("ro", toolchain, "/judge/toolchain"), ("ro", packages, "/judge/packages"), ("ro", counter, "/judge/counter"),
               ("ro", ws, "/work"), ("rw", tmp, "/tmp")],
        env=[("PATH", "/judge/toolchain/bin:/usr/bin"), ("HOME", "/tmp"), ("LANG", "C.UTF-8"),
             ("LEAN_SYSROOT", "/judge/toolchain"), ("LEAN_PATH", lean_path(cfg, packages)), ("LEAN_ABORT_ON_PANIC", "1")])
    if rep["status"] != "ok":
        return rep, None
    with open(answer, "rb") as f:
        raw = f.read((limit << 20) + 1)
    if len(raw) > limit << 20:
        raise NoCount("the output of the counter is larger than %d MB" % limit)
    return rep, raw


def last_line(path):
    try:
        with open(path, "rb") as f:
            lines = [l for l in f.read()[-20000:].decode("utf-8", "replace").splitlines() if l.strip()]
    except OSError:
        return ""
    return lines[-1][:300] if lines else ""


def measure(a, cfg, report):
    spec = cfg["boards"][a.board]["line_counter"]
    proof = os.path.abspath(a.proof)

    def refuse(violations, counts):
        report["counts"] = counts
        report["violations"] = [dict({k: v[k][:n] for k, n in TEXT.items()}, line=v["line"]) for v in violations[:MAX_VIOLATIONS]]

    # ---- 1. the rules that need no Lean
    try:
        files = ft.files_from_dir(proof)
    except ft.InputError as e:
        report["problem"] = "the files cannot be read: %s" % e
        return
    except ft.SourceError as e:
        raise Broken("%s: %s" % (proof, e))
    rules = source_rules.check(files)
    if not rules["ok"]:
        return refuse(rules["violations"], rules["counts"])
    texts, tables = [raw.decode("utf-8") for _, raw in files], ft.rules()
    report["code_lines"] = sum(count_lines(t)[2] for t in texts)
    report["tokens_here"] = sum(ft.count_text(t, tables)[0] for t in texts)

    # ---- the environment (trusted things only)
    tc, version = toolchain_dir(cfg, "build")
    if tc is None:
        raise Broken("the pinned toolchain %s was not found (got: %s)" % (cfg["build"]["toolchain"], version))
    packages = os.path.join(os.path.abspath(a.base), ".lake", "packages")
    if not os.path.isfile(os.path.join(a.base, ".flt-base-ok")) or not os.path.isdir(packages):
        raise Broken("%s is not a base directory (run judge/setup_base.sh)" % a.base)
    if not os.path.isdir(a.counter):
        raise Broken("no counter at %s (run judge/lines/setup.sh)" % a.counter)
    if sandbox.self_test("bwrap") != 0:
        raise Broken("the bubblewrap sandbox does not work on this machine")

    # ---- 2. a fresh workspace, and 3. the counter
    out = os.path.abspath(a.out)
    if a.work and os.path.exists(a.work):
        raise Broken("the work directory %s already exists" % a.work)
    work = os.path.abspath(a.work) if a.work else tempfile.mkdtemp(prefix="lines-", dir=os.path.dirname(out))
    try:
        ws, tmp = os.path.join(work, "ws"), os.path.join(work, "tmp")
        os.makedirs(ws); os.makedirs(tmp)
        try:
            staged = stage(proof, ws, cfg)
        except ValueError as e:
            report["problem"] = "the files cannot be counted: %s" % e
            return
        if staged["files"] != len(files):
            report["problem"] = "there are Lean files that a submission may not contain (RULES.md, section 3)"
            return
        rep, raw = run_counter(spec, cfg, tc, packages, os.path.abspath(a.counter), ws, tmp, out + ".count", out + ".log", a.record)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    report["counter"].update(seconds=rep["wall_seconds"], peak_memory_mb=rep["peak_memory_mb"])
    if rep["status"] in ("timeout", "memory"):
        raise NoCount("the counter reached its limit of %s" %
                      ("%d s" % rep["limits"]["seconds"] if rep["status"] == "timeout" else "%d MB of memory" % spec["memory_mb"]))
    if raw is None:
        raise NoCount("the counter failed (%s): %s" % (
            "signal %s" % rep["signal"] if rep["status"] == "signal" else "exit status %s" % rep["exit_code"], ascii(last_line(out + ".log"))))

    # ---- 4. the answer
    lines, tokens, violations, names = read_answer(raw)
    if violations:
        counts = {}
        for v in violations:
            counts[v["rule"]] = counts.get(v["rule"], 0) + 1
        return refuse(violations, counts)
    why = implausible(lines, tokens, report["tokens_here"], spec["plausible"])
    if why:
        raise NoCount("the counter gave %d lines and %d tokens, which is not plausible (%s); somebody has to look at it" % (lines, tokens, why))
    report.update(ok=True, lines=lines, tokens=tokens, names=names)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--board", "--proof", "--base", "--counter", "--out"):
        ap.add_argument(name, required=True)
    ap.add_argument("--work"); ap.add_argument("--record", action="store_true")
    ap.add_argument("--config", default=os.environ.get("FLT_JUDGE_CONFIG") or os.path.join(JUDGE, "config.json"))
    a = ap.parse_args(argv)
    with open(a.config, "rb") as f:
        raw = f.read()
    cfg = json.loads(raw.decode("utf-8"))
    if a.board not in cfg["boards"] or cfg["boards"][a.board]["ranked"] != "lines":
        ap.error("--board must be a board that is ranked by lines")
    cfg = for_board(cfg, a.board)
    for old in (a.out, a.out + ".count", a.out + ".log"):
        if os.path.exists(old):
            os.remove(old)
    report = {"board": a.board, "ok": False, "lines": None, "tokens": None, "code_lines": None, "tokens_here": None, "violations": [], "counts": {},
              "problem": None, "error": None, "names": None,
              "counter": {"name": cfg["boards"][a.board]["line_counter"]["name"], "seconds": None, "peak_memory_mb": None},
              "config_sha256": hashlib.sha256(raw).hexdigest()}
    try:
        measure(a, cfg, report)
    except NoCount as e:
        report["error"] = str(e)[:500]
    except (Broken, OSError) as e:
        print("measure: no count: %s" % e, file=sys.stderr)
        return 2
    with open(a.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=1, ensure_ascii=True); f.write("\n")
    if report["error"]:
        print("measure: %s: no count: %s" % (a.board, ascii(report["error"])))
        return 0
    print("measure: %s: %s lines, %s tokens, %s" % (a.board, report["lines"], report["tokens"], ascii(report["problem"]) if report["problem"]
          else "%d violation(s)" % sum(report["counts"].values()) if not report["ok"] else "the rules of the source are met"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
