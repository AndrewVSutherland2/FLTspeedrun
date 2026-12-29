#!/usr/bin/env python3
"""
judge.py -- the judge: from an export to a verdict.

  judge.py verify --board NAME --export FILE --base-table TABLE --current-record N --out DIR
                  [--opened TIME] [--tokens T | --token-report FILE] [--counter TOOLS] [--record]
                  [--line-report FILE] [--current-tokens T]
                  [--build-json FILE] [--keep-going] [--reuse-kernels VERDICT] [--optional-kernels IDS] [--config FILE]

  --export FILE         the export, as NDJSON or zstd-compressed (name ending in .zst)
  --base-table TABLE    the published base table (uncompressed; see fetch_base_table.sh)
  --board NAME          a board of config.json, which says what is ranked ("ranked"):
                        main ("result"): canonical bytes of the declarations that are not
                        in the frozen base; axioms ("total"): canonical bytes of every
                        declaration the theorem depends on; tokens ("tokens"): the source
                        tokens of the proof directory, given by --tokens; cost
                        ("instructions"): the instructions that Lean's kernel executes to
                        check the export, counted here; lines ("lines"): the lines of the
                        proof directory, given by --line-report.  Both numbers of canonical
                        bytes are always computed and reported, and the checks of the export
                        are the same on every board.  A board with a base of its own
                        (judge/cfg.py) is judged with the programs and tables of that base.
  --tokens T            the number of source tokens of the proof (judge/flttokens.py count),
                        computed by the caller from the source, from git objects, never by
                        the build.  Needed on a board ranked by tokens (or --token-report);
                        elsewhere it is recorded in the verdict for information.
  --token-report FILE   instead of --tokens, on a board ranked by tokens: the report of
                        .github/scripts/fltci.py source-tokens (the count and the result of
                        flttokens.py check).  If the files could not be counted or break the
                        rules of the board, the verdict is "invalid" at once.
  --counter TOOLS       the instruction counter, a directory made by cost/setup.sh.  Needed on a
                        board ranked by instructions; not used on the others.
  --line-report FILE    the report of lines/measure.py on the proof directory, made by the caller
                        from git objects, never by the build.  Needed on a board ranked by lines,
                        and not possible elsewhere.  If the files break the rules of the board,
                        the verdict is "invalid" at once; if the counter failed or reached a limit,
                        it is "error", without a score.
  --current-tokens T    the number of tokens of the current record, for a board ranked by lines whose
                        configuration has "tokens_must_not_rise": true: there a record must not have
                        more tokens than T.  Needed on such a board unless --current-record is none.
  --record              this is the record run, after the merge: the count of the instructions has
                        the longer time limit judging.record_count_seconds, and the kernels have that of
                        the board, if it has one (record_kernel_seconds).  Nothing else changes.
  --current-record N    the score to beat on that board, or "none" when there is no record yet
  --opened TIME         when the pull request was opened: created_at from the GitHub API, such as
                        2026-12-21T10:00:05Z.  From the time in config.json on
                        ("minimum_improvement", for some boards their own) a record must be
                        smaller than N by the minimum improvement (RULES.md, section 7).
                        Without this option, as for a submission that is merged already,
                        it must be strictly below N.
  --out DIR             receives verdict.json, verdict.md, score.json, kernels/
  --build-json FILE     build.json of the build that made the export (its warnings can refuse a proof on a
                        board that has "refused_warnings"; the rest is informational:
                        its timings are copied into the verdict, nothing is trusted)
  --keep-going          run every kernel even after one did not pass
  --reuse-kernels FILE  verdict.json of an earlier run of this judge (typically for the
                        other board).  If it was made with the same config.json, for an
                        export with the same SHA-256, and every required kernel reached a
                        result in it, those results are taken over and the kernels are not
                        run again.  Otherwise the option is ignored and they run.  A count
                        of instructions is never taken over.
  --optional-kernels IDS  also run the optional kernels named (config.json,
                        judging.optional_kernels: con-leche, nanoda).  Their results are
                        reported under "optional_kernels" and never affect the verdict.

Steps, cheapest first; the first that fails ends the run:
  0. On a board ranked by tokens or by lines: if the report says that the files break the
     rules of the board, the verdict is "invalid"; if the number is not strictly below N, or not by
     the minimum improvement, it is "not-a-record", and so it is if the tokens rose on a board
     where they must not.  The export is not read in either case.
  1. fltscore.py: strict parse of the export, statement, base identity, axioms,
     forbidden constants, both scores (RULES.md 4.1 to 4.3 and 5).
  1b. On a board ranked by instructions: Lean's kernel (lake comparator) once under the counter
     (run_kernels.py --counter).  It runs to its end even if it passes N, so that the number is
     always known.  If it reaches its time limit (judging.count_seconds, or with --record
     judging.record_count_seconds) or the memory limit, the verdict is "invalid".  If there is
     no number for another reason (the kernel does not accept the export, or the counter failed),
     step 2 is left out and step 3 tells the two apart: "invalid" if a kernel does not pass,
     otherwise "error", and never "record".
  2. If the board's score is not strictly below N, or not by the minimum improvement, the
     verdict is "not-a-record": no kernel runs.
  3. run_kernels.py: Lean's kernel with statement comparison and axiom walk
     (lake comparator) and con-ron (RULES.md 4.4 and 6), without the counter.

The export is data.  Nothing in it is executed, and no file produced by a build other
than the export is read (build.json only for display, and for the warnings that refuse a proof).  The scorer, the counter and the
kernels are given the same file; its SHA-256 is taken by each and must agree.

verdict.json (schema in judge/README.md) has "verdict": "record", "not-a-record",
"invalid" or "error".  Exit status: 0 record; 1 not-a-record or invalid; 2 error (the
judge could not complete: not a statement about the submission).
"""
import argparse, hashlib, json, math, os, platform, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import improvement
from cfg import for_board
from lines import names as declared
from textclean import md_safe

FIELDS = ("closure", "expressions", "levels", "declBytes", "exprBytes", "levelBytes", "score")


class JudgeError(Exception):
    pass


def unzstd(src, dst, cap):
    """Decompress with a hard cap on the output size.  zstd's default window limit
    (128 MB) bounds its memory; a frame that asks for more is refused."""
    try:
        p = subprocess.Popen(["zstd", "-d", "-c", "--", src], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    except OSError as e:
        raise JudgeError("cannot run zstd: %s" % e)
    n = 0
    with open(dst, "wb") as f:
        while True:
            chunk = p.stdout.read(1 << 20)
            if not chunk:
                break
            n += len(chunk)
            if n > cap:
                p.kill(); p.wait()
                return "the export is larger than %d bytes when decompressed" % cap
            f.write(chunk)
    if p.wait() != 0:
        return "the export is not a valid zstd file (or needs a window above 128 MB)"
    return None


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read_json(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def fmt(n):
    return "{:,}".format(n)


def fmt_change(d, base):
    """A relative change in percent, with its sign: three decimals, and two significant digits when
    it is below 0.01 percent in magnitude, so that a change of a few tokens does not read as zero
    (2 of 1,046,985 is -0.00019%, not -0.000%).  No change is +0.000%."""
    p = 100.0 * d / base
    if d == 0 or abs(p) >= 0.01:
        return "%+.3f%%" % p
    places = 1 - math.floor(math.log10(abs(p)))
    return "%+.*f%%" % (places, p)


# The rows of the table of canonical bytes: the boards ranked by a number of the scorer, and
# the key of the verdict that holds it.
MEASURED = (("result", "main"), ("total", "total"))


def gain_too_small(v):
    """Whether the score is below the record, but not by the minimum improvement."""
    return (v["verdict"] == "not-a-record" and v["score"] is not None
            and v["largest_record"] < v["score"] < v["current_record"])


def render(v, cfg):
    """verdict.md.  Every string that can come from a submission goes through md_safe."""
    title = {"record": "new record" if v["current_record"] is not None else "valid",
             "not-a-record": "not a record", "invalid": "not valid", "error": "the judge could not complete"}[v["verdict"]]
    board = cfg["boards"][v["board"]]
    out = ["## FLTspeedrun judge, board %s: %s" % (v["board"], title), ""]
    if v["score"] is not None:
        out.append("**Score on this board: %s %s (%s).**" % (fmt(v["score"]), board["unit"], board["name"]))
        if gain_too_small(v):
            gain = v["current_record"] - v["score"]
            out.append("Current record: %s. This score is %s (%s) smaller. That is not enough for a new record: the "
                       "minimum improvement is %s (RULES.md, section 7), so the largest score that would have been a "
                       "record is %s. Small gains are not lost: they can be collected and submitted together."
                       % (fmt(v["current_record"]), fmt(gain), improvement.percent(gain, v["current_record"]),
                          improvement.minimum(improvement.rule_for(cfg, v["board"])), fmt(v["largest_record"])))
        elif v["current_record"] is not None:
            d = v["score"] - v["current_record"]
            out.append("Current record: %s (%s%s, %s)." % (fmt(v["current_record"]), "+" if d >= 0 else "-",
                                                         fmt(abs(d)), fmt_change(d, v["current_record"])))
    elif v["current_record"] is not None:
        out.append("Current record on this board: %s." % fmt(v["current_record"]))
    if v.get("tokens") is not None and board.get("tokens_must_not_rise") and v.get("current_tokens") is not None:
        out.append("Source tokens of the proof: %s; the current record has %s, and a new record must not have more."
                   % (fmt(v["tokens"]), fmt(v["current_tokens"])))
    elif v.get("tokens") is not None and board["ranked"] != "tokens":
        out.append("Source tokens of the proof (for information): %s." % fmt(v["tokens"]))
    if v.get("code_lines") is not None:
        out.append("Lines of code as they were written, without blank lines and comments (for information): %s." % fmt(v["code_lines"]))
    if v["main"] or v["total"]:
        out += ["", "| Canonical bytes | Score | Declarations | Expression nodes | Universe levels | Declaration bytes | Expression bytes | Level bytes |",
                "|---|---:|---:|---:|---:|---:|---:|---:|"]
        for ranked, key in MEASURED:
            f = v[key]
            names = [b for b, c in cfg["boards"].items() if c["ranked"] == ranked]
            if f and names:
                out.append("| %s%s | %s | %s |" % (names[0], " (ranked here)" if names[0] == v["board"] else "", fmt(f["score"]),
                                                  " | ".join(fmt(f[k]) for k in FIELDS[:-1])))
        if board["ranked"] not in dict(MEASURED):
            out += ["", "Canonical bytes are shown for information: this board ranks %s." % board["unit"]]
    if v["reasons"]:
        out += ["", "**Why:**", ""]
        out += ["- `%s`" % md_safe(r, 300) for r in v["reasons"][:20]]
    out += ["", "| Check | Result | Time | Memory |", "|---|---|---:|---:|"]
    s = v["checks"]["export"]
    out.append("| Statement, base, axioms and score (fltscore) | %s | %s | %s |"
               % (s, "%.0f s" % v["seconds"]["score"] if v["seconds"].get("score") is not None else "",
                  "%s MB" % fmt(v["score_peak_memory_mb"]) if v.get("score_peak_memory_mb") else ""))
    optional = v.get("optional_kernels") or []
    for k in ([v["count"]] if v.get("count") else []) + v["kernels"] + optional:
        res = k["result"] if k["result"] in ("pass", "not-run") else "%s: `%s`" % (k["result"], md_safe(k["detail"], 200))
        name = md_safe(k["name"], 40) + (" (optional, not binding)" if any(k is o for o in optional) else "")
        out.append("| %s | %s | %s | %s |" % (name, res,
                                             "%.0f s" % k["seconds"] if k["result"] != "not-run" else "",
                                             "%s MB" % fmt(k["peak_memory_mb"]) if k["result"] != "not-run" else ""))
    if not v["kernels"]:
        out.append("| Kernels | not run | | |")
    if v.get("kernels_reused_from"):
        out += ["", "The kernel results are those of an earlier run of the judge on the same export (board %s)."
                % md_safe(v["kernels_reused_from"].get("board"), 20)]
    if "refused_warnings" in v and v["refused_warnings"] is None:
        out += ["", "The warnings of the build were not looked at, because build.json was not given."]
    n = v.get("names")
    if n:
        text = "Names (for information): %s declarations of the export were looked for in the source that was counted" % fmt(n["checked"])
        out += ["", text + ("; all were found." if not n["unexplained"] else "; %s %s not found there: %s%s."
                % (fmt(n["unexplained"]), "was" if n["unexplained"] == 1 else "were", ", ".join("`%s`" % md_safe(x, 150) for x in n["examples"]),
                   " and others" if n["unexplained"] > len(n["examples"]) else ""))]
    e = v["export"]
    out += [""]
    if e.get("sha256"):
        out.append("Export: %s bytes, SHA-256 `%s`." % (fmt(e["bytes"]), md_safe(e["sha256"], 64)))
    t = v["tools"]
    out.append("Judge: configuration `%s`, base table `%s`, kernels of %s."
               % (t["config_sha256"][:12], (v["base_table"].get("sha256") or "?")[:12], md_safe(cfg["judging"]["toolchain"], 60)))
    if v["verdict"] == "record":
        out += ["", "This is the judge's report on the export.  A record is entered when a maintainer merges the pull request."]
    return "\n".join(out) + "\n"


def run_kernels(a, export, out, *options):
    """run_kernels.py on the export.  Returns its exit status and its report, or None if it left none."""
    report = os.path.join(out, "kernels.json")
    if os.path.exists(report):
        os.remove(report)
    cmd = [sys.executable, "-I", os.path.join(HERE, "run_kernels.py"), "--config", a.config, "--board", a.board,
           "--export", export, "--out", out]
    return subprocess.run(cmd + list(options), stdin=subprocess.DEVNULL).returncode, read_json(report)


def positive(text, option):
    """The value of an option that is a positive integer, as text."""
    if not text.isascii() or not text.isdigit() or int(text) <= 0 or len(text) > 15:
        raise JudgeError("%s must be a positive integer" % option)
    return int(text)


def source_report(path, board, option, key, maker):
    """The report on the source of a board that is ranked by it: key is the name of the number."""
    report = read_json(path)
    ok_int = lambda x: isinstance(x, int) and not isinstance(x, bool) and 0 < x < 10 ** 15
    if not (isinstance(report, dict) and report.get("board") == board and isinstance(report.get("ok"), bool)
            and (report.get("problem") is None or isinstance(report["problem"], str))
            and (report.get("error") is None or (isinstance(report["error"], str) and report.get(key) is None and not report["ok"]))
            and (report.get("code_lines") is None or ok_int(report["code_lines"]))
            and (report.get(key) is None or ok_int(report[key])) and (report.get("tokens") is None or ok_int(report["tokens"]))
            and isinstance(report.get("violations"), list) and isinstance(report.get("counts"), dict)
            and (report["problem"] is not None or report.get("error") is not None or report[key] is not None or (key != "tokens" and not report["ok"]))):
        raise JudgeError("%s is not a report of %s for board %s" % (option, maker, board))
    return report


def broken_rules(report, board):
    """The reasons of the verdict on a source that breaks the rules of its board."""
    counts = report["counts"]
    total = sum(n for n in counts.values() if isinstance(n, int))
    lines = ["the source breaks the rules of board %s (%d violation%s: %s); the export was not checked"
             % (board, total, "" if total == 1 else "s", ", ".join("%s %s" % (k, counts[k]) for k in sorted(counts)))]
    for x in report["violations"][:15]:
        if isinstance(x, dict):
            lines.append("%s: %s:%s: %s: %s" % (x.get("rule"), x.get("file"), x.get("line"), x.get("word") or "-", x.get("message")))
    return lines


def verify(a):
    with open(a.config, "rb") as f:
        raw = f.read()
    cfg = json.loads(raw.decode("utf-8"))
    out = os.path.abspath(a.out); os.makedirs(out, exist_ok=True)
    current = None if a.current_record.lower() == "none" else int(a.current_record)
    if current is not None and current <= 0:
        raise JudgeError("--current-record must be a positive integer or 'none'")
    if a.board not in cfg["boards"]:
        raise JudgeError("--board must be one of: %s" % ", ".join(cfg["boards"]))
    cfg = for_board(cfg, a.board)                 # with the base of the board, if it has one of its own
    # The largest score that would be a record.  An opening time that cannot be read is an error
    # (a ValueError, see main): neither the old rule nor the new one is assumed.
    largest = None
    if current is not None:
        largest = (current - 1 if a.opened is None else
                   improvement.largest_record(improvement.rule_for(cfg, a.board), current, a.opened))
    # "result" or "total": the field of the scorer's report that is ranked; "tokens": the number given by --tokens;
    # "lines": the number in the report given by --line-report; "instructions": the number that is counted in step 1b
    ranked = cfg["boards"][a.board]["ranked"]
    tokens = positive(a.tokens, "--tokens") if a.tokens is not None else None
    t0 = time.time()
    v = {"schema": 2, "board": a.board, "verdict": "error", "valid": False, "record": False, "current_record": current,
         "largest_record": largest, "score": None, "main": None, "total": None, "instructions": None, "reasons": [],
         "checks": {"export": "not-run", "kernels": "not-run"}, "kernels": [],
         "export": {}, "base_table": {}, "build": None, "seconds": {},
         "tools": {"config_sha256": hashlib.sha256(raw).hexdigest(), "python": platform.python_version(),
                   "judging_toolchain": cfg["judging"]["toolchain"], "build_toolchain": cfg["build"]["toolchain"],
                   "lean4export": cfg["export"].get("commit")},    # None: the exporter of the build toolchain
         "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if tokens is not None:
        v["tokens"] = tokens
    report = None
    if a.token_report:
        if a.tokens is not None:
            raise JudgeError("give --tokens or --token-report, not both")
        report = source_report(a.token_report, a.board, "--token-report", "tokens", "fltci.py source-tokens")
        tokens = report.get("tokens")
        if tokens is not None:
            v["tokens"] = tokens
    tokens_must_not_rise = ranked == "lines" and cfg["boards"][a.board]["tokens_must_not_rise"]
    if ranked == "lines":
        if a.tokens is not None or a.token_report:
            raise JudgeError("board %s takes its tokens from --line-report" % a.board)
        if a.line_report:
            report = source_report(a.line_report, a.board, "--line-report", "lines", "lines/measure.py")
            if report["ok"] and (report["problem"] is not None or report.get("tokens") is None):
                raise JudgeError("--line-report contradicts itself")
            if report.get("tokens") is not None:
                v["tokens"] = report["tokens"]
            if report["ok"]:
                v["code_lines"] = report.get("code_lines")
        v["lines"] = report and report["lines"]
        if tokens_must_not_rise and current is not None:
            if a.current_tokens is None:
                raise JudgeError("on board %s the tokens must not rise: give --current-tokens" % a.board)
            v["current_tokens"] = positive(a.current_tokens, "--current-tokens")
    elif a.line_report or a.current_tokens is not None:
        raise JudgeError("--line-report and --current-tokens are for a board ranked by lines")

    def finish(verdict, reasons=()):
        v["verdict"] = verdict
        v["reasons"] = list(v["reasons"]) + list(reasons)
        v["valid"] = verdict == "record"
        v["record"] = verdict == "record"
        v["seconds"]["total"] = round(time.time() - t0, 1)
        v["finished"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        with open(os.path.join(out, "verdict.json"), "w", encoding="utf-8") as f:
            json.dump(v, f, indent=1, ensure_ascii=True); f.write("\n")
        with open(os.path.join(out, "verdict.md"), "w", encoding="utf-8") as f:
            f.write(render(v, cfg))
        print("judge: board %s: %s%s" % (v["board"], verdict, (" (score %d)" % v["score"]) if v["score"] is not None else ""))
        for r in v["reasons"][:10]:
            print("judge:   " + ascii(r)[1:-1][:300])
        return {"record": 0, "not-a-record": 1, "invalid": 1, "error": 2}[verdict]

    warned = None                                 # what build.json says about the warnings that the board refuses
    if a.build_json:                              # informational, except that these warnings can refuse a proof
        b = read_json(a.build_json)
        warned = b.get("refused_warnings") if isinstance(b, dict) else None
        if isinstance(b, dict) and isinstance(b.get("seconds"), dict):
            num = lambda x: x if isinstance(x, (int, float)) and not isinstance(x, bool) and 0 <= x < 1e7 else None
            step = lambda k: b.get(k) if isinstance(b.get(k), dict) else {}
            v["build"] = {"seconds": num(b["seconds"].get("build")), "export_seconds": num(b["seconds"].get("export")),
                          "peak_memory_mb": num(step("build").get("peak_memory_mb")),
                          "export_peak_memory_mb": num(step("export_step").get("peak_memory_mb"))}

    # ---- 0. a board ranked by the source: the number is known before the export is read
    if ranked == "tokens":
        if report is not None and report["problem"] is not None:
            return finish("invalid", ["the files of the proof directory cannot be counted: %s" % report["problem"]])
        if report is not None and not report["ok"]:
            v["score"] = tokens
            return finish("invalid", broken_rules(report, a.board))
        if tokens is None:
            return finish("error", ["board %s is ranked by source tokens: give --tokens or --token-report" % a.board])
        v["score"] = tokens
        if current is not None and tokens >= current:
            return finish("not-a-record", ["the source has %d tokens, not strictly fewer than the current record %d of "
                                           "board %s; the export was not checked" % (tokens, current, a.board)])
        if largest is not None and tokens > largest:
            return finish("not-a-record", ["the source has %d tokens, more than %d, the largest number that would be a "
                                           "record of board %s; the export was not checked" % (tokens, largest, a.board)])

    if ranked == "lines":
        if report is None:
            return finish("error", ["board %s is ranked by lines: give --line-report" % a.board])
        v["score"] = report["lines"]
        if report.get("error") is not None:
            return finish("error", ["the lines of the proof directory could not be counted: %s" % report["error"]])
        if report["problem"] is not None:
            return finish("invalid", ["the lines of the proof directory cannot be counted: %s" % report["problem"]])
        if not report["ok"]:
            return finish("invalid", broken_rules(report, a.board))
        if current is not None and v["score"] >= current:
            return finish("not-a-record", ["the source has %d lines, not strictly fewer than the current record %d of "
                                           "board %s; the export was not checked" % (v["score"], current, a.board)])
        if largest is not None and v["score"] > largest:
            return finish("not-a-record", ["the source has %d lines, more than %d, the largest number that would be a "
                                           "record of board %s; the export was not checked" % (v["score"], largest, a.board)])
        if v.get("current_tokens") is not None and v["tokens"] > v["current_tokens"]:
            return finish("not-a-record", ["the source has %d tokens, more than the %d of the current record; on "
                                           "board %s a record must have fewer lines and not more tokens; the export was not checked"
                                           % (v["tokens"], v["current_tokens"], a.board)])
        # The counter reads the source and the build reads it too.  Where they could differ the build prints a warning.
        # It can refuse a proof and never help one: without build.json there is only a remark.
        if a.build_json and not (isinstance(warned, list) and all(isinstance(w, str) for w in warned)):
            return finish("error", ["build.json does not say whether the build printed one of the warnings that board %s refuses" % a.board])
        v["refused_warnings"] = warned
        if warned:
            return finish("invalid", ["the build prints a warning that the rules of board %s refuse: %s" % (a.board, w[:250]) for w in warned[:10]])

    if ranked == "instructions":
        v["checks"]["count"] = "not-run"
        if not a.counter:
            return finish("error", ["board %s is ranked by instructions: give --counter" % a.board])

    # ---- the export file
    export = os.path.abspath(a.export)
    if not os.path.isfile(export):
        return finish("error", ["no export at %s" % export])
    if export.endswith(".zst"):
        v["export"].update(zst_bytes=os.path.getsize(export), zst_sha256=sha256_file(export))
        plain = os.path.join(out, "export.ndjson")
        problem = unzstd(export, plain, cfg["export"]["max_bytes"])
        if problem:
            if os.path.exists(plain):
                os.remove(plain)
            v["checks"]["export"] = "fail"
            return finish("invalid", [problem])
        export = plain

    # ---- 1. the scorer (an isolated interpreter with its own time and memory limits)
    score_json = os.path.join(out, "score.json")
    if os.path.exists(score_json):
        os.remove(score_json)
    cmd = [sys.executable, "-I", os.path.join(HERE, "fltscore.py"), "--config", a.config, "--board", a.board, "score", export,
           "--base-table", os.path.abspath(a.base_table), "--json", score_json, "-q"]
    if current is not None and ranked in ("result", "total"):    # far above the record: no need for the exact number
        cmd += ["--max-score" if ranked == "result" else "--max-total", str(cfg["limits"]["score_cap_factor"] * current)]
    ceiling = cfg["boards"][a.board].get("max_bytes_above_base")
    if ceiling:                                   # a limit of the board on the size of the proof, whatever it ranks
        cmd += ["--max-score", str(ceiling)]
    new_names = os.path.join(out, "new-names.json")
    if ranked == "lines":
        cmd += ["--new-names", new_names]
    if a.unpinned_table:
        cmd.append("--unpinned-table")
    t1 = time.time()
    try:
        p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=cfg["limits"]["score_seconds"] + 300)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        rc = None
    v["seconds"]["score"] = round(time.time() - t1, 1)
    r = read_json(score_json)
    if rc not in (0, 1, 2) or not isinstance(r, dict):
        v["checks"]["export"] = "error"
        return finish("error", ["fltscore did not complete (exit status %s)" % rc])
    v["base_table"] = r.get("baseTable") or {}
    v["tools"]["fltscore"] = (r.get("tool") or {}).get("version")
    v["score_peak_memory_mb"] = (r.get("cost") or {}).get("peakRssMB")
    if r.get("export"):
        v["export"].update(sha256=r["export"]["sha256"], bytes=r["export"]["bytes"], lines=r["export"]["lines"])
    for key, src in (("main", "result"), ("total", "total")):
        if r.get(src):
            v[key] = {k: r[src][k] for k in FIELDS}
    if ranked in dict(MEASURED) and r.get(ranked):
        v["score"] = r[ranked]["score"]
    if rc != 0:
        v["checks"]["export"] = "fail"
        over = [x for x in r["problems"] if x.startswith("the score exceeds") or x.startswith("the total exceeds")]
        if over and len(r["problems"]) == 1:
            if ceiling:
                return finish("invalid", ["the proof has more than %d canonical bytes above the base, the limit of board %s" % (ceiling, a.board)])
            return finish("not-a-record", over)   # valid as far as checked, but far above the record
        return finish("invalid", r["problems"])
    v["checks"]["export"] = "pass"
    if not a.unpinned_table and not v["base_table"].get("pinned"):
        return finish("error", ["the base table is not the pinned one"])
    if v["main"] is None or v["total"] is None:
        return finish("error", ["fltscore accepted the export without reporting both scores"])
    if ranked == "lines" and report.get("names"):  # did the counter and the build read the same declarations?
        v["names"] = declared.compare(read_json(new_names), report["names"], os.path.abspath(a.base_table))

    # ---- 1b. a board ranked by instructions: Lean's kernel, under the counter
    KEYS = ("id", "name", "threads", "result", "detail", "seconds", "cpu_seconds", "peak_memory_mb", "max_process_rss_mb")
    no_count = None                               # why there is no number, for the end of step 3
    if ranked == "instructions":
        rc, k = run_kernels(a, export, os.path.join(out, "count"), "--counter", os.path.abspath(a.counter),
                            *["--record"] * a.record)
        no_count = k.get("error") if isinstance(k, dict) else "exit status %s" % rc
        if not no_count and k["export"]["sha256"] != v["export"]["sha256"]:
            no_count = "the counter and the scorer did not read the same file"
        if no_count:
            v["checks"]["count"] = "error"
        else:
            c = v["count"] = {f: k["count"][f] for f in KEYS}
            v["seconds"]["count"] = c["seconds"]
            v["checks"]["count"] = c["result"] if c["result"] in ("pass", "error") else "fail"
            if c["result"] in ("timeout", "memory"):
                return finish("invalid", ["the instructions were not counted to the end: %s. A proof with a smaller cost than "
                                          "the record usually finishes well within this limit" % c["detail"]])
            if c["result"] == "pass":
                v["instructions"] = v["score"] = k["instructions"]
                v["tools"]["counter"] = cfg["judging"]["counter"]
            else:
                no_count = c["detail"]
    elif v["score"] is None:
        return finish("error", ["there is no score for board %s" % a.board])

    # ---- 2. is it a record?  (On a board ranked by the source this was decided in step 0.)
    if current is not None and v["score"] is not None:
        if v["score"] >= current:
            return finish("not-a-record", ["the score %d is not strictly below the current record %d of board %s; the "
                                           "kernels were not run" % (v["score"], current, a.board)])
        if v["score"] > largest:
            return finish("not-a-record", ["the score %d is above %d, the largest score that would be a record of board "
                                           "%s; the kernels were not run" % (v["score"], largest, a.board)])

    # ---- 3. the kernels
    required = [x["id"] for x in cfg["judging"]["kernels"]]
    prev = read_json(a.reuse_kernels) if a.reuse_kernels else None
    if (isinstance(prev, dict) and isinstance(prev.get("kernels"), list) and isinstance(prev.get("export"), dict)
            and isinstance(prev.get("tools"), dict)
            # the same judge configuration (kernels, thread counts, limits) ...
            and prev["tools"].get("config_sha256") == v["tools"]["config_sha256"]
            # ... the byte-identical export (the hash is the one the scorer took just now) ...
            and prev["export"].get("sha256") == v["export"]["sha256"]
            # ... and a result for every required kernel: all passed, or the run stopped at one that did not
            and all(isinstance(e, dict) for e in prev["kernels"])
            and [e.get("id") for e in prev["kernels"]] == required
            and all(e.get("result") in ("pass", "fail", "timeout", "error", "not-run") for e in prev["kernels"])
            and (all(e["result"] == "pass" for e in prev["kernels"])
                 or any(e["result"] in ("fail", "timeout", "error") for e in prev["kernels"]))):
        v["kernels"] = [{f: e.get(f) for f in KEYS} for e in prev["kernels"]]
        v["kernels_reused_from"] = {"board": prev.get("board"), "started": prev.get("started")}
        for key in ("lean", "nanoda"):
            if key in prev["tools"]:
                v["tools"][key] = prev["tools"][key]
        v["seconds"]["kernels"] = 0
        all_pass = all(e["result"] == "pass" for e in v["kernels"])
    else:
        t2 = time.time()
        rc, k = run_kernels(a, export, os.path.join(out, "kernels"), *["--keep-going"] * a.keep_going, *["--record"] * a.record,
                            *["--also", a.optional_kernels] * bool(a.optional_kernels))
        v["seconds"]["kernels"] = round(time.time() - t2, 1)
        if rc not in (0, 1) or not isinstance(k, dict) or k.get("error"):
            v["checks"]["kernels"] = "error"
            return finish("error", ["the kernels could not be run: %s" % ((k or {}).get("error") or "exit status %s" % rc)])
        v["kernels"] = [{f: e[f] for f in KEYS} for e in k["kernels"]]
        if k.get("optional"):
            v["optional_kernels"] = [{f: e[f] for f in KEYS} for e in k["optional"]]
        v["tools"]["lean"] = k["toolchain"]["lean"]; v["tools"]["nanoda"] = k["toolchain"]["nanoda"]
        if k["export"]["sha256"] != v["export"]["sha256"]:
            v["checks"]["kernels"] = "error"
            return finish("error", ["the kernels and the scorer did not read the same file"])
        all_pass = rc == 0 and k["all_pass"]
    if all_pass and [e["id"] for e in v["kernels"]] == required:
        v["checks"]["kernels"] = "pass"
        if v["score"] is None:                    # a board ranked by instructions: never a record without a count
            return finish("error", ["every kernel accepts the export, but its instructions could not be counted: %s" % no_count])
        return finish("record")
    v["checks"]["kernels"] = "fail"
    return finish("invalid", ["%s: %s (%s)" % (e["name"], e["result"], e["detail"]) for e in v["kernels"]
                              if e["result"] not in ("pass", "not-run")])


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("verify")
    s.add_argument("--export", required=True); s.add_argument("--base-table", required=True)
    s.add_argument("--current-record", required=True); s.add_argument("--out", required=True)
    s.add_argument("--board", required=True)
    s.add_argument("--opened", metavar="TIME")
    s.add_argument("--tokens", metavar="T")
    s.add_argument("--token-report", metavar="FILE")
    s.add_argument("--line-report", metavar="FILE"); s.add_argument("--current-tokens", metavar="T")
    s.add_argument("--counter", metavar="TOOLS"); s.add_argument("--record", action="store_true")
    s.add_argument("--build-json"); s.add_argument("--keep-going", action="store_true")
    s.add_argument("--reuse-kernels", metavar="VERDICT"); s.add_argument("--optional-kernels", metavar="IDS")
    s.add_argument("--unpinned-table", action="store_true", help="TESTING: accept another base table")
    s.add_argument("--config", default=os.environ.get("FLT_JUDGE_CONFIG") or os.path.join(HERE, "config.json"))
    a = ap.parse_args(argv)
    try:
        return verify(a)
    except (JudgeError, ValueError, OSError) as e:
        print("judge: error: %s" % e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
