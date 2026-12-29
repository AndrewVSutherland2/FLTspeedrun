#!/usr/bin/env python3
"""Tests for judge.py and make_record.py that need no Lean: the paths of judge.py that end
before the kernels, the Markdown report with hostile strings, and the record writer
(checked against the site generator's own validation when site/ is present).

  python3 -I judge/tests/test_judge.py
"""
import contextlib, datetime, importlib.util, io, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE); sys.path.insert(0, HERE)
import improvement, judge, textclean
import fltscore as fs
from test_fltscore import Builder, base, CFG, THM, STMT

TMP = tempfile.mkdtemp(prefix="judge-test-")
FAILED = []; COUNT = [0]


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:600] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


def put(name, text):
    p = os.path.join(TMP, name)
    with open(p, "wb") as f:
        f.write(text if isinstance(text, bytes) else text.encode("utf-8"))
    return p


def verify(export, table, current, *opts):
    out = tempfile.mkdtemp(dir=TMP)
    if "--board" not in opts:
        opts = ("--board", "main") + tuple(opts)
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--export", export, "--base-table", table,
                        "--current-record", str(current), "--out", out, "--unpinned-table"] + list(opts), capture_output=True)
    v = json.load(open(os.path.join(out, "verdict.json"))) if os.path.exists(os.path.join(out, "verdict.json")) else None
    md = open(os.path.join(out, "verdict.md")).read() if v else ""
    return p.returncode, v, md


def cost_verify(export, table, current, *opts, count=None, kernels="pass", counter=True):
    """judge.py verify --board cost in this process, with canned results instead of run_kernels.py.
    count: (result, detail, number) of the counter, or a whole report.  Returns the exit status,
    the verdict, the report, and what was run."""
    sha = fs.sha256(open(export, "rb").read()).hexdigest()
    calls = []

    def entry(id, name, result, detail):
        return {"id": id, "name": name, "threads": 1, "result": result, "detail": detail, "seconds": 2.0, "cpu_seconds": 2.0,
                "peak_memory_mb": 3, "max_process_rss_mb": 3}

    def canned(a, export, out, *options):
        calls.append("count" + " --record" * ("--record" in options) if "--counter" in options else "kernels")
        if "--counter" in options:
            if not isinstance(count, tuple):
                return 2, count
            result, detail, n = count
            return 0 if result == "pass" else 1, {
                "export": {"sha256": sha}, "count": entry("count", "Count of the instructions", result, detail), "instructions": n}
        names = [(k["id"], k["name"]) for k in CFG["judging"]["kernels"]]
        ks = [entry(i, n, kernels if j == 0 else "not-run" if kernels != "pass" else "pass", "accepted" if kernels == "pass" else "rejected")
              for j, (i, n) in enumerate(names)]
        return 0 if kernels == "pass" else 1, {"export": {"sha256": sha}, "toolchain": {"lean": "x", "nanoda": "y"}, "kernels": ks,
                                               "all_pass": kernels == "pass"}

    out = tempfile.mkdtemp(dir=TMP)
    argv = ["verify", "--board", "cost", "--export", export, "--base-table", table, "--current-record", str(current),
            "--out", out, "--unpinned-table"] + (["--counter", "/tools"] if counter else []) + list(opts)
    real, judge.run_kernels = judge.run_kernels, canned
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            rc = judge.main(argv)
    finally:
        judge.run_kernels = real
    v = json.load(open(os.path.join(out, "verdict.json"))) if os.path.exists(os.path.join(out, "verdict.json")) else None
    return rc, v, open(os.path.join(out, "verdict.md")).read() if v else "", calls


def test_cost_board(good, table, prev):
    """The board that is ranked by the instructions of Lean's kernel: 995 * 1,602,451,006,588 / 1000 is
    1,594,438,751,555.06, so 1,594,438,751,555 is the largest score that is a record of the first one."""
    old, limit, late = 1602451006588, 1594438751555, "2026-12-26T00:00:00Z"

    def made(n):
        return ("pass", "accepted, %d instructions" % n, n)

    rc, v, md, calls = cost_verify(good, table, old, "--opened", late, count=made(limit))
    check("board cost: a count that is small enough, and kernels that accept: a record",
          rc == 0 and v["verdict"] == "record" and v["score"] == v["instructions"] == limit and v["largest_record"] == limit
          and v["checks"] == {"export": "pass", "kernels": "pass", "count": "pass"} and v["count"]["result"] == "pass"
          and v["seconds"]["count"] == 2.0 and v["tools"]["counter"] == CFG["judging"]["counter"] and v["main"]["score"] == 62
          and calls == ["count", "kernels"], (rc, v, calls))
    check("board cost: the report shows the count, and the canonical bytes for information",
          "Current record: 1,602,451,006,588" in md and "| Count of the instructions | pass | 2 s |" in md
          and "| main | 62 |" in md and "ranks instructions" in md, md)
    rc, v, md, calls = cost_verify(good, table, old, "--opened", late, count=made(limit + 1))
    check("board cost: one instruction more is not a record, and no kernel runs", rc == 1 and v["verdict"] == "not-a-record"
          and v["score"] == limit + 1 and calls == ["count"] and "above 1594438751555, the largest score" in v["reasons"][0], (rc, v))
    rc, v, md, calls = cost_verify(good, table, old, count=made(old - 1))
    check("board cost: without --opened (a merged submission) one instruction less is a record",
          rc == 0 and v["verdict"] == "record" and v["largest_record"] == old - 1, (rc, v))
    rc, v, md, calls = cost_verify(good, table, old, count=made(old))
    check("board cost: a tie is not a record", rc == 1 and v["verdict"] == "not-a-record" and calls == ["count"], (rc, v))
    rc, v, md, calls = cost_verify(good, table, "none", "--opened", late, count=made(5))
    check("board cost: the first record of the board", rc == 0 and v["verdict"] == "record" and v["largest_record"] is None, (rc, v))
    # A count is never taken over; the kernels of an earlier run on the same export are.
    rc, v, md, calls = cost_verify(good, table, old, "--reuse-kernels", put("prev-cost.json", json.dumps(dict(prev, instructions=1, score=1))),
                                   count=made(limit))
    check("board cost: --reuse-kernels does not reuse a count", rc == 0 and v["score"] == limit and calls == ["count"]
          and v["kernels_reused_from"]["board"] == "main", (rc, v, calls))
    for result in ("timeout", "memory"):
        words = "no number within the %s limit of 5 units" % result     # run_kernels.py says which limit it was
        rc, v, md, calls = cost_verify(good, table, old, "--opened", late, count=(result, words, None))
        check("board cost: the count reached the %s limit: invalid, never a record, and no kernel runs" % result,
              rc == 1 and v["verdict"] == "invalid" and v["score"] is None and v["instructions"] is None and v["checks"]["count"] == "fail"
              and words in v["reasons"][0] and calls == ["count"], (rc, v))
    rc, v, md, calls = cost_verify(good, table, old, "--record", count=made(old - 1))
    check("board cost: only the record run asks for the longer time limit of the count, and it is longer",
          rc == 0 and v["verdict"] == "record" and calls == ["count --record", "kernels"]
          and CFG["judging"]["record_count_seconds"] > CFG["judging"]["count_seconds"], (rc, v, calls))
    failed = ("error", "count.py: no count: not accepted (exit status 1)", None)
    for current in (old, "none"):
        rc, v, md, calls = cost_verify(good, table, current, "--opened", late, count=failed, kernels="fail")
        check("board cost (record %s): no count because the kernel rejects: invalid, with the reason of the kernel" % current,
              rc == 1 and v["verdict"] == "invalid" and "Lean kernel: fail" in v["reasons"][0] and calls == ["count", "kernels"], (rc, v))
        rc, v, md, calls = cost_verify(good, table, current, "--opened", late, count=failed)
        check("board cost (record %s): no count although every kernel accepts: an error of the judge, never a record" % current,
              rc == 2 and v["verdict"] == "error" and v["score"] is None and not v["record"]
              and "could not be counted: count.py: no count: not accepted" in v["reasons"][0], (rc, v))
    for what, kw in (("run_kernels.py left no report", {"count": None}),
                     ("run_kernels.py reports an error", {"count": {"error": "no toolchain"}}),
                     ("the counter read another file", {"count": {"export": {"sha256": "0" * 64}, "instructions": 5, "count": dict(
                         prev["kernels"][0], id="count", name="Count of the instructions")}})):
        rc, v, md, calls = cost_verify(good, table, old, "--opened", late, **kw)
        check("board cost: %s: an error, never a record" % what, rc == 2 and v["verdict"] == "error" and v["score"] is None
              and v["checks"] == {"export": "pass", "kernels": "pass", "count": "error"}, (rc, v))
    rc, v, md, calls = cost_verify(good, table, old, count=made(5), counter=False)
    check("board cost: without --counter the judge cannot judge, and says so before it reads the export",
          rc == 2 and v["verdict"] == "error" and "give --counter" in v["reasons"][0] and calls == [] and v["checks"]["export"] == "not-run", (rc, v))
    rc, v, md = verify(good, table, 62, "--counter", "/tools")
    check("board main: a counter is not used", v["verdict"] == "not-a-record" and v["instructions"] is None and "count" not in v["checks"], v)
    # The minimum improvement of this board applies to every pull request, on the others from its start on.
    early = "2026-12-01T00:00:01Z"
    check("rule_for: the board's own rule over the general one", improvement.rule_for(CFG, "cost")
          == dict(CFG["minimum_improvement"], **CFG["boards"]["cost"]["minimum_improvement"])
          and improvement.rule_for(CFG, "main") == CFG["minimum_improvement"], improvement.rule_for(CFG, "cost"))
    rc, v, md, calls = cost_verify(good, table, old, "--opened", early, count=made(old - 1))
    rc2, v2, md2 = verify(good, table, 63, "--opened", early, "--reuse-kernels", put("prev.json", json.dumps(prev)))
    check("a pull request of 2026-12-01: 0.5% on board cost, not yet on board main", rc == 1 and v["verdict"] == "not-a-record"
          and rc2 == 0 and v2["verdict"] == "record", (rc, v, rc2, v2))


HOSTILE = "@everyone <script>alert(1)</script> [x](javascript:alert(1)) `code` #1 **bold** | cell |\n# heading " + chr(0x202e)


def main():
    b = Builder(); base(b)
    table = os.path.join(TMP, "base.table")
    subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "table", put("base.ndjson", b.text()), "-o", table, "-q"],
                   check=True, capture_output=True)

    def proof(extra=None):
        b = Builder(); k = base(b)
        b.thm("helper", k["True"], k["intro"])
        if extra:
            extra(b, k)
        b.thm(THM, b.const(STMT), b.const("helper"))
        return b.text()

    # ---- judge.py: the paths that end before the kernels
    good = put("good.ndjson", proof())
    rc, v, md = verify(good, table, 62)
    check("score equal to the record: not-a-record, kernels not run",
          rc == 1 and v["verdict"] == "not-a-record" and v["score"] == 62 and v["kernels"] == [] and not v["valid"]
          and v["checks"] == {"export": "pass", "kernels": "not-run"} and "not strictly below" in v["reasons"][0], v)
    check("verdict states the board and carries both numbers",
          v["board"] == "main" and v["main"]["score"] == 62 and v["total"]["score"] == 111 and v["total"]["closure"] == 5, v)
    check("report names the score and the record, and shows both boards",
          "62 canonical bytes" in md and "Current record: 62" in md and "| main (ranked here) | 62 |" in md and "| axioms | 111 |" in md, md)
    rc, v, md = verify(good, table, 111, "--board", "axioms")
    check("board axioms: the total is what is compared with the record",
          rc == 1 and v["verdict"] == "not-a-record" and v["board"] == "axioms" and v["score"] == 111 and v["main"]["score"] == 62
          and "current record 111 of board axioms" in v["reasons"][0] and "| axioms (ranked here) | 111 |" in md, (v, md))
    rc, v, md = verify(good, table, 50, "--board", "axioms")
    check("board axioms: a total above twice the record is not computed further",
          rc == 1 and v["verdict"] == "not-a-record" and v["score"] is None and "total exceeds 100" in v["reasons"][0]
          and v["main"]["score"] == 62, v)
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--export", good, "--base-table", table,
                        "--current-record", "none", "--out", tempfile.mkdtemp(dir=TMP), "--board", "other"], capture_output=True)
    check("an unknown board is refused", p.returncode == 2 and b"--board must be one of" in p.stderr, p.stderr)
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--export", good, "--base-table", table,
                        "--current-record", "none", "--out", tempfile.mkdtemp(dir=TMP)], capture_output=True)
    check("the board must be named: none is the default", p.returncode == 2 and b"--board" in p.stderr, p.stderr)
    # ---- board tokens: the score is the number of source tokens given by the caller
    rc, v, md = verify(good, table, 40, "--board", "tokens")
    check("board tokens: without --tokens the judge cannot judge", rc == 2 and v["verdict"] == "error"
          and "give --tokens" in v["reasons"][0], v)
    rc, v, md = verify(good, table, 40, "--board", "tokens", "--tokens", "40")
    check("board tokens: as many tokens as the record: not-a-record at once, the export is not even read",
          rc == 1 and v["verdict"] == "not-a-record" and v["score"] == 40 and v["main"] is None and v["checks"]["export"] == "not-run"
          and "not strictly fewer than the current record 40" in v["reasons"][0] and "40 tokens (Source tokens)" in md, (v, md))
    rc, v, md = verify(put("ax2.ndjson", proof(lambda b, k: b.axiom("cheat", k["True"]))), table, 40, "--board", "tokens",
                       "--tokens", "39")
    check("board tokens: fewer tokens, but the export breaks the rules of every board: invalid",
          rc == 1 and v["verdict"] == "invalid" and any("new axiom cheat" in r for r in v["reasons"]), v)
    for bad in ("0", "-3", "1e3", "x", "1" * 16):
        rc, v, md = verify(good, table, 40, "--board", "tokens", "--tokens", bad)
        check("board tokens: --tokens %s is refused" % bad, rc == 2 and v is None, (rc, v))
    rc, v, md = verify(good, table, 30)
    check("score above twice the record: not-a-record without an exact score",
          rc == 1 and v["verdict"] == "not-a-record" and v["score"] is None and "exceeds 60" in v["reasons"][0], v)
    rc, v, md = verify(put("ax.ndjson", proof(lambda b, k: b.axiom("cheat", k["True"]))), table, "none")
    check("rule violation: invalid", rc == 1 and v["verdict"] == "invalid" and v["checks"]["export"] == "fail"
          and any("new axiom cheat" in r for r in v["reasons"]), v)
    rc, v, md = verify(put("bad.ndjson", proof().replace('"levelParams"', '"levelparams"', 1)), table, "none")
    check("malformed export: invalid", rc == 1 and v["verdict"] == "invalid" and "malformed" in v["reasons"][0], v)
    rc, v, md = verify(os.path.join(TMP, "missing.ndjson"), table, "none")
    check("missing export: error", rc == 2 and v["verdict"] == "error", v)
    # ---- kernel results taken over from an earlier verdict for the byte-identical export
    kernels = [{"id": k["id"], "name": k["name"], "threads": k["threads"], "result": "pass", "detail": "accepted", "seconds": 1.0,
                "cpu_seconds": 1.0, "peak_memory_mb": 1, "max_process_rss_mb": 1} for k in CFG["judging"]["kernels"]]
    prev = {"board": "main", "started": "2026-12-20T00:00:00Z", "tools": {"config_sha256": CFG["_sha256"]},
            "export": {"sha256": fs.sha256(open(good, "rb").read()).hexdigest()}, "kernels": kernels}
    rc, v, md = verify(good, table, "none", "--board", "axioms", "--reuse-kernels", put("prev.json", json.dumps(prev)))
    check("reuse: same configuration and same export: the kernels are not run again",
          rc == 0 and v["verdict"] == "record" and v["board"] == "axioms" and v["score"] == 111 and v["kernels"] == kernels
          and v["kernels_reused_from"]["board"] == "main" and "earlier run" in md, (rc, v))
    rc, v, md = verify(good, table, 40, "--board", "tokens", "--tokens", "39", "--reuse-kernels", put("prev.json", json.dumps(prev)))
    check("board tokens: fewer tokens and a valid export: a record; canonical bytes are reported for information",
          rc == 0 and v["verdict"] == "record" and v["board"] == "tokens" and v["score"] == 39 and v["tokens"] == 39
          and v["main"]["score"] == 62 and v["total"]["score"] == 111 and v["current_record"] == 40
          and "39 tokens (Source tokens)" in md and "| main | 62 |" in md and "| axioms | 111 |" in md
          and "ranked here" not in md and "for information" in md, (rc, v, md))
    rc, v, md = verify(good, table, "none", "--board", "main", "--tokens", "39", "--reuse-kernels", put("prev.json", json.dumps(prev)))
    check("board main: a token count given anyway is only recorded", rc == 0 and v["score"] == 62 and v["tokens"] == 39
          and "Source tokens of the proof (for information): 39" in md, (rc, v))
    bad = json.loads(json.dumps(prev)); bad["kernels"][0].update(result="fail", detail="rejected")
    for k in bad["kernels"][1:]:
        k.update(result="not-run")
    rc, v, md = verify(good, table, "none", "--reuse-kernels", put("prev.json", json.dumps(bad)))
    check("reuse: an earlier rejection is taken over too", rc == 1 and v["verdict"] == "invalid" and "kernels_reused_from" in v
          and "rejected" in v["reasons"][0], (rc, v))
    for what, change in [("another export", {"export": {"sha256": "0" * 64}}),
                         ("another configuration", {"tools": {"config_sha256": "0" * 64}}),
                         ("a verdict without kernel results", {"kernels": []}),
                         ("a verdict with other kernels", {"kernels": kernels[:1]}),
                         ("a verdict with one kernel more", {"kernels": kernels + [dict(kernels[0], id="nanoda")]}),
                         ("kernels that were all skipped", {"kernels": [dict(k, result="not-run") for k in kernels]})]:
        other = dict(prev); other.update(change)
        rc, v, md = verify(good, table, "none", "--reuse-kernels", put("prev.json", json.dumps(other)))
        # the option is ignored: the kernels run (and refuse this toy export) or, without Lean, cannot run
        check("reuse is refused for " + what, v["verdict"] in ("invalid", "error") and "kernels_reused_from" not in v, (rc, v))
    rc, v, md = verify(good, table, "none", "--reuse-kernels", put("prev.json", "not json"))
    check("reuse is refused for an unreadable file", v["verdict"] in ("invalid", "error") and "kernels_reused_from" not in v, (rc, v))

    test_cost_board(good, table, prev)

    # ---- the minimum improvement of a record (RULES.md, section 7)
    rule = CFG["minimum_improvement"]
    start = rule["from"]
    before, after = [(improvement.read_time(start) + datetime.timedelta(seconds=s)).strftime("%Y-%m-%dT%H:%M:%SZ")
                     for s in (-1, 10**6)]
    check("the largest score that is a record is the largest whole number with 1000 * new <= 995 * old",
          all(1000 * n <= 995 * old < 1000 * (n + 1) for old in list(range(1, 3000)) + [590266, 13810345, 35111861, 10**15 + 1]
              for n in [improvement.largest_record(rule, old, start)]))
    check("the largest score for the records of December 2026, by the new rule and by the old one",
          [(improvement.largest_record(rule, old, after), improvement.largest_record(rule, old, before))
           for old in (13810345, 13790961, 35111861, 590266, 200, 201, 1)]
          == [(13741293, 13810344), (13722006, 13790960), (34936301, 35111860), (587314, 590265), (199, 199), (199, 200), (0, 0)])

    def tokens(score, record, *opts):
        return verify(good, table, record, "--board", "tokens", "--tokens", str(score), "--reuse-kernels",
                      put("prev.json", json.dumps(prev)), *opts)

    # 995 * 590,267 = 587,315,665 and 995 * 590,200 = 587,249,000: with rounding and without
    for record, limit in ((590267, 587315), (590200, 587249)):
        for opened in (start, after):
            rc, v, md = tokens(limit, record, "--opened", opened)
            check("opened %s, record %d: %d is a record" % (opened, record, limit),
                  rc == 0 and v["verdict"] == "record" and v["record"] and v["largest_record"] == limit
                  and "minimum improvement" not in md, (rc, v))
            rc, v, md = tokens(limit + 1, record, "--opened", opened)
            check("opened %s, record %d: %d is not a record, and the export is not read" % (opened, record, limit + 1),
                  rc == 1 and v["verdict"] == "not-a-record" and not v["record"] and v["largest_record"] == limit
                  and v["checks"]["export"] == "not-run" and "more than %d, the largest number" % limit in v["reasons"][0], (rc, v))
    for what, opts in (("opened one second before the start", ("--opened", before)), ("no opening time (a record run)", ())):
        rc, v, md = tokens(590266, 590267, *opts)
        check(what + ": one token less is a record", rc == 0 and v["verdict"] == "record" and v["largest_record"] == 590266, (rc, v))
        rc, v, md = tokens(590267, 590267, *opts)
        check(what + ": a tie is not a record", rc == 1 and v["verdict"] == "not-a-record", (rc, v))
    for opened in ("", "none", "yesterday", "2026-12-28", "2026-12-28T00:00:00", "2026-12-28T00:00:00+01:00", "2026-13-28T00:00:00Z"):
        rc, v, md = tokens(500000, 590267, "--opened", opened)
        check("opening time %r: an error, and no verdict by either rule" % opened, rc == 2 and v is None, (rc, v))
    tenth = dict(CFG, minimum_improvement={"thousandths": 100, "from": start}); tenth.pop("_sha256")
    for board, score, record, limit in (("main", 62, 68, 61), ("axioms", 111, 123, 110)):
        rc, v, md = verify(good, table, record, "--board", board, "--opened", start, "--config", put("tenth.json", json.dumps(tenth)))
        check("board %s: the numbers come from the configuration, and no kernel runs for too small a gain" % board,
              rc == 1 and v["verdict"] == "not-a-record" and v["score"] == score and v["largest_record"] == limit
              and v["kernels"] == [] and "above %d, the largest score" % limit in v["reasons"][0]
              and "the minimum improvement is 10.0% (RULES.md, section 7)" in md, (rc, v, md))
    rc, v, md = tokens(589440, 590267, "--opened", start)
    check("the report on too small a gain: how much it is, what would have been enough, and what to do",
          "Current record: 590,267. This score is 827 (0.140%) smaller. That is not enough for a new record: the minimum "
          "improvement is 0.5% (RULES.md, section 7), so the largest score that would have been a record is 587,315. Small "
          "gains are not lost: they can be collected and submitted together." in md, md)
    check("the percentage of too small a gain is rounded down, so that it never reads as the minimum",
          [improvement.percent(*x) for x in ((69051, 13810345), (19384, 13810345), (1, 13810345), (2, 1046985), (1, 3))]
          == ["0.499%", "0.140%", "0.0000072%", "0.00019%", "33.333%"],
          [improvement.percent(*x) for x in ((69051, 13810345), (19384, 13810345), (1, 13810345), (2, 1046985), (1, 3))])
    with open(os.path.join(os.path.dirname(JUDGE), "RULES.md"), encoding="utf-8") as f:
        rules = " ".join(f.read().split())
    for text in (improvement.read_time(rule["from"]).strftime("%Y-%m-%d %H:%M UTC"),
                 "at least %s smaller" % improvement.minimum(rule), "1000 * new <= %d * old" % (1000 - rule["thousandths"])):
        check("RULES.md states the numbers of config.json: " + text, text in rules)

    if shutil.which("zstd"):
        subprocess.run(["zstd", "-q", "-f", good, "-o", good + ".zst"], check=True)
        rc, v, md = verify(good + ".zst", table, 62)
        check("compressed export is decompressed and scored", v["verdict"] == "not-a-record" and v["score"] == 62
              and v["export"]["zst_bytes"] == os.path.getsize(good + ".zst")
              and v["export"]["sha256"] == fs.sha256(open(good, "rb").read()).hexdigest(), v)
        small = dict(CFG); small.pop("_sha256"); small["export"] = dict(CFG["export"]); small["export"]["max_bytes"] = 1000
        rc, v, md = verify(good + ".zst", table, 62, "--config", put("small.json", json.dumps(small)))
        check("decompression stops at the size limit", rc == 1 and v["verdict"] == "invalid" and "larger than 1000 bytes" in v["reasons"][0], v)
        rc, v, md = verify(put("junk.ndjson.zst", b"not zstd at all"), table, 62)
        check("a file that is not zstd", rc == 1 and v["verdict"] == "invalid" and "not a valid zstd file" in v["reasons"][0], v)
    # a hostile name reaches the report only in a neutral form
    def evil(b, k):
        n = b.nn; b.raw(fs.lean_compress({"in": n, "str": {"pre": 0, "str": HOSTILE}})); b.nn += 1
        b.raw(fs.lean_compress({"axiom": {"isUnsafe": False, "levelParams": [], "name": n, "type": k["True"]}}))
    rc, v, md = verify(put("evil.ndjson", proof(evil)), table, "none")
    body = md.replace("FLTspeedrun judge", "")
    check("hostile declaration name: reported, and neutral in the Markdown",
          v["verdict"] == "invalid" and "new axiom" in v["reasons"][0]
          and not any(c in body.split("**Why:**")[1].split("| Check |")[0].replace("- `", "").replace("`\n", "\n") for c in "@<>[]#*|`" + chr(0x202e)),
          md)
    check("md_safe", textclean.md_safe(HOSTILE) == "?everyone ?script?alert(1)?/script? ?x?(javascript:alert(1)) ?code? ?1 ??bold?? ? cell ??? heading ?"
          and textclean.md_safe("x" * 500, 10) == "x" * 10 + "...", textclean.md_safe(HOSTILE))

    # ---- the report for a record (synthetic verdict: no kernels are run here)
    record = {"schema": 2, "board": "main", "verdict": "record", "valid": True, "record": True, "current_record": 34000000,
              "score": 33920067,
              "main": {"closure": 8933, "expressions": 3741541, "levels": 57, "declBytes": 133273, "exprBytes": 33786381,
                       "levelBytes": 413, "score": 33920067},
              "total": {"closure": 103656, "expressions": 17278683, "levels": 2564, "declBytes": 1438949, "exprBytes": 157267277,
                        "levelBytes": 21488, "score": 158727714},
              "reasons": [], "checks": {"export": "pass", "kernels": "pass"},
              "kernels": [{"id": "lean", "name": "Lean kernel", "threads": 1, "result": "pass", "detail": "accepted", "seconds": 700.2,
                           "cpu_seconds": 699.0, "peak_memory_mb": 3000, "max_process_rss_mb": 3100},
                          {"id": "con-ron", "name": "con-ron", "threads": 4, "result": "pass", "detail": "accepted", "seconds": 900.0,
                           "cpu_seconds": 3000.0, "peak_memory_mb": 6000, "max_process_rss_mb": 6100}],
              "export": {"sha256": "ab" * 32, "bytes": 1029558224, "lines": 18919405, "zst_bytes": 110000000},
              "base_table": {"sha256": CFG["base_table"]["sha256"], "entries": 812876, "pinned": True},
              "build": {"seconds": 484.6, "export_seconds": 53.0, "peak_memory_mb": 2138, "export_peak_memory_mb": 1171},
              "seconds": {"score": 37.8, "kernels": 1800.0, "total": 1840.0}, "score_peak_memory_mb": 1414,
              "tools": {"config_sha256": CFG["_sha256"], "python": "3.12.3", "judging_toolchain": "leanprover/lean4:v4.36.0"}}
    md = judge.render(record, CFG)
    check("report for a record", "new record" in md and "33,920,067" in md and "-79,933" in md and "| con-ron | pass | 900 s | 6,000 MB |" in md
          and "| axioms | 158,727,714 | 103,656 |" in md, md)
    check("the change from the record, absolute and relative", "Current record: 34,000,000 (-79,933, -0.235%)." in md, md)
    small = json.loads(json.dumps(record)); small.update(board="tokens", score=1046983, current_record=1046985, tokens=1046983)
    md = judge.render(small, CFG)
    check("a change of 2 tokens is not shown as zero", "Current record: 1,046,985 (-2, -0.00019%)." in md and "0.000%" not in md, md)
    check("relative changes: three decimals, two significant digits below 0.01 percent, never a zero for a change",
          [judge.fmt_change(d, b) for d, b in ((-2, 1046985), (3, 1046985), (-1, 33920067), (-104, 1046985), (-105, 1046985),
                                                (-79933, 34000000), (0, 1046985), (1, 3))]
          == ["-0.00019%", "+0.00029%", "-0.0000029%", "-0.0099%", "-0.010%", "-0.235%", "+0.000%", "+33.333%"]
          and all(judge.fmt_change(d, 33920067).strip("+-%.0") for d in range(-50, 50) if d),
          [judge.fmt_change(d, b) for d, b in ((-2, 1046985), (3, 1046985), (-1, 33920067))])
    bad = json.loads(json.dumps(record)); bad["verdict"] = "invalid"; bad["kernels"][1].update(result="fail", detail=HOSTILE)
    bad["reasons"] = ["con-ron: fail (" + HOSTILE + ")"]
    bad["optional_kernels"] = [dict(record["kernels"][1], id="nanoda", name="nanoda", result="error", detail=HOSTILE)]
    md = judge.render(bad, CFG)
    check("report with a hostile kernel message", "@" not in md and "<" not in md and "](" not in md and chr(0x202e) not in md
          and "| nanoda (optional, not binding) | error:" in md, md)

    # ---- make_record.py
    stats = {"ok": True, "mode": "tree", "board": "main", "proof_dir": "proof", "errors": [],
             "stats": {"modules": 401, "lines": 102130, "nonblank_lines": 84545, "code_lines": 78480, "bytes": 4456111, "max_line_chars": 100}}
    sub = {"submitter": "Andrew Sutherland", "models": ["GPT 6.3 Astra"], "summary": "Compacted proof terms."}

    def make(verdict=record, stats=stats, sub=sub, n=17, extra=()):
        out = os.path.join(TMP, "%04d.json" % n)
        if os.path.exists(out):
            os.remove(out)
        if "--board" not in extra:
            extra = ["--board", "main"] + list(extra)
        if "--entry" not in extra:
            extra = ["--entry", str(n + 3)] + list(extra)
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "make_record.py"), "--verdict", put("v.json", json.dumps(verdict)),
                            "--source-stats", put("s.json", json.dumps(stats)), "--submission", put("sub.json", json.dumps(sub)),
                            "--record", str(n), "--date", "2026-12-20", "--commit", "0123456789abcdef0123456789abcdef01234567",
                            "--out", out] + list(extra), capture_output=True)
        return p.returncode, (json.load(open(out)) if os.path.exists(out) else None), p.stderr.decode()

    rc, r, err = make(extra=["--label", "v17 compact", "--pr", "12", "--export-url",
                             "https://github.com/AndrewVSutherland2/FLTspeedrun/releases/download/record-0017/export.ndjson.zst"])
    want = {"board": "main", "record": 17, "entry": 20, "label": "v17 compact", "date": "2026-12-20", "submitter": "Andrew Sutherland", "models": ["GPT 6.3 Astra"],
            "summary": "Compacted proof terms.", "score": 33920067,
            "fields": {k: record["main"][k] for k in ("closure", "expressions", "levels", "declBytes", "exprBytes", "levelBytes")},
            "total": {k: record["total"][k] for k in ("score", "closure", "expressions", "levels", "declBytes", "exprBytes", "levelBytes")},
            "source": {"commit": "0123456789abcdef0123456789abcdef01234567", "dir": "proof", "modules": 401, "lines": 102130, "code_lines": 78480, "bytes": 4456111},
            "export": {"sha256": "ab" * 32, "bytes": 1029558224, "zst_bytes": 110000000,
                       "url": "https://github.com/AndrewVSutherland2/FLTspeedrun/releases/download/record-0017/export.ndjson.zst"},
            "verification": {"build_seconds": 484.6, "kernels": [{"name": "Lean kernel", "result": "pass", "seconds": 700.2},
                                                                 {"name": "con-ron", "result": "pass", "seconds": 900.0}]},
            "pr": 12}
    check("record file", rc == 0 and r == want and list(r) == list(want), (r, err))
    rc, r, err = make()
    check("defaults: no label, no pull request, no link", rc == 0 and "label" not in r and r["pr"] is None and r["export"]["url"] is None, (r, err))
    for what, change, needle in [
            ("a verdict that is not a record", {"verdict": "not-a-record", "record": False, "valid": False}, "not a record"),
            ("a kernel that did not pass", {"kernels": [dict(record["kernels"][0], result="timeout")]}, "did not pass"),
            ("no kernels", {"kernels": []}, "between 1 and 8"),
            ("an unpinned base table", {"base_table": {"pinned": False}}, "other than the published one"),
            ("a score that is not the sum of its parts", {"main": dict(record["main"], score=33920066)}, "not the sum"),
            ("a total that is not the sum of its parts", {"total": dict(record["total"], score=158727713)}, "total is not the sum"),
            ("a verdict of the other board", {"board": "axioms"}, "is for board 'axioms'"),
            ("no export hash", {"export": {"bytes": 1}}, "no export hash")]:
        vv = json.loads(json.dumps(record)); vv.update(change)
        rc, r, err = make(verdict=vv)
        check("refuses " + what, rc == 1 and r is None and needle in err, err)
    rc, r, err = make(stats=dict(stats, ok=False))
    check("refuses a source tree that did not pass", rc == 1 and r is None and "did not pass" in err, err)
    rc, r, err = make(stats=dict(stats, board="axioms", proof_dir="proof-axioms"))
    check("refuses source statistics of the other board", rc == 1 and r is None and "statistics are for board" in err, err)
    ax = json.loads(json.dumps(record)); ax.update(board="axioms", score=158727714, current_record=160000000)
    rc, r, err = make(verdict=ax, stats=dict(stats, board="axioms", proof_dir="proof-axioms"), extra=["--board", "axioms"])
    check("a record of board axioms: board and total are written, score stays the main-board number",
          rc == 0 and r["board"] == "axioms" and r["score"] == 33920067 and r["total"]["score"] == 158727714
          and r["source"]["dir"] == "proof-axioms", (r, err))
    rc, r, err = make(verdict=dict(ax, score=33920067), stats=dict(stats, board="axioms", proof_dir="proof-axioms"),
                      extra=["--board", "axioms"])
    check("refuses a verdict whose ranked score is not its board's", rc == 1 and "ranked score" in err, err)
    # board tokens: the ranked number is the token count of the source statistics
    tk = json.loads(json.dumps(record)); tk.update(board="tokens", score=1046983, current_record=1046985, tokens=1046983)
    tstats = dict(stats, board="tokens", proof_dir="proof-tokens", stats=dict(stats["stats"], tokens=1046983))
    rc, r, err = make(verdict=tk, stats=tstats, extra=["--board", "tokens"])
    check("a record of board tokens: source.tokens is the ranked number, both canonical-byte numbers are kept",
          rc == 0 and r["board"] == "tokens" and r["source"]["tokens"] == 1046983 and r["source"]["dir"] == "proof-tokens"
          and r["score"] == 33920067 and r["total"]["score"] == 158727714, (r, err))
    rc, r, err = make(verdict=dict(tk, score=1046984), stats=tstats, extra=["--board", "tokens"])
    check("board tokens: refuses a verdict whose score is not the count of the source", rc == 1 and "ranked score" in err, err)
    rc, r, err = make(verdict=tk, stats=dict(tstats, stats=stats["stats"]), extra=["--board", "tokens"])
    check("board tokens: refuses source statistics without a count", rc == 1 and "no token count" in err, err)
    rc, r, err = make(verdict=tk, stats=stats, extra=["--board", "tokens"])
    check("board tokens: refuses the statistics of another directory", rc == 1 and "statistics are for board" in err, err)
    rc, r, err = make(verdict=tk, stats=dict(stats, stats=dict(stats["stats"], tokens=1046983)),
                      extra=["--board", "tokens", "--source-dir", "proof"])
    check("board tokens, history: --source-dir proof for a record whose proof is in proof/ of its commit",
          rc == 0 and r["source"]["dir"] == "proof" and r["source"]["tokens"] == 1046983, (r, err))
    rc, r, err = make(verdict=tk, stats=tstats, extra=["--board", "tokens", "--source-dir", "judge"])
    check("--source-dir must be the directory of a board", rc == 1 and "--source-dir" in err, err)
    # board cost: the ranked number is the count of the verdict, with the kernel and the counter of the configuration
    ct = json.loads(json.dumps(record)); ct.update(board="cost", score=1311256721542, current_record=1602451006588, instructions=1311256721542)
    cstats = dict(stats, board="cost", proof_dir="proof-cost")
    rc, r, err = make(verdict=ct, stats=cstats, extra=["--board", "cost"])
    check("a record of board cost: the count, the Lean and the counter", rc == 0 and r["cost"]
          == {"instructions": 1311256721542, "lean": CFG["judging"]["lean_version"], "counter": CFG["judging"]["counter"]}
          and r["score"] == 33920067 and r["total"]["score"] == 158727714 and r["source"]["dir"] == "proof-cost"
          and list(r)[:11] == ["board", "record", "entry", "date", "submitter", "models", "summary", "score", "fields", "total", "cost"], (r, err))
    for what, change, needle in (("a score that is not the count", {"score": 1311256721541}, "ranked score"),
                                 ("no count", {"instructions": None}, "count of the instructions"),
                                 ("a count that is a fraction", {"instructions": 1311256721542.0}, "count of the instructions"),
                                 ("a count of zero", {"instructions": 0, "score": 0}, "count of the instructions")):
        rc, r, err = make(verdict=dict(ct, **change), stats=cstats, extra=["--board", "cost"])
        check("board cost: refuses " + what, rc == 1 and r is None and needle in err, (r, err))
    rc, r, err = make(verdict=dict(record, instructions=5))
    check("board main: a count is not in the record", rc == 0 and "cost" not in r, (r, err))
    rc, r, err = make(verdict=ct, stats=dict(stats, board="axioms", proof_dir="proof-axioms"), extra=["--board", "cost"])
    check("board cost: refuses the statistics of another board", rc == 1 and "statistics are for board" in err, err)
    rc, r, err = make(stats=dict(stats, stats=dict(stats["stats"], tokens=1088218)))
    check("board main: a token count of the source is recorded for information", rc == 0 and r["source"]["tokens"] == 1088218
          and r["score"] == 33920067, (r, err))
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "make_record.py"), "--verdict", put("v.json", json.dumps(record)),
                        "--source-stats", put("s.json", json.dumps(stats)), "--submission", put("sub.json", json.dumps(sub)),
                        "--record", "1", "--date", "2026-12-20", "--commit", "0" * 40, "--out", os.path.join(TMP, "x.json")],
                       capture_output=True)
    check("make_record: the board must be named", p.returncode == 2 and b"--board" in p.stderr, p.stderr)
    for args, what in ((["--board", "main"], "a record without an entry number"),
                       (["--board", "main", "--entry", "x"], "an entry number that is not an integer"),
                       (["--board", "main", "--entry", "1.5"], "an entry number that is not an integer")):
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "make_record.py"), "--verdict", put("v.json", json.dumps(record)),
                            "--source-stats", put("s.json", json.dumps(stats)), "--submission", put("sub.json", json.dumps(sub)),
                            "--record", "1", "--date", "2026-12-20", "--commit", "0" * 40, "--out", os.path.join(TMP, "x.json")]
                           + args, capture_output=True)
        check("make_record refuses " + what, p.returncode == 2 and b"--entry" in p.stderr and not os.path.exists(os.path.join(TMP, "x.json")),
              p.stderr)
    rc, r, err = make(extra=["--entry", "-1"])
    check("make_record refuses a negative entry number", rc == 1 and "--entry must be an integer of at least 0" in err, err)
    rc, r, err = make(n=0, extra=["--entry", "0"])
    check("entry 0 (the first submission)", rc == 0 and r["entry"] == 0, (r, err))
    rc, r, err = make(sub={"submitter": "A" + chr(0x202e) + "  B\n" + "x" * 200, "models": ["m" * 100, "ok"], "summary": HOSTILE})
    check("contestant text is cleaned and clamped", rc == 0 and r["submitter"].startswith("A B x") and len(r["submitter"]) == 80
          and len(r["models"][0]) == 60 and "\n" not in r["summary"] and chr(0x202e) not in r["summary"], (r, err))
    rc, r, err = make(extra=["--export-url", "javascript:alert(1)"])
    check("refuses a link that is not to github.com", rc == 1 and r is None, err)

    # ---- the time limit of the build
    import build_export
    cfg = json.load(open(os.path.join(JUDGE, "config.json"), encoding="utf-8"))
    got = {(b, r): build_export.build_seconds(cfg, b, r) for b in list(cfg["boards"]) + [None] for r in (False, True)}
    check("a submission has 90 minutes for the build, or 30 for tokens and lines; its rebuild 150, or 50",
          got == {("main", False): 5400, ("axioms", False): 5400, (None, False): 5400, ("tokens", False): 1800,
                  ("main", True): 9000, ("axioms", True): 9000, (None, True): 9000, ("tokens", True): 3000,
                  ("cost", False): 5400, ("cost", True): 9000, ("lines", False): 1800, ("lines", True): 3000}, got)

    # ---- agreement with the site generator
    site = os.path.join(os.path.dirname(JUDGE), "site", "build.py")
    if os.path.exists(site):
        spec = importlib.util.spec_from_file_location("site_build", site)
        sb = importlib.util.module_from_spec(spec); sys.modules["site_build"] = sb; spec.loader.exec_module(sb)
        samples = [HOSTILE, "plain", "  a   b  ", "e" + chr(0x301) * 9, "x" * 500, "tab\there", chr(0x200d) + "zwj", ""]
        check("clean_text is the site generator's",
              all(textclean.clean_text(s, n) == sb.clean_text(s, n) for s in samples for n in (5, 40, 300)))
        import pathlib
        site_cfg = {"repo_url": CFG["repository"], "proof_dirs": sorted(v["proof_dir"] for v in CFG["boards"].values())}
        # the measure of the site that each board of the judge ranks by (site/build.py, MEASURES)
        site_ranked = {"result": "score", "total": "total.score", "tokens": "source.tokens", "instructions": "cost.instructions",
                       "lines": "lines.lines"}
        check("every board of the judge is ranked by a measure of the site (the board lines is not on the site yet)",
              [b for b, c in CFG["boards"].items() if site_ranked[c["ranked"]] not in sb.MEASURES] in ([], ["lines"]))
        for board, vv, st2, extra in (("main", record, stats, []),
                                      ("axioms", ax, dict(stats, board="axioms", proof_dir="proof-axioms"), ["--board", "axioms"]),
                                      ("tokens", tk, tstats, ["--board", "tokens"]),
                                      ("cost", ct, cstats, ["--board", "cost"])):
            rc, r, err = make(verdict=vv, stats=st2, n=0, extra=extra + ["--label", "OpenAI original"])
            diag = sb.Diagnostics()
            try:
                rec = sb.parse_record(pathlib.Path(os.path.join(TMP, "0000.json")), board, site_cfg, diag)
                ok = (rec.score == 33920067 and rec.measure(site_ranked[CFG["boards"][board]["ranked"]]) == vv["score"]
                      and not diag.warnings)
            except TypeError as e:                # the site generator's interface changed: not a verdict on the record
                print("SKIP  site generator interface: %s" % e); continue
            except Exception as e:                # noqa: its validation refused the record
                ok = False; err = repr(e)
            check("the site generator accepts the record of board %s without warnings" % board, ok, err)

    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    shutil.rmtree(TMP, ignore_errors=True)
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
