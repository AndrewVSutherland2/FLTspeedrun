#!/usr/bin/env python3
"""Tests for the leaderboard ranked by lines: the rules of the source that need no Lean, the program that
runs the counter (judge/lines/measure.py) with stubs instead of the counter, judge.py and make_record.py.
No Lean needed; the tests of the sandbox need bubblewrap and are left out where it does not work.

  python3 -I judge/tests/test_lines.py
"""
import contextlib, copy, io, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE); sys.path.insert(0, HERE)
import cfg as config
import fltscore as fs
import build_export, judge, run_kernels, sandbox
import test_fltscore as T
from lines import measure, names, source_rules

CONFIG = os.path.join(JUDGE, "config.json")
RAW = config.load()[0]
SPEC = RAW["boards"]["lines"]
TMP = tempfile.mkdtemp(prefix="lines-test-")
FAILED = []; COUNT = [0]


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:700] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


def put(name, data):
    p = os.path.join(TMP, name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "wb") as f:
        f.write(data if isinstance(data, bytes) else (data if isinstance(data, str) else json.dumps(data)).encode("utf-8"))
    return p


def config_with(name, change):
    """A copy of config.json with a change of the board lines."""
    c = copy.deepcopy(RAW); change(c["boards"]["lines"])
    return put(name, c)


# ----------------------------------------------------------------------------- the rules that need no Lean
def test_source_rules():
    words = source_rules.forbidden_words()
    broken = lambda text: [(v["rule"], v["line"], v["word"]) for v in source_rules.check([("A.lean", text.encode("utf-8"))])["violations"]]
    missed = [w for w in words if broken("import Mathlib\n\n%s foo\n" % w) != [("command", 3, w)]]
    check("every word of the list is refused where a command begins (%d words)" % len(words), not missed and len(words) > 100, missed[:9])
    must = ("syntax macro macro_rules elab elab_rules notation notation3 infix infixl infixr prefix postfix declare_syntax_cat "
            "run_cmd run_elab run_meta initialize simproc #eval #print #check #synth #reduce #guard_msgs").split()
    check("the list has the commands that everybody knows", set(must) <= set(words), set(must) - set(words))
    for text in ("local notation \"x\" => 1\n", "open Nat in\nscoped syntax \"x\" : term\n", "@[simp] macro \"x\" : term => `(1)\n",
                 "set_option autoImplicit false in run_cmd pure ()\n", "theorem a : True := trivial#eval 1\n", "/- a /- b -/ -/#eval 1\n",
                 "@[simproc] def x := 1\n", "«macro» x\n", "def a := \"\\\"\"\n#check' a\n"):
        check("refused: %r" % text, [r for r, _, _ in broken(text)] == ["command"] or "macro" in text and broken(text), broken(text))
    for text in ("-- #eval 1, notation\n/- macro\n#print -/\ndef a := 1\n", 'def a := "notation #eval"\n', "theorem List.prefix_a : List.prefix = 1 := h.syntax\n",
                 "theorem a : #s = 1 := #(s)\n", "def myMacro := notation' + elab2\n", "example := x.macro.elab\n"):
        check("allowed: %r" % text, not broken(text), broken(text))
    check("lexical errors are violations", [r for r, _, _ in broken("def a := 1\n/- open")] == ["lexical"]
          and [r for r, _, _ in broken('def a := "open')] == ["lexical"])
    r = source_rules.check([("A.lean", b"def a := 1 -- \xff\n")])
    check("a file that is not UTF-8 is refused", not r["ok"] and r["counts"] == {"lexical": 1}, r)
    r = source_rules.check([("A.lean", b"#eval 1\n" * 3000), ("B.lean", b"macro\n")])
    check("all violations are counted, the first ones listed", r["counts"] == {"command": 3001} and len(r["violations"]) == source_rules.MAX_LISTED
          and r["violations"][499]["line"] == 500, (r["counts"], len(r["violations"])))


# ----------------------------------------------------------------------------- check_source.py on this board
def tree(name, files, project=None):
    top = os.path.join(TMP, name); d = os.path.join(top, "proof-lines")
    source = project or os.path.join(JUDGE, RAW["bases"][SPEC["base"]]["project_dir"])
    for f in RAW["build"]["project_files"]:
        put("%s/proof-lines/%s" % (name, f), open(os.path.join(source, f), "rb").read())
    for f, text in files.items():
        put("%s/proof-lines/%s" % (name, f), text)
    return top, d


def check_source(top, board_dir="proof-lines"):
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", top, "--proof-dir", board_dir, "--metadata",
                        "none", "--json", os.path.join(top, "r.json")], capture_output=True)
    return p.returncode, json.load(open(os.path.join(top, "r.json")))


def test_check_source():
    base = RAW["bases"][SPEC["base"]]
    lists = [set(open(os.path.join(JUDGE, c["modules"])).read().split()) for c in (RAW, base)]
    only_old, only_new = sorted(lists[0] - lists[1])[0], sorted(lists[1] - lists[0])[0]
    good = "import %s\ntheorem fermatLastTheorem : True := trivial\n"
    rc, r = check_source(tree("s1", {"FLT.lean": good % only_new})[0])
    check("check_source: a tree with the Lake files and a module of the base of the board", rc == 0 and r["board"] == "lines"
          and r["token_rules"] == {"ok": True, "counts": {}} and r["stats"]["tokens"] > 0, r["errors"])
    rc, r = check_source(tree("s2", {"FLT.lean": good % only_old})[0])
    check("check_source: a module that only the other base has is refused", rc == 1 and "neither a module" in r["errors"][0], r["errors"])
    rc, r = check_source(tree("s3", {"FLT.lean": good % only_new}, os.path.join(JUDGE, "project"))[0])
    check("check_source: the Lake files of the other base are refused", rc == 1
          and [e.split(" ")[0] for e in r["errors"]] == ["proof-lines/lake-manifest.json", "proof-lines/lakefile.toml", "proof-lines/lean-toolchain"], r["errors"])
    rc, r = check_source(tree("s4", {"FLT.lean": good % only_new + 'notation "x" => 1\n#eval x\n'})[0])
    check("check_source: commands that define syntax or begin with # are refused", rc == 1 and r["token_rules"] == {"ok": False, "counts": {"command": 2}}
          and "proof-lines/FLT.lean:3: notation: defines syntax" in r["errors"][0] and "'#eval'" in r["errors"][1], r["errors"])


# ----------------------------------------------------------------------------- the counter, with stubs
NAMES = {"unnamed": 0, "files": {"FLT.lean": ["fermatLastTheorem"]}}
GOOD = '{"score": 7, "tokens": 40, "violations": [], "names": {"unnamed": 0, "files": {}}}'
VIOLATION = {"rule": "command", "file": "FLT.lean", "line": 3, "word": "axiom", "message": "not permitted"}


def test_answers():
    def outcome(raw):
        try:
            return measure.read_answer(raw if isinstance(raw, bytes) else raw.encode("utf-8"))
        except measure.Broken as e:
            return str(e)
    answer = lambda **kw: json.dumps({**{"score": 7, "tokens": 40, "violations": [], "names": NAMES}, **kw})
    check("answer: numbers and no violation", outcome(answer()) == (7, 40, [], NAMES))
    check("answer: violations, with or without numbers", outcome(answer(violations=[VIOLATION])) == (7, 40, [VIOLATION], NAMES)
          and outcome(answer(score=None, tokens=None, violations=[VIOLATION])) == (None, None, [VIOLATION], NAMES))
    for what, raw in [("nothing", ""), ("text", "7 lines\n"), ("two objects", GOOD + "\n" + GOOD), ("text before the object", "ok\n" + GOOD),
                      ("a list", "[%s]" % GOOD), ("a key twice", GOOD[:-1] + ', "score": 1}'), ("a key too many", answer(lines=7)),
                      ("a key missing", '{"score": 7, "violations": []}'), ("not UTF-8", b'{"score": 7, "tokens": 40, "violations": [], "names": "\xff"}'),
                      ("names null", answer(names=None)), ("names without files", answer(names={"unnamed": 0})), ("a name that is a number", answer(names={"unnamed": 0, "files": {"A.lean": [1]}})),
                      ("a negative number of instances", answer(names={"unnamed": -1, "files": {}})),
                      ("deep nesting", "[" * 200000), ("score true", answer(score=True)), ("score 0", answer(score=0)), ("score -1", answer(score=-1)),
                      ("score 7.0", answer(score=7.0)), ("score as text", answer(score="7")), ("score NaN", GOOD.replace("7", "NaN")),
                      ("score Infinity", GOOD.replace("7", "Infinity")), ("a huge score", answer(score=10**9 + 1)),
                      ("a number too long to read", GOOD.replace("7", "7" * 5000)), ("tokens null without a violation", answer(tokens=None)),
                      ("no number and no violation", answer(score=None, tokens=None)), ("violations null", answer(violations=None)),
                      ("a violation that is text", answer(violations=["x"])), ("a violation without a line", answer(violations=[{k: v for k, v in VIOLATION.items() if k != "line"}])),
                      ("a violation in line -1", answer(violations=[dict(VIOLATION, line=-1)])), ("a violation with a list", answer(violations=[dict(VIOLATION, word=[])])),
                      ("a rule with spaces", answer(violations=[dict(VIOLATION, rule="a b")])), ("a rule with a long name", answer(violations=[dict(VIOLATION, rule="a" * 41)]))]:
        got = outcome(raw)
        check("answer: %s is refused" % what, isinstance(got, str), got)


def test_plausible():
    limits = SPEC["line_counter"]["plausible"]
    why = lambda lines, tokens, here=1049224: measure.implausible(lines, tokens, here, limits)
    check("plausible: record 0, and a proof of half its length", why(81800, 1048631) is None and why(40000, 500000, 510000) is None)
    for what, args in (("too few lines", (999, 1048631)), ("too few tokens", (1000, 9999, 10000)), ("one line", (1, 1)), ("half the tokens", (81800, 524000)),
                       ("twice the tokens", (81800, 2097000)), ("a third of the lines", (26000, 1048631))):
        check("not plausible: %s" % what, isinstance(why(*args), str), why(*args))


# A stand-in for the compiled counter/FltLines.lean.  What it does with a file is in the file.
FLTLINES = '''#!/usr/bin/python3 -I
import json, os, sys, time
def result(path, x):
    with open(path, "x") as f:
        f.write(json.dumps(x) + "\\n")
if sys.argv[1] == "--imports":
    result(sys.argv[2], [{"file": f, "bad": False, "imports": [l.split()[1] for l in open(f) if l.startswith("import ")]} for f in sys.argv[3:]])
    sys.exit(0)
a, module, path = dict(zip(sys.argv[1:-2:2], sys.argv[2:-2:2])), sys.argv[-2], sys.argv[-1]
here = os.path.dirname(os.path.abspath(__file__))
assert set(a) == {"--result", "--rules", "--kinds", "--olean", "--text"} and a["--rules"] == here + "/rules.txt" and a["--kinds"] == here + "/kinds.txt"
assert os.environ["LEAN_PATH"].endswith(":" + a["--olean"]) and os.environ["LEAN_NUM_THREADS"] == "1"
text = open(path).read()
for l in text.splitlines():                          # the files that it imports were counted before
    if l.startswith("import OAI"):
        assert os.path.exists(os.path.join(a["--olean"], l.split()[1]))
open(os.path.join(a["--olean"], module), "w").close()
n, status = text.count("\\n"), 0
r = {"module": module, "tokens": 10 * n, "score": {"lines": n, "wide": 1, "separators": 2, "bys": 3}, "header": 1}
names = {"declared": [module + ".x"], "unnamed": 1}
for l in text.splitlines():
    if l.startswith("-- DO "):
        exec(l[6:])
if names:
    f = os.path.join(a["--text"], module.replace(".", "/") + ".names")
    os.makedirs(os.path.dirname(f), exist_ok=True)
    open(f, "w").write(json.dumps(names))
result(a["--result"], r)
sys.exit(status)
'''


def test_count():
    """count.py with the count_entry.py of the counter, and that program."""
    top = os.path.join(TMP, "counter"); n = [0]
    for f, to in (("counter/rules.txt", "counter/rules.txt"), ("counter/kinds.txt", "counter/kinds.txt"), ("count_entry.py", "count_entry.py"), ("count.py", "count")):
        shutil.copy(os.path.join(JUDGE, "lines", f), put("counter/" + to, ""))
    os.chmod(put("counter/counter/fltlines", FLTLINES), 0o755)

    def count(files, *opts):
        n[0] += 1
        for f, text in files.items():
            put("ce%d/%s" % (n[0], f), text)
        tmp = os.path.join(TMP, "ce-tmp"); os.makedirs(tmp, exist_ok=True)
        p = subprocess.run([sys.executable, "-I", os.path.join(top, "count"), os.path.join(TMP, "ce%d" % n[0])] + list(opts), capture_output=True,
                           env={"PATH": os.environ["PATH"], "LEAN_PATH": "/lib", "TMPDIR": tmp})
        left = os.listdir(tmp)
        return p.returncode, json.loads(p.stdout) if p.stdout else None, p.stderr.decode() + " ".join(left)

    good = {"FLT.lean": "import Mathlib\nimport OAI.B\n", "OAI/B.lean": "import OAI.A\n", "OAI/A.lean": "import Mathlib\n"}
    rc, r, err = count(good)
    check("count: the sums over the files, each counted after those it imports", rc == 0 and r["score"] == 4 + 3 * 6 and r["tokens"] == 40 and r["violations"] == []
          and err == "" and r["names"] == {"unnamed": 3, "files": {"FLT.lean": ["FLT.x"], "OAI/A.lean": ["OAI.A.x"], "OAI/B.lean": ["OAI.B.x"]}}, (rc, r, err))
    check("count: the answer is what measure.py wants", measure.read_answer(json.dumps(r).encode())[0] == 22, r)
    with_a = lambda text: dict(good, **{"OAI/A.lean": text})
    said = ["12: command macro (Lean.Parser.Command.macro)", "3: attribute tactic", "4: set_option doc.verso true", "5: deriving Repr", "6: name literal or quotation `x",
            "7: syntax \"panic!\" (Lean.Parser.Term.panic)", "8: cannot be counted: text differs: expected a found b", "9: syntax error: unexpected token", "10: comment sign that does not follow white space",
            "11: something: new"]
    rc, r, err = count(with_a("-- DO r = dict(module=module, violations=%r, numViolations=70); status = 1\n" % said))
    check("count: violations, with their rule, file and line, and no number", rc == 0 and r["score"] is None and r["tokens"] is None
          and [(v["rule"], v["line"]) for v in r["violations"]] == [("command", 12), ("attribute", 3), ("option", 4), ("deriving", 5), ("quotation", 6), ("syntax", 7),
                                                                    ("layout", 8), ("syntax", 9), ("comment", 10), ("other", 11), ("other", 0)]
          and {v["file"] for v in r["violations"][:-1]} == {"OAI/A.lean"} and r["violations"][-1]["message"] == "and 60 more"
          and measure.read_answer(json.dumps(r).encode())[2] == r["violations"], (rc, r, err))
    rc, r, err = count(with_a("import FLT\n"))
    check("count: files that import each other", rc == 0 and r["score"] is None and r["violations"][0]["message"] == "import cycle", (rc, r, err))
    rc, r, err = count(with_a("-- DO time.sleep(60)\n"), "--file-seconds", "1")
    check("count: the time limit for a file: no answer, and the reason", rc == 3 and r is None and err == "count: OAI.A: takes more than 1 s to count\n", (rc, r, err))
    forged = "print(json.dumps(r), flush=True); os.write(2, b'x'); "
    for what, do in (("ends with status 1", "status = 1"), ("dies", "os.kill(os.getpid(), 9)"), ("leaves no result", "os._exit(0)"), ("prints a result", forged + "os._exit(0)"),
                     ("leaves two results", "result(a['--result'] + '2', r)"), ("reports on another file", "r['module'] = 'X'"), ("leaves out the score", "del r['score']"),
                     ("leaves out a part of it", "del r['score']['bys']"), ("gives a negative number", "r['score']['bys'] = -1"), ("gives a fraction", "r['tokens'] = 1.5"),
                     ("leaves out the tokens", "del r['tokens']"), ("gives a score and violations", "r.update(violations=['1: x'], numViolations=1)"),
                     ("counts violations and lists none", "r = dict(module=module, violations=[], numViolations=1); status = 1"), ("leaves out the names", "names = None"),
                     ("gives names of another form", "names['declared'] = [1]")):
        rc, r, err = count(with_a("-- DO %s\n" % do))
        check("count: a counter that %s: no answer" % what, rc == 3 and r is None and err.startswith("count: "), (rc, r, err))
    rc, r, err = count({"README": "x"})
    check("count: no Lean file: no answer", rc == 3 and r is None, (rc, r, err))
    # the test that the author of the counter made for it
    p = subprocess.run([sys.executable, os.path.join(JUDGE, "lines", "test", "fake.py")], capture_output=True, text=True, env={"PATH": os.environ["PATH"], "LEAN_PATH": "/lib"})
    check("count_entry.py with 32 false counters (lines/test/fake.py)", p.returncode == 0 and "32 cases, unexpected: 0" in p.stdout, p.stdout[-600:] + p.stderr)


def test_names():
    table = put("names.table", "# x\n" + "0\tthm\tNat.add_comm\n0\tdef\tChebyshev.theta\n")
    seen = {"unnamed": 2, "files": {"OAI/A.lean": ["OAI.S", "OAI.S.x", "OAI.S.toT", "OAI.f", "OAI.g", "OAI.g_*", "OAI.h.below"], "OAI/B.lean": ["OAI.p", "main"]}}
    look = lambda *new: names.compare([list(n) if isinstance(n, tuple) else ["thm", n] for n in new], seen, table)
    good = ["OAI.S", "OAI.S.x", "OAI.S.toT", ("ctor", "OAI.S.mk"), ("rec", "OAI.S.rec"), "OAI.S.mk.inj", "OAI.S.mk.injEq", "OAI.S.casesOn", "OAI.f.match_1", "OAI.f._proof_1_2",
            "OAI.f.match_1.eq_2", "OAI.f.eq_def", "OAI.g_apply", "OAI.g_apply._proof_1", "OAI.h.below", "OAI.h.below.eq_1", "_private.OAI.B.0.OAI.p", "_private.OAI.B.0.OAI.f._simp_1",
            "_private.OAI.B.0.Chebyshev.theta.eq_1", "OAI.instFoo", "OAI.instFoo._proof_3", "OAI.S.instBar"]
    r = look(*good)
    check("names: what Lean makes from what the counter saw is explained", r == {"checked": len(good) - 2, "unexplained": 0, "examples": [], "instances": 2, "instances_seen": 2}, r)
    for bad in ("OAI.hidden", "OAI.f.hidden", "OAI.f.match_1.hidden", "OAI.f_apply", "_private.OAI.A.0.OAI.p", "_private.OAI.B.0.OAI.q", "Chebyshev.theta.hidden", "OAI.q.eq_1", "Nat.add_comm.x"):
        r = look(*good, bad)
        check("names: %s is not explained" % bad, r["unexplained"] == 1 and r["examples"] == [bad], r)
    r = look(*good, "OAI.instHidden")
    check("names: more instances without a name than the counter saw", r["unexplained"] == 1 and r["instances"] == 3, r)
    r = look(*["OAI.x%d" % i for i in range(100)])
    check("names: all are counted and the first ones shown", r["unexplained"] == 100 and len(r["examples"]) == names.SHOWN, r)


ANY = {"min_lines": 1, "min_tokens": 1, "tokens_percent": 10**9, "tokens_per_line": 10**9}         # for small files


class Bench:
    """A toolchain, a base and counters that are none, for measure.py."""

    def __init__(self):
        b = RAW["bases"][SPEC["base"]]["build"]
        lean = put("toolchain/bin/lean", "#!/bin/sh\necho 'Lean (version %s, x86_64, commit %s, Release)'\n" % (b["lean_version"], b["lean_githash"]))
        os.chmod(lean, 0o755)
        put("toolchain/lib/lean/Init.olean", "x")
        put("base/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean", "x"); put("base/.flt-base-ok", "x")
        self.good = tree("work1", {"FLT.lean": "import Mathlib\nimport OAI.A\ntheorem fermatLastTheorem : True := trivial\n", "OAI/A.lean": "import Mathlib\n"})[1]
        self.n = 0

    def run(self, stub, proof=None, change=None, board="lines", counter=None, opts=()):
        """measure.py with a counter that is this Python program.  Returns (exit status, report or None, what it printed)."""
        self.n += 1
        if counter is None:
            counter = os.path.dirname(put("counter%d/count" % self.n, "#!/usr/bin/python3 -I\nimport json, os, sys\n" + stub))
            os.chmod(os.path.join(counter, "count"), 0o755)
        conf = config_with("measure.json", lambda s: (s["line_counter"]["plausible"].update(ANY), change and change(s))) if change != "none" else CONFIG
        out = os.path.join(TMP, "report%d" % self.n, "report.json"); os.makedirs(os.path.dirname(out))
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "lines", "measure.py"), "--config", conf, "--board", board, "--proof", proof or self.good,
                            "--base", os.path.join(TMP, "base"), "--counter", counter, "--out", out] + list(opts), capture_output=True,
                           env={"PATH": os.environ["PATH"], "HOME": TMP, "FLT_TOOLCHAIN_BUILD": os.path.join(TMP, "toolchain")})
        self.left = sorted(os.listdir(os.path.dirname(out)))
        return p.returncode, json.load(open(out)) if os.path.exists(out) else None, (p.stdout + p.stderr).decode("utf-8", "replace")


def test_measure():
    b = Bench()
    rc, r, text = b.run("print(%r)" % GOOD, proof=tree("w2", {"FLT.lean": "import Mathlib\nsyntax \"x\" : term\n"})[1])
    check("measure: a rule of the source is broken: refused without the counter", rc == 0 and r["ok"] is False and r["lines"] is None
          and r["counts"] == {"command": 1} and r["violations"][0]["line"] == 2 and r["counter"]["seconds"] is None, (rc, r, text))
    rc, r, text = b.run("", board="main")
    check("measure: a board that is not ranked by lines", rc == 2 and r is None and "ranked by lines" in text, text)
    rc, r, text = b.run("", proof=os.path.join(TMP, "nothing"))
    check("measure: a directory that is not there is an error of the caller", rc == 2 and r is None, (rc, r, text))
    rc, r, text = b.run("", counter=os.path.join(TMP, "nothing"))
    check("measure: no counter: no report", rc == 2 and r is None and "no counter" in text, text)
    with contextlib.redirect_stdout(io.StringIO()):
        works = sandbox.self_test("bwrap") == 0
    if not works:
        print("SKIP  the sandbox does not work here, so the tests of the counter in it are left out")
        return
    rc, r, text = b.run("print(%r)" % GOOD)
    check("measure: a count", rc == 0 and r["ok"] is True and r["lines"] == 7 and r["tokens"] == 40 and r["violations"] == [] and r["counts"] == {}
          and r["problem"] is None and r["error"] is None and r["code_lines"] == 4 and r["names"] == {"unnamed": 0, "files": {}} and r["board"] == "lines" and r["counter"]["name"] == SPEC["line_counter"]["name"]
          and r["config_sha256"] == fs.sha256(open(os.path.join(TMP, "measure.json"), "rb").read()).hexdigest() and r["tokens_here"] == 12 and b.left == ["report.json", "report.json.count", "report.json.log"], (rc, r, text, b.left))
    # What the counter sees: everything it prints here is an error unless it is as measure.py says.
    look = '''
def refused(f):
    try: f()
    except OSError: return True
files = sorted(os.path.relpath(os.path.join(d, f), "/work") for d, _, fs in os.walk("/work") for f in fs)
facts = {
  "files": files == ["FLT.lean", "OAI/A.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain"],
  "cwd": os.getcwd() == "/work",
  "argv": sys.argv[1:] == ["/work", "--jobs", "4", "--file-seconds", "120"],
  "environment": sorted(set(os.environ) - {"PWD", "LC_CTYPE", "SHLVL", "_"}) == ["HOME", "LANG", "LEAN_ABORT_ON_PANIC", "LEAN_PATH", "LEAN_SYSROOT", "PATH"],
  "LEAN_PATH": os.environ["LEAN_PATH"] == "/judge/toolchain/lib/lean:/judge/packages/mathlib/.lake/build/lib/lean"
               and all(os.path.isdir(d) for d in os.environ["LEAN_PATH"].split(":")),
  "read-only": all(refused(lambda: open(d + "/x", "w")) for d in ("", "/work", "/judge/counter", "/judge/toolchain", "/judge/packages")),
  "scratch": open("/tmp/x", "w").write("x") == 1,
  "no network": os.listdir("/sys/class/net") == ["lo"] if os.path.isdir("/sys/class/net") else True,
  "nothing else": not any(os.path.exists(d) for d in ("/home", "/etc", "/opt", "/var")),
  "the judge's lakefile": "meta.restrict = true" in open("lakefile.toml").read(),
}
bad = [k for k, v in facts.items() if not v]
print(json.dumps({"score": 1, "tokens": 1, "violations": [{"rule": "seen", "file": "", "line": 0, "word": k, "message": ""} for k in bad],
                  "names": {"unnamed": 0, "files": {}}}))
'''
    rc, r, text = b.run(look)
    check("measure: the counter gets the files and nothing else", rc == 0 and r["ok"], (rc, r, text))
    top = tree("w3", {"FLT.lean": "import Mathlib\n", "Evil.lean": "import Mathlib\n"})[1]
    rc, r, text = b.run("print(%r)" % GOOD, proof=top)
    check("measure: a Lean file that a submission may not contain is not passed over", rc == 0 and not r["ok"] and "may not contain" in r["problem"], (rc, r))
    many = [dict(VIOLATION, line=i, message="m" * 5000, file="F" * 5000) for i in range(300)]
    rc, r, text = b.run("print(json.dumps({'score': 5, 'tokens': None, 'violations': %r, 'names': {'unnamed': 0, 'files': {}}}))" % many)
    check("measure: violations are counted, listed up to a limit, and cut, and the numbers are dropped", rc == 0 and r["ok"] is False and r["lines"] is None and r["tokens"] is None
          and r["counts"] == {"command": 300} and len(r["violations"]) == 100 and len(r["violations"][0]["message"]) == 300, (rc, r and r["counts"]))
    limit = lambda **kw: (lambda s: s["line_counter"].update(kw))
    rc, r, text = b.run("import time; print(%r, flush=True); time.sleep(60)" % GOOD, change=limit(seconds=2))
    no_count = lambda rc, r, word: (rc == 0 and r["ok"] is False and r["lines"] is None and r["tokens"] is None and r["violations"] == []
                                    and r["problem"] is None and word in r["error"])
    check("measure: the time limit: an error with the reason, whatever was printed", no_count(rc, r, "reached its limit of 2 s"), (rc, r, text))
    rc, r, text = b.run("import time; time.sleep(3)\nif sys.argv[-1] == '9': print(%r)" % GOOD, change=limit(seconds=1, record_seconds=30, record_file_seconds=9),
                        opts=["--record"])
    check("measure: the record run has its own time limits", rc == 0 and r["ok"] is True, (rc, r, text))
    rc, r, text = b.run("import time; x = b'x' * (300 << 20); print(%r, flush=True); time.sleep(60)" % GOOD, change=limit(memory_mb=100))
    check("measure: the memory limit: an error with the reason", no_count(rc, r, "100 MB of memory"), (rc, r, text))
    for what, stub in (("prints more than the limit", "sys.stdout.write(' ' * (3 << 20) + %r)" % GOOD),
                       ("ends with status 1 after a good answer", "print(%r); sys.exit(1)" % GOOD),
                       ("ends with status 2", "sys.exit(2)"), ("dies", "print(%r, flush=True); os.kill(os.getpid(), 9)" % GOOD),
                       ("prints nothing", ""), ("prints text", "print('done')"), ("prints two answers", "print(%r); print(%r)" % (GOOD, GOOD))):
        rc, r, text = b.run(stub, change=limit(output_mb=1))
        check("measure: a counter that %s: an error, never a score" % what, no_count(rc, r, "counter") and "no count" in text, (rc, r, text))
    rc, r, text = b.run("print('count: OAI.A: takes more than 120 s to count', file=sys.stderr); sys.exit(3)")
    check("measure: the error says what the counter said last", no_count(rc, r, "OAI.A: takes more than 120 s"), (rc, r, text))
    # If a file could make the counter print what it likes: a small number is an error for a person, never a score.
    rc, r, text = b.run("print(%r)" % GOOD.replace("7", "1").replace("40", "1"), change="none")
    check("measure: a forged count of 1 line: an error, never a score", no_count(rc, r, "not plausible (fewer than 1000 lines); somebody has to look at it"), (rc, r, text))
    rc, r, text = b.run("print(%r)" % GOOD, change=lambda s: s["line_counter"]["plausible"].update(tokens_percent=10))
    check("measure: tokens that differ from the count of flttokens.py: an error", no_count(rc, r, "flttokens.py counts 12 tokens"), (rc, r, text))
    keep = put("mine/file", "x")
    rc, r, text = b.run("print(%r)" % GOOD, opts=["--work", os.path.dirname(keep)])
    check("measure: a work directory that exists is refused and left alone", rc == 2 and os.path.exists(keep), (rc, text))


# ----------------------------------------------------------------------------- judge.py and make_record.py
def lines_exports():
    """A base table and a good export as the base of the board makes them, and one of the other base."""
    old = {}
    for key, board in (("other", "main"), ("good", "lines")):
        T.CFG = fs.load_config(CONFIG, board); T.FORMAT = T.CFG["export"]["format"]; T.META = {"meta": fs.expected_meta(T.CFG)}
        b = T.Builder(); T.base(b)
        table = os.path.join(TMP, key + ".table")
        subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--board", board, "table", put(key + "-base.ndjson", b.text()), "-o",
                        table, "-q"], check=True, capture_output=True)
        b = T.Builder(); k = T.base(b)
        b.thm("helper", k["True"], k["intro"]); b.thm(T.THM, b.const(T.STMT), b.const("helper"))
        old[key] = (put(key + ".ndjson", b.text()), table)
    return old


def report(**kw):
    return put("line-report.json", {**{"board": "lines", "ok": True, "lines": 700, "tokens": 9000, "violations": [], "counts": {}, "problem": None, "error": None, "code_lines": 650,
                                       "names": {"unnamed": 0, "files": {"FLT.lean": ["helper", T.THM]}}, "counter": {"name": "x", "seconds": 1.0, "peak_memory_mb": 5}}, **kw})


def verify(export, table, current, *opts, board="lines", conf=CONFIG):
    out = tempfile.mkdtemp(dir=TMP)
    if board == "lines" and conf == CONFIG and str(current).isdigit() and "--current-tokens" not in opts:
        opts += ("--current-tokens", "9000")      # the board asks for it
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--config", conf, "--board", board, "--export", export,
                        "--base-table", table, "--current-record", str(current), "--out", out, "--unpinned-table"] + list(opts), capture_output=True)
    path = os.path.join(out, "verdict.json")
    v = json.load(open(path)) if os.path.exists(path) else None
    return p.returncode, v, open(os.path.join(out, "verdict.md")).read() if v else p.stderr.decode()


def test_judge():
    exports = lines_exports()
    good, table = exports["good"]
    kernels = [{"id": k["id"], "name": k["name"], "threads": k["threads"], "result": "pass", "detail": "accepted", "seconds": 1.0, "cpu_seconds": 1.0,
                "peak_memory_mb": 1, "max_process_rss_mb": 1} for k in RAW["bases"][SPEC["base"]]["judging"]["kernels"]]

    def passed(conf=CONFIG, kernels=kernels):
        return ["--reuse-kernels", put("prev.json", {
            "board": "lines", "started": "2026-12-28T00:00:00Z", "tools": {"config_sha256": fs.sha256(open(conf, "rb").read()).hexdigest()},
            "export": {"sha256": fs.sha256(open(good, "rb").read()).hexdigest()}, "kernels": kernels})]

    rc, v, md = verify(good, table, 701, "--line-report", report(), *passed())
    check("judge: fewer lines, and the kernels accept: a record", rc == 0 and v["verdict"] == "record" and v["score"] == v["lines"] == 700 and v["tokens"] == 9000
          and v["main"]["score"] == 62 and v["tools"]["judging_toolchain"] == "leanprover/lean4:v4.38.0-rc2" and v["tools"]["lean4export"] is None
          and v["current_tokens"] == 9000 and "700 lines (Lines of code)" in md and "the current record has 9,000, and a new record must not have more" in md
          and "v4.38.0-rc2" in md and v["code_lines"] == 650 and "(for information): 650." in md
          and v["names"] == {"checked": 2, "unexplained": 0, "examples": [], "instances": 0, "instances_seen": 0}
          and "2 declarations of the export were looked for in the source that was counted; all were found." in md, (rc, v, md))
    record = v
    check("judge: without build.json there is a remark about the warnings", v["refused_warnings"] is None and "The warnings of the build were not looked at" in md, md)
    build = lambda **kw: ["--build-json", put("build.json", dict({"ok": True, "seconds": {"build": 5.0}}, **kw))]
    rc, v, md = verify(good, table, 701, "--line-report", report(), *build(refused_warnings=[]), *passed())
    check("judge: the build printed no such warning: a record", rc == 0 and v["refused_warnings"] == [] and v["build"]["seconds"] == 5.0 and "were not looked at" not in md, (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", report(), *build(refused_warnings=["linter.ambiguousOpen: OAI/A.lean:3:5: two readings"]), *passed())
    check("judge: the build printed such a warning: invalid, with file and line", rc == 1 and v["verdict"] == "invalid" and "OAI/A.lean:3:5" in v["reasons"][0]
          and "OAI/A.lean:3:5" in md and v["checks"]["export"] == "not-run", (rc, v))
    for what, kw in (("no list", {}), ("something else", {"refused_warnings": "none"}), ("a list of numbers", {"refused_warnings": [1]})):
        rc, v, md = verify(good, table, 701, "--line-report", report(), *build(**kw), *passed())
        check("judge: build.json has %s: an error, never a record" % what, rc == 2 and v["verdict"] == "error" and "does not say" in v["reasons"][0], (rc, v))
    rc, v, md = verify(good, table, 700, "--line-report", report(), *build(refused_warnings=[]), *passed())
    check("judge: build.json never helps", rc == 1 and v["verdict"] == "not-a-record", (rc, v))
    rc, v, md = verify(exports["other"][0], exports["other"][1], 60, *build(refused_warnings=["linter.ambiguousOpen: x"]), board="main")
    check("judge: the other boards do not look at it", "refused_warnings" not in v and v["verdict"] == "not-a-record", (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", report(), *passed(kernels=kernels[:2]))
    check("judge: the results of two of the three kernels are not enough", v["verdict"] != "record", (rc, v))
    rc, v, md = verify(good, table, 701)
    check("judge: no report: error, never a record", rc == 2 and v["verdict"] == "error" and "give --line-report" in v["reasons"][0], (rc, v))
    for n, word in ((700, "not strictly fewer"), (699, "not strictly fewer")):
        rc, v, md = verify(good, table, n, "--line-report", report(), *passed())
        check("judge: 700 lines against a record of %d" % n, rc == 1 and v["verdict"] == "not-a-record" and word in v["reasons"][0]
              and v["checks"]["export"] == "not-run", (rc, v))
    opened = ["--opened", "2026-12-28T12:00:00Z"]
    rc, v, md = verify(good, table, 703, "--line-report", report(), *opened, *passed())       # 995 * 703 / 1000 = 699.485
    check("judge: the minimum improvement holds on this board", rc == 1 and v["verdict"] == "not-a-record" and v["largest_record"] == 699
          and "0.5%" in md, (rc, v, md))
    rc, v, md = verify(good, table, 704, "--line-report", report(), *opened, *passed())
    check("judge: just enough", rc == 0 and v["largest_record"] == 700, (rc, v))
    rc, v, md = verify(good, table, "none", "--line-report", report(), *passed())
    check("judge: the first record of the board", rc == 0 and v["verdict"] == "record", (rc, v))
    bad = {"ok": False, "lines": 5, "violations": [dict(VIOLATION, word="`@evil`", file="](x)")], "counts": {"command": 1}}
    rc, v, md = verify(good, table, 701, "--line-report", report(**bad), *passed())
    check("judge: a broken rule: invalid at once, and harmless in the report", rc == 1 and v["verdict"] == "invalid" and v["checks"]["export"] == "not-run"
          and "breaks the rules of board lines (1 violation: command 1)" in v["reasons"][0] and "@evil" not in md and "](x)" not in md, (rc, v, md))
    rc, v, md = verify(good, table, 701, "--line-report", report(ok=False, lines=None, tokens=None, violations=[VIOLATION], counts={"command": 1}))
    check("judge: a broken rule without numbers: invalid", rc == 1 and v["verdict"] == "invalid" and v["score"] is None, (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", report(ok=False, lines=None, tokens=None, problem="a.lean is not a file that ..."))
    check("judge: a problem: invalid", rc == 1 and v["verdict"] == "invalid" and "is not a file" in v["reasons"][0], (rc, v))
    failed = report(ok=False, lines=None, tokens=None, error="the counter failed (exit status 3): 'OAI/A.lean takes more than 120 s'")
    rc, v, md = verify(good, table, 701, "--line-report", failed, *passed())
    check("judge: the counter failed or reached a limit: an error with the reason, and no score", rc == 2 and v["verdict"] == "error" and v["score"] is None
          and not v["valid"] and v["checks"]["export"] == "not-run" and "OAI/A.lean takes more than 120 s" in md, (rc, v, md))
    rc, v, md = verify(good, table, 701, "--line-report", report(names={"unnamed": 0, "files": {"FLT.lean": [T.THM]}}), *passed())
    check("judge: a declaration that the counter did not see is named, and the verdict stays", rc == 0 and v["names"]["examples"] == ["helper"]
          and "; 1 was not found there: `helper`." in md, (rc, v, md))
    small = config_with("small.json", lambda s: s.update(max_bytes_above_base=61))
    rc, v, md = verify(good, table, 701, "--line-report", report(), "--current-tokens", "9000", *passed(small), conf=small)
    check("judge: more canonical bytes above the base than the board permits: invalid", rc == 1 and v["verdict"] == "invalid" and v["checks"]["kernels"] == "not-run"
          and "more than 61 canonical bytes above the base, the limit of board lines" in v["reasons"][0], (rc, v))
    small = config_with("small.json", lambda s: s.update(max_bytes_above_base=62))
    rc, v, md = verify(good, table, 701, "--line-report", report(), "--current-tokens", "9000", *passed(small), conf=small)
    check("judge: as many as it permits", rc == 0 and v["main"]["score"] == 62, (rc, v))
    for what, change in (("of another board", {"board": "main"}), ("with a count of zero", {"lines": 0}), ("with a count that is true", {"lines": True}),
                         ("with a fraction", {"lines": 700.0}), ("that is ok without a count", {"lines": None}), ("that is ok without tokens", {"tokens": None}),
                         ("that is ok with a problem", {"problem": "x"}), ("that is ok with an error", {"error": "x"}),
                         ("with an error and a count", {"ok": False, "error": "x"}), ("with a count of the lines of code that is text", {"code_lines": "5"}), ("without violations", {"violations": None}), ("whose ok is a number", {"ok": 1})):
        rc, v, md = verify(good, table, 701, "--line-report", report(**change), *passed())
        check("judge: a report %s is refused, without a verdict" % what, rc == 2 and v is None, (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", put("no.json", "{"), *passed())
    check("judge: a report that is not JSON is refused", rc == 2 and v is None, (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", report(), "--tokens", "5", *passed())
    check("judge: --tokens does not go with a board ranked by lines", rc == 2 and v is None, (rc, v))
    rc, v, md = verify(exports["other"][0], exports["other"][1], 63, "--line-report", report(), board="main")
    check("judge: --line-report does not go with another board", rc == 2 and v is None and "ranked by lines" in md, (rc, v, md))

    # the side condition, which the configuration switches on
    both, free = CONFIG, config_with("free.json", lambda s: s.update(tokens_must_not_rise=False))
    check("the configuration asks that the tokens do not rise", SPEC["tokens_must_not_rise"] is True)
    for tokens, current, ok in ((9000, 9001, True), (9000, 9000, True), (9000, 8999, False)):
        rc, v, md = verify(good, table, 701, "--line-report", report(tokens=tokens), "--current-tokens", str(current), *passed(both), conf=both)
        check("tokens_must_not_rise: %d tokens against %d" % (tokens, current), v["verdict"] == ("record" if ok else "not-a-record") and v["current_tokens"] == current
              and "the current record has %s, and a new record must not have more" % format(current, ",") in md
              and (ok or "fewer lines and not more tokens" in v["reasons"][0]), (rc, v, md))
    same = put("same/config.json", RAW)            # another path, so that verify() adds nothing
    rc, v, md = verify(good, table, 701, "--line-report", report(), *passed(same), conf=same)
    check("tokens_must_not_rise: without --current-tokens there is no verdict", rc == 2 and v is None and "give --current-tokens" in md, (rc, v, md))
    rc, v, md = verify(good, table, "none", "--line-report", report(), *passed(both), conf=both)
    check("tokens_must_not_rise: the first record has none to compare with", rc == 0 and v["verdict"] == "record", (rc, v))
    rc, v, md = verify(good, table, 701, "--line-report", report(), "--current-tokens", "1", *passed(free), conf=free)
    check("without tokens_must_not_rise the tokens do not matter", rc == 0 and v["verdict"] == "record" and "current_tokens" not in v, (rc, v))

    # the two bases are never mixed up
    for board, current, (x, t), opts in (("lines", 701, exports["other"], ["--line-report", report()]), ("main", 100, exports["good"], []),
                                         ("lines", 701, (exports["other"][0], table), ["--line-report", report()])):
        rc, v, md = verify(x, t, current, *opts, board=board)
        check("judge: an export of the other base on board %s: invalid" % board, rc == 1 and v["verdict"] == "invalid"
              and "malformed" in v["reasons"][0], (rc, v))
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--board", "lines", "--export", good, "--base-table", table,
                        "--current-record", "701", "--current-tokens", "9000", "--out", os.path.join(TMP, "pinned"), "--line-report", report()], capture_output=True)
    v = json.load(open(os.path.join(TMP, "pinned", "verdict.json")))
    check("judge: the base table is the pinned one of the base of the board", v["verdict"] == "invalid"
          and "expected %s" % RAW["bases"][SPEC["base"]]["base_table"]["sha256"] in v["reasons"][0], v)
    return record


def test_refused_warnings():
    linters = SPEC["refused_warnings"]
    look = lambda text: build_export.refused_warnings(put("build.log", text), linters)
    note = "\nNote: This linter can be disabled with `set_option %s false`\n"
    first, bad = "warning: A.lean:1:2: unused" + note % "linter.unusedTactic", "warning: B.lean:3:4: two readings\ntext" + note % "linter.ambiguousOpen"
    check("the build log: a warning that the rules refuse, with its place", linters == ["linter.ambiguousOpen"]
          and look(first + bad + first) == ["linter.ambiguousOpen: B.lean:3:4: two readings"])
    check("the build log: other warnings, or none", look(first) == look("") == [])
    check("the build log: the list has an end", len(look(bad * 50)) == 20 and len(look("warning: " + "x" * 300000 + note % linters[0])[0]) < 250)
    check("only this board has such a rule", [b for b in RAW["boards"] if "refused_warnings" in RAW["boards"][b]] == ["lines"])


def test_limits():
    limits = lambda board, record: (run_kernels.kernel_seconds(RAW, board, record), build_export.build_seconds(RAW, board, record))
    check("the limits of the board, and the longer ones after the merge", limits("lines", False) == (1800, 1800) and limits("lines", True) == (3000, 3000))
    check("the other boards have the same limits for the kernels as before", {run_kernels.kernel_seconds(RAW, b, r) for b in ("main", "axioms", "tokens", "cost", None)
                                                                            for r in (False, True)} == {5400})


def test_record(v):
    v = dict(v, base_table=dict(v["base_table"], pinned=True), export=dict(v["export"], zst_bytes=9))
    stats = {"ok": True, "mode": "tree", "board": "lines", "proof_dir": "proof-lines", "errors": [],
             "stats": {"modules": 4, "lines": 1000, "code_lines": 800, "bytes": 5000, "tokens": 8990}}
    sub = {"submitter": "A. Person", "models": ["Model 1"], "summary": "Shorter."}

    def make(verdict):
        out = os.path.join(TMP, "record.json")
        if os.path.exists(out):
            os.remove(out)
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "make_record.py"), "--board", "lines", "--verdict", put("v.json", verdict), "--source-stats",
                            put("s.json", stats), "--submission", put("sub.json", sub), "--record", "3", "--entry", "50", "--date", "2026-12-29", "--commit", "a" * 40,
                            "--out", out], capture_output=True)
        return p.returncode, json.load(open(out)) if os.path.exists(out) else None, p.stderr.decode()

    rc, r, err = make(v)
    check("record: the count, the counter, and the tokens that the counter counted", rc == 0 and r["lines"] == {"lines": 700, "counter": SPEC["line_counter"]["name"]}
          and r["source"]["tokens"] == 9000 and r["source"]["dir"] == "proof-lines" and r["source"]["lines"] == 1000 and "cost" not in r and r["score"] == 62
          and [k["name"] for k in r["verification"]["kernels"]] == ["Lean kernel", "con-ron", "con-leche"], (rc, r, err))
    for what, change in (("no count", {"lines": None}), ("a count that is not the score", {"lines": 699}), ("no tokens", {"tokens": None}),
                         ("a verdict that is not a record", {"verdict": "not-a-record"})):
        rc, r, err = make(dict(v, **change))
        check("record: refuses " + what, rc == 1 and r is None, (rc, r, err))


def main():
    test_source_rules()
    test_check_source()
    test_answers()
    test_plausible()
    test_count()
    test_names()
    test_measure()
    test_refused_warnings()
    test_limits()
    test_record(test_judge())
    shutil.rmtree(TMP, ignore_errors=True)
    print()
    print("%d of %d checks FAILED: %s" % (len(FAILED), COUNT[0], FAILED) if FAILED else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
