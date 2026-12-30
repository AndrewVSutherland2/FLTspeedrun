#!/usr/bin/env python3
"""Tests of judge/lines/open/, which counts the lines of proofs that define syntax, for information: the patch, count.py and measure.py
with stand-ins for the compiled counter.  No Lean needed; the tests of the sandbox need bubblewrap and are left out where it does not
work.  The counter itself is tested by real_open_counter.py.

  python3 -I judge/tests/test_open_lines.py
"""
import argparse, contextlib, io, itertools, json, os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE); sys.path.insert(0, HERE)
import sandbox
import test_lines as T                      # its directory for the tests, its false toolchain, and its stand-in for the counter
from lines import measure as judged
from lines.open import measure

OPEN = os.path.join(JUDGE, "lines", "open")
check, put, TMP = T.check, T.put, T.TMP


def test_patch():
    with open(os.path.join(OPEN, "open.patch"), encoding="utf-8") as f:
        patch = f.read()
    top = os.path.join(TMP, "patched")
    source = os.path.join(JUDGE, "lines", "counter", "FltLines.lean")
    os.makedirs(top); shutil.copy(source, top)
    p = subprocess.run(["patch", "--quiet", "--fuzz=0", "FltLines.lean"], input=patch.encode(), cwd=top, capture_output=True)
    check("patch: it fits the counter of the judge exactly", p.returncode == 0 and os.listdir(top) == ["FltLines.lean"], (p.stdout + p.stderr).decode())
    with open(source, encoding="utf-8") as f, open(os.path.join(top, "FltLines.lean"), encoding="utf-8") as g:
        old, new = f.read(), g.read()
    # what decides the number of lines is the code of the judge: the layout, the score of a rendering, the formatter
    part = lambda text, start, end: text[text.index(start):text.index(end)]
    start, end = "/-! ## The canonical syntax tree -/", "/-! ## Rules on the syntax -/"
    changed = [(a, b) for a, b in itertools.zip_longest(part(old, start, end).split("\n"), part(new, start, end).split("\n")) if a != b]
    check("patch: one line of the canonical tree and the score is another one, for tokens such as ,*", len(changed) == 1 and ",*" in changed[0][1], changed)
    start = "/-! ## A formatter for all syntax that has none -/"
    check("patch: the formatter stays as it is", part(old, start, "structure Args where") == part(new, start, "/-- (open) A string literal that"))
    check("patch: what is new is marked", new.count("(open)") > 10 and "(open)" not in old, new.count("(open)"))
    with open(os.path.join(OPEN, "setup.sh"), encoding="utf-8") as f:
        setup = f.read()
    check("patch: setup.sh applies it without fuzz and names the counter", "patch --quiet --fuzz=0 FltLines.lean < " in setup and measure.NAME in setup)
    check("patch: the counter of the judge has another name", T.SPEC["line_counter"]["name"] != measure.NAME)


def test_count():
    """count.py with count_entry.py, and a program in the place of the counter that does what the files say."""
    top = os.path.join(TMP, "open-counter")
    for f, to in (("counter/rules.txt", "counter/rules.txt"), ("counter/kinds.txt", "counter/kinds.txt"), ("count_entry.py", "count_entry.py"), ("open/count.py", "count")):
        shutil.copy(os.path.join(JUDGE, "lines", f), put("open-counter/" + to, ""))
    stub = T.FLTLINES.replace(', "--text"}', "}").replace('"header": 1}', '"header": 1, "own": text.count("macro")}').replace('names = {"declared": [module + ".x"], "unnamed": 1}', "names = None")
    os.chmod(put("open-counter/counter/fltlines", stub), 0o755)
    n = [0]

    def count(files, *opts):
        n[0] += 1
        for f, text in files.items():
            put("oe%d/%s" % (n[0], f), text)
        tmp = os.path.join(TMP, "oe-tmp"); os.makedirs(tmp, exist_ok=True)
        p = subprocess.run([sys.executable, "-I", os.path.join(top, "count"), os.path.join(TMP, "oe%d" % n[0])] + list(opts), capture_output=True,
                           env={"PATH": os.environ["PATH"], "LEAN_PATH": "/lib", "TMPDIR": tmp})
        return p.returncode, json.loads(p.stdout) if p.stdout else None, p.stderr.decode() + " ".join(os.listdir(tmp))

    good = {"FLT.lean": "import Mathlib\nimport OAI.B\n", "OAI/B.lean": "import OAI.A\nmacro\n", "OAI/A.lean": "import Mathlib\nmacro\nmacro\n"}
    rc, r, err = count(good)
    check("count: the sums over the files, each counted after those it imports", (rc, r, err) == (0, {"lines": 2 + 2 + 3 + 3 * 6, "own": 3, "files": 3}, ""), (rc, r, err))
    with_a = lambda do: dict(good, **{"OAI/A.lean": "-- DO %s\n" % do})
    said = ["12: command macro (Lean.Parser.Command.macro)", "13: syntax error: unexpected token", "14: syntax error"]
    rc, r, err = count(with_a("r = dict(module=module, violations=%r, numViolations=3, all=%r, census={}); status = 1" % (said, said)))
    check("count: a file that cannot be read: no count, and that reason", (rc, r, err) == (3, None, "count: OAI.A:13: syntax error: unexpected token\n"), (rc, r, err))
    for what, do in (("ends with status 1", "status = 1"), ("dies", "os.kill(os.getpid(), 9)"), ("leaves no result", "os._exit(0)"),
                     ("prints a result", "print(json.dumps(r), flush=True); os._exit(0)"), ("leaves two results", "result(a['--result'] + '2', r)"),
                     ("reports on another file", "r['module'] = 'X'"), ("leaves out the score", "del r['score']"), ("leaves out its own commands", "del r['own']"),
                     ("gives a negative number of them", "r['own'] = -1"), ("gives a fraction", "r['own'] = 1.5"), ("gives a truth value", "r['own'] = True"),
                     ("gives a negative score", "r['score']['bys'] = -1"), ("gives more than that", "r['x'] = 1"), ("gives a list", "r = [1]"),
                     ("lists no reason", "r = dict(module=module, violations=[], numViolations=1); status = 1")):
        rc, r, err = count(with_a(do))
        check("count: a counter that %s: no count" % what, rc == 3 and r is None and err.startswith("count: OAI.A:"), (rc, r, err))
    rc, r, err = count(with_a("time.sleep(60)"), "--file-seconds", "1")
    check("count: the time limit for a file", (rc, r, err) == (3, None, "count: OAI.A: takes more than 1 s to count\n"), (rc, r, err))
    rc, r, err = count(dict(good, **{"OAI/A.lean": "import FLT\n"}))
    check("count: files that import each other", rc == 3 and r is None and "in a circle" in err, (rc, r, err))
    rc, r, err = count({"README": "x"})
    check("count: no Lean file", rc == 3 and r is None and "no Lean files" in err, (rc, r, err))
    rc, r, err = count(with_a("import resource; r['score']['lines'] = resource.getrlimit(resource.RLIMIT_NPROC)[1]"), "--processes", "50000")
    check("count: the limit on processes", rc == 0 and r["lines"] == 2 + 2 + 50000 + 3 * 6, (rc, r, err))


def test_answers():
    def outcome(raw):
        try:
            return measure.read_answer(raw if isinstance(raw, bytes) else raw.encode(), 3)
        except judged.NoCount as e:
            return str(e)
    answer = lambda **kw: json.dumps({**{"lines": 58749, "own": 409, "files": 3}, **kw})
    check("answer: two numbers", outcome(answer()) == (58749, 409) and outcome(answer(own=0)) == (58749, 0))
    for what, raw in (("nothing", ""), ("text", "7"), ("two objects", answer() + answer()), ("a list", "[%s]" % answer()), ("a key twice", answer()[:-1] + ', "own": 1}'),
                      ("a key too many", answer(x=1)), ("a key missing", '{"lines": 7, "files": 3}'), ("not UTF-8", b"\xff"), ("deep nesting", "[" * 200000),
                      ("0 lines", answer(lines=0)), ("a negative number", answer(own=-1)), ("too many lines", answer(lines=10 ** 7 + 1)), ("too many own commands", answer(own=10 ** 5 + 1)),
                      ("true", answer(own=True)), ("a fraction", answer(lines=7.0)), ("text as a number", answer(lines="7")), ("null", answer(lines=None)), ("NaN", answer(lines=float("nan"))),
                      ("another number of files", answer(files=2)), ("a number too long to read", '{"lines": %s, "own": 1, "files": 3}' % ("7" * 5000))):
        check("answer: %s is refused" % what, isinstance(outcome(raw), str), outcome(raw))


def test_measure():
    b = T.Bench()
    env = {"PATH": os.environ["PATH"], "HOME": TMP, "FLT_TOOLCHAIN_BUILD": os.path.join(TMP, "toolchain")}
    good = '{"lines": 7, "own": 2, "files": 2}'
    n = [0]

    def counter(stub):
        n[0] += 1
        d = os.path.dirname(put("open%d/count" % n[0], "#!/usr/bin/python3 -I\nimport json, os, sys\n" + stub))
        os.chmod(os.path.join(d, "count"), 0o755)
        return d, os.path.join(os.path.dirname(put("open%d.out/x" % n[0], "")), "result.json")

    def run(stub, tag="tokens-0043", proof=None, there=True):
        d, out = counter(stub)
        p = subprocess.run([sys.executable, "-I", os.path.join(OPEN, "measure.py"), "--tag", tag, "--proof", proof or b.good, "--base", os.path.join(TMP, "base"),
                            "--counter", d if there else TMP, "--out", out], capture_output=True, env=env)
        r = json.load(open(out)) if os.path.exists(out) else None
        return p.returncode, r, (p.stdout + p.stderr).decode("utf-8", "replace")

    def limited(stub, **limits):
        """The same in this process, with other limits."""
        d, out = counter(stub)
        old, os.environ["FLT_TOOLCHAIN_BUILD"] = os.environ.get("FLT_TOOLCHAIN_BUILD"), env["FLT_TOOLCHAIN_BUILD"]
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                return measure.measure(argparse.Namespace(tag="tokens-0043", proof=b.good, base=os.path.join(TMP, "base"), counter=d, out=out, work=None), dict(measure.SPEC, **limits))[:2]
        except judged.NoCount as e:
            return str(e)
        finally:
            os.environ.pop("FLT_TOOLCHAIN_BUILD") if old is None else os.environ.update(FLT_TOOLCHAIN_BUILD=old)

    for tag in ("", "tokens-43", "Tokens-0043", "tokens-0043\n", "../x-0043", "tokens-00430"):
        rc, r, text = run("", tag=tag)
        check("measure: %s is not a tag" % ascii(tag), rc == 2 and r is None and "--tag must be" in text, (rc, text))
    rc, r, text = run("", there=False)
    check("measure: no counter", rc == 2 and r is None and "no counter" in text, (rc, text))
    with contextlib.redirect_stdout(io.StringIO()):
        works = sandbox.self_test("bwrap") == 0
    if not works:
        print("SKIP  the sandbox does not work here, so the tests of the counter in it are left out")
        return
    rc, r, text = run("print(%r)" % good)
    check("measure: the result has the tag and two numbers", rc == 0 and r == {"tag": "tokens-0043", "lines": 7, "own": 2}, (rc, r, text))
    # run_counter of the judge sets up the sandbox, and test_lines.py tests it; this is what is special here
    rc, r, text = run("ok = sys.argv[1:] == ['/work', '--processes', '512', '--jobs', '4', '--file-seconds', '300'] and not [k for k in os.environ if 'TOKEN' in k]\n"
                      "try: open('/work/x', 'w')\nexcept OSError: pass\nelse: ok = False\nprint(%r if ok else 'no')" % good)
    check("measure: the counter gets the files read-only, its limits, and no token", rc == 0, (rc, text))
    rc, r, text = run("print(%r)" % good.replace('"files": 2', '"files": 1'))
    check("measure: a count of some of the files is none", rc == 1 and r is None and "counted 1 of 2 files" in text, (rc, text))
    rc, r, text = run("sys.stderr.reconfigure(encoding='utf-8'); print('count: OAI.A:3: syntax error ' + chr(0x3ba), file=sys.stderr); sys.exit(3)")
    check("measure: the reason of the counter is shown, in ASCII", rc == 1 and r is None and "OAI.A:3: syntax error" in text and text.isascii(), (rc, text))
    rc, r, text = run("print(%r)" % good, proof=T.tree("ow1", {"OAI/A.lean": "import Mathlib\n"})[1])
    check("measure: a proof without FLT.lean", rc == 1 and r is None and "FLT.lean is missing" in text, (rc, text))
    for what, stub in (("prints more than the limit", "sys.stdout.write(' ' * (3 << 20) + %r)" % good), ("ends with status 1 after an answer", "print(%r); sys.exit(1)" % good),
                       ("prints nothing", ""), ("prints two answers", "print(%r); print(%r)" % (good, good)), ("names another record", "print(%r)" % good.replace("}", ', "tag": "main-0000"}'))):
        rc, r, text = run(stub)
        check("measure: a counter that %s: no count" % what, rc == 1 and r is None and "no count" in text, (rc, r, text))
    rc, r, text = run("os.chdir('/tmp')\nfor _ in range(3000): os.mkdir('d'); os.chdir('d')\nprint(%r)" % good)
    left = [x for x in os.listdir(os.path.join(TMP, "open%d.out" % n[0])) if x.startswith("lines-")]
    check("measure: 3,000 nested directories are removed again", rc == 0 and r["lines"] == 7 and not left, (rc, r, left, text[-500:]))
    r = limited("import time; print(%r, flush=True); time.sleep(60)" % good, seconds=2)
    check("measure: the time limit", isinstance(r, str) and "ended with timeout" in r, r)
    r = limited("import time; x = b'x' * (300 << 20); print(%r, flush=True); time.sleep(60)" % good, memory_mb=100)
    check("measure: the memory limit", isinstance(r, str) and "ended with memory" in r, r)
    r = limited("print(%r)" % good)
    check("measure: the same without these limits", r == (7, 2), r)


def main():
    try:
        test_patch(); test_count(); test_answers(); test_measure()
    finally:
        shutil.rmtree(TMP, ignore_errors=True)
    if T.FAILED:
        print("%d of %d tests FAILED" % (len(T.FAILED), T.COUNT[0]))
        return 1
    print("all %d tests passed" % T.COUNT[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
