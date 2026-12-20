#!/usr/bin/env python3
"""Tests for check_source.py on small trees built in a temporary directory.  No Lean needed.

  python3 -I judge/tests/test_check_source.py
"""
import json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import check_source as cs

CFG = cs.load_config()
TMP = tempfile.mkdtemp(prefix="check-source-test-")
FAILED = []; COUNT = [0]


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:500] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


GOOD = {
    "proof/FLT.lean": "import OAI.A.B\nimport FLT.Sub\nimport Endgame\n\ntheorem fermatLastTheorem : True := trivial\n",
    "proof/OAI/A/B.lean": "module\n\npublic import Mathlib.NumberTheory.FLT.Basic\nmeta import Lean\nimport all Init.Data.Nat.Basic\n\n/-- doc -/\ndef x := 1\n",
    "proof/FLT/Sub.lean": "/- a comment before the header -/\n-- another\nimport Mathlib\n\ndef y := 2\n",
    "proof/Endgame.lean": "prelude\nimport Init\n",
    "submission.json": json.dumps({"submitter": "A. Person", "models": ["Model 1"], "summary": "Shortened a lemma."}),
}


def tree(changes=None, remove=()):
    """A fresh copy of the good tree with some files changed, added (bytes or str) or removed."""
    d = tempfile.mkdtemp(dir=TMP)
    files = dict(GOOD); files.update(changes or {})
    for name in cs.load_config()["build"]["project_files"]:
        files.setdefault("proof/" + name, open(os.path.join(JUDGE, "project", name), "rb").read())
    for rel, content in files.items():
        if rel in remove or content is None:
            continue
        p = os.path.join(d, *rel.split("/"))
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f:
            f.write(content if isinstance(content, bytes) else content.encode("utf-8"))
    return d


def run(d, *opts):
    out = os.path.join(d, "report.json")
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", d, "--json", out] + list(opts),
                       capture_output=True)
    return p.returncode, json.load(open(out)) if os.path.exists(out) else {"errors": [p.stderr.decode()]}


def bad(name, needle, changes=None, remove=(), prepare=None, opts=()):
    d = tree(changes, remove)
    if prepare:
        prepare(d)
    rc, r = run(d, *opts)
    check(name, rc == 1 and any(needle in e for e in r["errors"]), "wanted %r, got exit %d and %r" % (needle, rc, r["errors"][:4]))


def main():
    rc, r = run(tree())
    check("good tree", rc == 0 and r["ok"] and r["stats"]["modules"] == 4 and r["modules"] == ["Endgame", "FLT", "FLT.Sub", "OAI.A.B"], r)
    check("statistics of the good tree",
          r["stats"] == {"modules": 4, "lines": 20, "nonblank_lines": 16, "code_lines": 13,
                         "bytes": sum(len(GOOD[k].encode()) for k in GOOD if k.endswith(".lean")), "max_line_chars": 44}, r["stats"])
    check("submission is echoed", r["submission"]["submitter"] == "A. Person")

    # ---- line counting
    def count(text):
        return cs.count_lines(text)
    check("blank and comment-only lines are not code",
          count("def a := 1\n\n-- c\n  /- c -/  \n/-- doc\n  more -/\ndef b := 2 -- tail\n") == (7, 6, 2))
    check("nested block comments", count("/- a /- b -/ still comment\n x -/ def c := 1\n/- -/\n") == (3, 3, 1))
    check("comment markers inside strings are text", count('def s := "-- not a comment /-"\ndef t := 1\n') == (2, 2, 2))
    check("a string may span lines; its blank lines are not code",
          count('def s := "a\n\n  -- b\n/- c"\n-- real comment\n') == (5, 4, 3))
    check("escaped quote in a string", count('def s := "a\\" -- still string"\n-- c\n') == (2, 2, 1))
    check("character literals", count("def q := '\"' -- c\ndef r := '\\''\n-- \"\n") == (3, 3, 2))
    check("a prime after a name is not a character literal", count("def f' := g' -- c\n-- '\"'\n") == (2, 2, 1))
    check("raw strings", count('def s := r"a\\" -- c\ndef t := r#"x " -- y\n-- z"# -- c\n-- c\n') == (4, 4, 3))
    check("quoted names", count("def «a -- b» := 1\n-- c\n") == (2, 2, 1))
    check("no final newline still counts the last line", count("def a := 1") == (1, 1, 1))
    check("an unterminated comment does not hang", count("/- never closed\ncode?\n") == (2, 2, 0))

    # ---- import headers
    imp = cs.parse_imports
    check("plain imports", imp("import A.B\nimport C\n\ndef x := 1\nimport D\n") == ["Init", "A.B", "C"])
    check("module system", imp("module\n\nprelude\npublic import A\nmeta import B\npublic meta import C\nimport all D.E\n")
          == ["A", "B", "C", "D.E"])
    check("comments in the header", imp("/- x /- y -/ -/ -- z\nimport A -- c\n/- c -/ import B\n") == ["Init", "A", "B"])
    check("a doc comment ends the header", imp("import A\n/-- doc -/\nimport B\n") == ["Init", "A"])
    check("several imports on one line", imp("import A import B.C\n") == ["Init", "A", "B.C"])
    check("quoted module name", imp("import «A».«b c»\n") == ["Init", "A.b c"])
    check("no imports at all", imp("def x := 1\n") == ["Init"])
    for what, text in [("tab in the header", "import A\n\timport B\n"), ("unterminated comment", "/- import A\n"),
                       ("import without a name", "import\n")]:
        try:
            imp(text); ok = False
        except cs.HeaderError:
            ok = True
        check("header error: " + what, ok)
    lean = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean")
    if os.path.exists(lean):                       # compare with Lean's own reader where it is installed
        cases = ["import A.B\nimport C\n", "module\nprelude\npublic import A\nmeta import B\nimport all D.E\n",
                 "/- x /- y -/ -/ -- z\nimport A -- c\n/- c -/ import B\n", "import A\n/-- doc -/\nimport B\n",
                 "import A import B.C\ndef x := 1\n", "prelude\n", "def x := 1\n"]
        paths = []
        for k, text in enumerate(cases):
            p = os.path.join(TMP, "H%d.lean" % k)
            open(p, "w").write(text); paths.append(p)
        out = subprocess.run([lean, "--deps-json"] + paths, capture_output=True)
        try:
            theirs = [[i["module"] for i in x["result"]["imports"]] for x in json.loads(out.stdout)["imports"]]
            # Lean lists Init twice for files without prelude (once as a meta import)
            dedup = lambda l: [m for k, m in enumerate(l) if m not in l[:k]]
            check("import headers agree with lean --deps-json on %d files" % len(cases),
                  [dedup(t) for t in theirs] == [imp(c) for c in cases], (theirs, [imp(c) for c in cases]))
        except (ValueError, KeyError, TypeError) as e:
            check("lean --deps-json could be read", False, out.stderr.decode() + str(e))

    # ---- violations
    bad("a file that is not Lean", "not a permitted file", {"proof/README.md": "hello\n"})
    bad("a data file with another extension", "not a permitted file", {"proof/OAI/data.txt": "1\n"})
    bad("module outside the permitted names", "not a permitted file", {"proof/Other.lean": "def z := 1\n"})
    bad("a lakefile in Lean", "not a permitted file", {"proof/lakefile.lean": "import Lake\n"})
    bad("module named like a prefix", "not a permitted file", {"proof/OAI.lean": "def z := 1\n"})
    bad("file name with a dot", "not a permitted file", {"proof/OAI/A.B.lean": "def z := 1\n"})
    bad("file name with a space", "not a permitted file", {"proof/OAI/A B.lean": "def z := 1\n"})
    bad("non-ASCII file name", "not a permitted file", {"proof/OAI/B" + chr(0xe9) + ".lean": "def z := 1\n"})
    bad("hidden directory", "not permitted", {"proof/.hidden/X.lean": "def z := 1\n"})
    bad("build directory in a submitted tree", "not permitted", {"proof/.lake/build/x.olean": b"\0"})
    bad("changed lakefile", "lakefile.toml belongs to the judge", {"proof/lakefile.toml": "name = \"x\"\n"})
    bad("changed manifest", "lake-manifest.json belongs to the judge", {"proof/lake-manifest.json": "{}\n"})
    bad("changed toolchain", "lean-toolchain belongs to the judge", {"proof/lean-toolchain": "leanprover/lean4:v4.38.0\n"})
    bad("lakefile with one byte appended", "lakefile.toml belongs to the judge",
        {"proof/lakefile.toml": open(os.path.join(JUDGE, "project", "lakefile.toml"), "rb").read() + b"\n"})
    bad("missing manifest", "proof/lake-manifest.json is missing", remove=("proof/lake-manifest.json",))
    bad("missing entry module", "proof/FLT.lean is missing", remove=("proof/FLT.lean",))
    bad("line of 101 characters", "line of 101 characters", {"proof/Endgame.lean": "prelude\n-- " + "x" * 98 + "\n"})
    rc, r = run(tree({"proof/Endgame.lean": "prelude\n-- " + chr(0xe9) * 97 + "\n"}))
    check("100 characters that are more than 100 bytes are allowed", rc == 0 and r["stats"]["max_line_chars"] == 100, r["errors"])
    bad("carriage returns", "carriage return", {"proof/Endgame.lean": "prelude\r\nimport Init\r\n"})
    bad("no final newline", "does not end with a newline", {"proof/Endgame.lean": "prelude"})
    bad("empty file", "does not end with a newline", {"proof/Endgame.lean": ""})
    bad("invalid UTF-8", "not valid UTF-8", {"proof/Endgame.lean": b"prelude\n-- \xff\xfe\n"})
    bad("file over the size limit", "the limit is 1048576", {"proof/Endgame.lean": "prelude\n" + "-- pad\n" * 150000})
    bad("unused file", "proof/OAI/Unused.lean is not imported", {"proof/OAI/Unused.lean": "def z := 1\n"})
    bad("file imported only after the header", "proof/OAI/Late.lean is not imported",
        {"proof/OAI/Late.lean": "def z := 1\n", "proof/Endgame.lean": "prelude\ndef q := 1\nimport OAI.Late\n"})
    bad("import of a module that is neither base nor project", "imports Cache.Main",
        {"proof/Endgame.lean": "import Cache.Main\n"})
    bad("import of a missing project module", "imports OAI.Missing", {"proof/Endgame.lean": "import OAI.Missing\n"})
    bad("import of an executable's main module of the toolchain", "imports LeanChecker", {"proof/Endgame.lean": "import LeanChecker\n"})
    bad("names differing only in case", "differ only in letter case",
        {"proof/OAI/A/b.lean": "def z := 1\n", "proof/FLT.lean": GOOD["proof/FLT.lean"].replace("import Endgame", "import Endgame\nimport OAI.A.b")})

    def symlink(d):
        os.remove(os.path.join(d, "proof", "Endgame.lean"))
        os.symlink("/etc/passwd", os.path.join(d, "proof", "Endgame.lean"))
    bad("symbolic link in place of a file", "not a regular file", prepare=symlink)

    def linkdir(d):
        os.symlink("/etc", os.path.join(d, "proof", "OAI", "Etc"))
    bad("symbolic link to a directory", "not a regular file", prepare=linkdir)

    def fifo(d):
        os.mkfifo(os.path.join(d, "proof", "OAI", "pipe.lean"))
    bad("named pipe", "not a regular file", prepare=fifo)

    def many(d):
        for k in range(CFG["source_limits"]["max_files"] + 1):
            open(os.path.join(d, "proof", "OAI", "F%d.lean" % k), "w").write("def z := 1\n")
    bad("too many files", "the limit is %d" % CFG["source_limits"]["max_files"], prepare=many)

    d = tree({"proof/.lake/build/x.olean": b"\0"})
    rc, r = run(d, "--local")
    check("--local ignores proof/.lake", rc == 0, r["errors"])

    # ---- the second board: proof-axioms/, same rules
    check("the good tree is board main", run(tree())[1]["board"] == "main")
    d = tree(); os.rename(os.path.join(d, "proof"), os.path.join(d, "proof-axioms"))
    rc, r = run(d, "--proof-dir", "proof-axioms")
    check("proof-axioms: good tree", rc == 0 and r["board"] == "axioms" and r["stats"]["modules"] == 4, r)
    rc, r = run(d)
    check("proof-axioms only: the default directory proof/ is missing", rc == 1 and "proof/ is missing" in r["errors"][0], r)
    open(os.path.join(d, "proof-axioms", "Endgame.lean"), "w").write("prelude\n-- " + "x" * 98 + "\n")
    open(os.path.join(d, "proof-axioms", "notes.txt"), "w").write("x\n")
    rc, r = run(d, "--proof-dir", "proof-axioms")
    check("proof-axioms: violations are reported with that directory's name",
          rc == 1 and any("proof-axioms/Endgame.lean:2: line of 101" in e for e in r["errors"])
          and any("proof-axioms/notes.txt: not a permitted file" in e for e in r["errors"]), r)
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", d, "--proof-dir", "judge"], capture_output=True)
    check("any other directory name is refused", p.returncode == 2 and b"must be one of" in p.stderr)

    # ---- submission.json
    def sub(**kw):
        base = {"submitter": "A. Person", "models": ["Model 1"], "summary": "Shortened a lemma."}
        base.update(kw)
        return {"submission.json": json.dumps(base, ensure_ascii=False)}
    bad("submission.json missing", "submission.json is missing", remove=("submission.json",))
    bad("submission.json not JSON", "not valid JSON", {"submission.json": "{"})
    bad("submission.json with a duplicate key", "not valid JSON", {"submission.json": '{"submitter":"a","submitter":"b","models":[],"summary":"s"}'})
    bad("submission.json with an extra field", "exactly the fields", sub(email="x@example.org"))
    bad("submitter too long", "submitter has 81 characters", sub(submitter="x" * 81))
    bad("summary too long", "summary has 301 characters", sub(summary="x" * 301))
    bad("too many models", "at most 8", sub(models=["m"] * 9))
    bad("model too long", "models[0] has 61 characters", sub(models=["m" * 61]))
    bad("empty submitter", "submitter must be a non-empty string", sub(submitter=""))
    bad("model that is not a string", "models[0] must be a non-empty string", sub(models=[1]))
    bad("newline in the summary", "summary must be plain text", sub(summary="one\ntwo"))
    bad("control character", "submitter must be plain text", sub(submitter="a" + chr(7) + "b"))
    bad("bidirectional override", "submitter must be plain text", sub(submitter="a" + chr(0x202e) + "b"))
    bad("double space", "summary must be plain text", sub(summary="a  b"))
    rc, r = run(tree(sub(models=[], submitter="Ünïcödé Person 人", summary="x" * 300)))
    check("no models, non-ASCII name, summary of exactly 300 characters", rc == 0, r["errors"])

    # ---- git modes: --diff and --extract
    if shutil.which("git"):
        repo = tempfile.mkdtemp(dir=TMP)
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@example.org", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1")

        def g(*args):
            return subprocess.run(["git", "-C", repo] + list(args), capture_output=True, env=env, check=True).stdout.decode().strip()

        def commit(files, remove=(), links=()):
            for rel, content in files.items():
                p = os.path.join(repo, *rel.split("/")); os.makedirs(os.path.dirname(p), exist_ok=True)
                with open(p, "wb") as f:
                    f.write(content if isinstance(content, bytes) else content.encode())
            for rel in remove:
                os.remove(os.path.join(repo, *rel.split("/")))
            for rel, target in links:
                os.symlink(target, os.path.join(repo, *rel.split("/")))
            g("add", "-A"); g("commit", "-q", "-m", "x", "--allow-empty")
            return g("rev-parse", "HEAD")

        g("init", "-q")
        files = dict(GOOD)
        for name in CFG["build"]["project_files"]:
            files["proof/" + name] = open(os.path.join(JUDGE, "project", name), "rb").read()
        files["README.md"] = "readme\n"; files["judge/x.py"] = "print(1)\n"
        for rel in list(files):                   # the second board starts as a copy of the first
            if rel.startswith("proof/"):
                files["proof-axioms/" + rel[6:]] = files[rel]
        base = commit(files)

        def diff(head):
            out = os.path.join(TMP, "diff.json")
            p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--json", out,
                                "--diff", base, head], capture_output=True)
            return p.returncode, json.load(open(out))

        h = commit({"proof/OAI/A/B.lean": "def x := 2\n", "proof/OAI/New.lean": "def n := 1\n", "submission.json": "{}"},
                   remove=("proof/Endgame.lean",))
        rc, r = diff(h)
        check("diff: changes to permitted paths only", rc == 0 and r["boards"] == ["main"]
              and r["changed"] == ["proof/Endgame.lean", "proof/OAI/A/B.lean", "proof/OAI/New.lean", "submission.json"], r)
        g("reset", "-q", "--hard", base)
        h = commit({"proof-axioms/OAI/A/B.lean": "def x := 3\n", "submission.json": "{}"})
        rc, r = diff(h)
        check("diff: a change under proof-axioms/ is board axioms", rc == 0 and r["boards"] == ["axioms"], r)
        g("reset", "-q", "--hard", base)
        h = commit({"proof-axioms/OAI/A/B.lean": "def x := 3\n", "proof/OAI/A/B.lean": "def x := 3\n", "submission.json": "{}"})
        rc, r = diff(h)
        check("diff: changes under both directories are reported as both boards", rc == 0 and r["boards"] == ["axioms", "main"], r)
        g("reset", "-q", "--hard", base)
        h = commit({"proof/OAI/A/B.lean": "def x := 4\n"})
        rc, r = diff(h)
        check("diff: a proof change that leaves submission.json unchanged is refused",
              rc == 1 and r["boards"] == ["main"] and any("submission.json: not changed" in e for e in r["errors"]), r)
        g("reset", "-q", "--hard", base)
        h = commit({"submission.json": "{}"})
        rc, r = diff(h)
        check("diff: submission.json alone changes no board", rc == 0 and r["boards"] == [], r)
        g("reset", "-q", "--hard", base)
        for what, files, needle in [("the lakefile", {"proof/lakefile.toml": "x\n"}, "proof/lakefile.toml"),
                                    ("a file of the judge", {"judge/x.py": "print(2)\n"}, "judge/x.py"),
                                    ("a workflow", {".github/workflows/x.yml": "on: push\n"}, ".github/workflows/x.yml"),
                                    ("the README", {"README.md": "changed\n"}, "README.md"),
                                    ("a non-Lean file under proof/", {"proof/OAI/x.txt": "1\n"}, "proof/OAI/x.txt"),
                                    ("the lakefile of the second board", {"proof-axioms/lakefile.toml": "x\n"}, "proof-axioms/lakefile.toml"),
                                    ("a third proof directory", {"proof-other/FLT.lean": "1\n"}, "proof-other/FLT.lean"),
                                    ("a path with markup in its name", {"proof/<img src=x>.lean": "1\n"}, "may not touch")]:
            h = commit(files)
            rc, r = diff(h)
            check("diff: touching %s is refused" % what, rc == 1 and any(needle in e for e in r["errors"]), r)
            g("reset", "-q", "--hard", base)
        h = commit({}, remove=("proof/Endgame.lean",), links=[("proof/Endgame.lean", "/etc/passwd")])
        rc, r = diff(h)
        check("diff: a symbolic link at a permitted path is refused", rc == 1 and any("mode 120000" in e for e in r["errors"]), r)
        g("reset", "-q", "--hard", base)
        dest = os.path.join(TMP, "extracted")
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--extract", base, dest],
                           capture_output=True)
        rc2, r2 = run(dest)
        check("extract: the tree written from git objects passes the tree check, and nothing else is written",
              p.returncode == 0 and rc2 == 0 and sorted(os.listdir(dest)) == ["proof", "report.json", "submission.json"], (p.stdout, r2))
        dest = os.path.join(TMP, "extracted-axioms")
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--proof-dir", "proof-axioms",
                            "--extract", base, dest], capture_output=True)
        rc2, r2 = run(dest, "--proof-dir", "proof-axioms")
        check("extract --proof-dir proof-axioms writes only that directory and submission.json",
              p.returncode == 0 and rc2 == 0 and sorted(os.listdir(dest)) == ["proof-axioms", "report.json", "submission.json"], (p.stdout, r2))

    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    shutil.rmtree(TMP, ignore_errors=True)
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
