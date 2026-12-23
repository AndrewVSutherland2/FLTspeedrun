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


def with_dir(opts):
    """The options, with --proof-dir proof unless they name a directory or are a diff (the
    directory must always be named: no board is the default)."""
    opts = list(opts)
    return opts if "--proof-dir" in opts or "--diff" in opts else ["--proof-dir", "proof"] + opts


def run(d, *opts):
    out = os.path.join(d, "report.json")
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", d, "--json", out] + with_dir(opts),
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
    import flttokens
    tokens = sum(flttokens.count_text(GOOD[k])[0] for k in GOOD if k.endswith(".lean"))
    check("statistics of the good tree, with its source tokens",
          r["stats"] == {"modules": 4, "lines": 20, "nonblank_lines": 16, "code_lines": 13,
                         "bytes": sum(len(GOOD[k].encode()) for k in GOOD if k.endswith(".lean")), "max_line_chars": 44,
                         "tokens": tokens} and tokens > 0 and "token_rules" not in r, r["stats"])
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", tree()], capture_output=True)
    check("the proof directory must be named: no board is the default", p.returncode == 2 and b"--proof-dir must be one of" in p.stderr,
          p.stderr)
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

    # ---- the third board: proof-tokens/, the same rules and those of judge/flttokens.py check
    def tokens_tree(changes=None):
        d = tree(changes)
        os.rename(os.path.join(d, "proof"), os.path.join(d, "proof-tokens"))
        return d
    clean = {"proof/OAI/A/B.lean": "module\n\npublic import Mathlib.NumberTheory.FLT.Basic\nimport all Init.Data.Nat.Basic\n\n"
                                   "/-- doc -/\ndef x := 1\n"}
    rc, r = run(tokens_tree(clean), "--proof-dir", "proof-tokens")
    check("proof-tokens: good tree; the rules of the board pass and the tokens are counted",
          rc == 0 and r["board"] == "tokens" and r["token_rules"] == {"ok": True, "counts": {}} and r["stats"]["tokens"] > 0, r)
    aesop = dict(clean, **{"proof/FLT/Sub.lean": "import Mathlib\n\ntheorem y : True := by\n  aesop\n",
                           "proof/OAI/A/B.lean": GOOD["proof/OAI/A/B.lean"]})
    rc, r = run(tokens_tree(aesop), "--proof-dir", "proof-tokens")
    check("proof-tokens: each violation of the rules of the board, with directory, file, line and word",
          rc == 1 and "proof-tokens/FLT/Sub.lean:4: aesop: a word of the base that record 8 does not use "
          "(judge/tokens/allowed_words.txt) (rule vocabulary of the board)" in r["errors"]
          and "proof-tokens/OAI/A/B.lean:4: meta: a word of the base that record 8 does not use "
          "(judge/tokens/allowed_words.txt) (rule vocabulary of the board)"
          in r["errors"] and r["token_rules"] == {"ok": False, "counts": {"vocabulary": 2}}, r)
    rc, r = run(tree(aesop))
    check("proof/ (board main): the same files pass, the rules of the board tokens are not applied",
          rc == 0 and "token_rules" not in r and r["stats"]["tokens"] > 0, r)
    rc, r = run(tokens_tree(dict(clean, **{"proof/FLT/Sub.lean": "import Mathlib\n\ntheorem y : True := by\n  first "
                                           + " | ".join(["hint"] * 5) + "\n"})), "--proof-dir", "proof-tokens")
    check("proof-tokens: a restricted word beyond its limit",
          rc == 1 and any("proof-tokens/FLT/Sub.lean:4: hint: occurs 5 times in the proof; at most 4" in e for e in r["errors"]), r)
    import flttokens
    path = sorted(flttokens.rules().frozen)[0]
    rc, r = run(tokens_tree(dict(clean, **{"proof/" + path: "theorem z : True := trivial\n",
                                           "proof/FLT.lean": GOOD["proof/FLT.lean"] + "import " + path[:-5].replace("/", ".") + "\n"})),
                "--proof-dir", "proof-tokens")
    check("proof-tokens: a frozen file with other contents",
          rc == 1 and any("proof-tokens/%s:1: %s: a frozen file must be byte for byte as in record 8" % (path, path) in e
                          for e in r["errors"]), r)
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", d, "--proof-dir", "judge"], capture_output=True)
    check("any other directory name is refused", p.returncode == 2 and b"must be one of" in p.stderr)

    # ---- the metadata file, under the name --extract gives it (submission.json)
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

    # ---- the metadata file of a working copy: --metadata submissions/NAME.json
    META = json.dumps({"submitter": "A. Person", "models": ["Model 1"], "summary": "Shortened a lemma."})
    mine = "submissions/a-person.json"
    rc, r = run(tree({mine: META}, remove=("submission.json",)), "--metadata", mine)
    check("--metadata names the metadata file of a working copy", rc == 0 and r["submission"]["submitter"] == "A. Person", r)
    bad("a working copy without --metadata", "name your file: --metadata submissions/LOGIN.json", {mine: META}, remove=("submission.json",))
    bad("--metadata: the file is missing", mine + " is missing", opts=("--metadata", mine))
    bad("--metadata: not JSON", mine + " is not valid JSON", {mine: "{"}, opts=("--metadata", mine))
    bad("--metadata: an extra field", mine + " must have exactly the fields", {mine: META[:-1] + ', "email": "x"}'}, opts=("--metadata", mine))
    bad("--metadata: summary too long", mine + ": summary has 301 characters",
        {mine: json.dumps({"submitter": "a", "models": [], "summary": "x" * 301})}, opts=("--metadata", mine))
    bad("--metadata: too many models", mine + ": models must be a list of at most 8",
        {mine: json.dumps({"submitter": "a", "models": ["m"] * 9, "summary": "s"})}, opts=("--metadata", mine))
    bad("--metadata: a file of more than 65536 bytes", mine + " is not a regular file of at most 65536 bytes",
        {mine: META + " " * 65536}, opts=("--metadata", mine))

    def linked(d):
        os.makedirs(os.path.join(d, "submissions"))
        os.symlink("../submission.json", os.path.join(d, "submissions", "a-person.json"))
    bad("--metadata: a symbolic link", mine + " is not a regular file", prepare=linked, opts=("--metadata", mine))
    rc, r = run(tree(remove=("submission.json",)), "--metadata", "none")
    check("--metadata none checks the proof directory alone", rc == 0 and r["submission"] is None and r["stats"]["modules"] == 4, r)
    for what, value in [("a path outside submissions/", "../submission.json"), ("a path that climbs out", "submissions/../x.json"),
                        ("a subdirectory", "submissions/a/b.json"), ("a hidden file", "submissions/.a.json"),
                        ("another extension", "submissions/a.txt"), ("an absolute path", "/etc/passwd"),
                        ("the shared file by name", "submission.json"), ("a commit id", "0" * 40), ("nothing", "")]:
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", tree(), "--proof-dir", "proof",
                            "--metadata", value], capture_output=True)
        check("--metadata refuses %s" % what, p.returncode == 2 and b"submissions/LOGIN.json or submissions/LOGIN.TAG.json" in p.stderr,
              p.stderr)
    tagged = "submissions/a-person.t_1.json"
    rc, r = run(tree({tagged: META}, remove=("submission.json",)), "--metadata", tagged)
    check("--metadata names a tagged metadata file of a working copy", rc == 0 and r["submission"]["submitter"] == "A. Person", r)
    for value in ("submissions/a-person.a.b.json", "submissions/a-person.json.json", "submissions/a-person..json"):
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", tree({value: META}),
                            "--proof-dir", "proof", "--metadata", value], capture_output=True)
        check("--metadata refuses the name %s" % value, p.returncode == 2 and b"submissions/LOGIN.TAG.json" in p.stderr, p.stderr)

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

        def source(*opts, out=None):
            out = out or os.path.join(TMP, "git-report.json")
            if os.path.exists(out):
                os.remove(out)
            p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--json", out]
                               + with_dir(opts), capture_output=True)
            return p.returncode, json.load(open(out)) if os.path.exists(out) else {"errors": [p.stderr.decode()]}

        def said(r, needle):
            return any(needle in e for e in r["errors"])

        g("init", "-q")
        files = {k: v for k, v in GOOD.items() if k != "submission.json"}
        for name in CFG["build"]["project_files"]:
            files["proof/" + name] = open(os.path.join(JUDGE, "project", name), "rb").read()
        files["README.md"] = "readme\n"; files["judge/x.py"] = "print(1)\n"
        for rel in list(files):                   # the second board starts as a copy of the first
            if rel.startswith("proof/"):
                files["proof-axioms/" + rel[6:]] = files[rel]
        FIRST = json.dumps({"submitter": "First Person", "models": [], "summary": "The record so far."})
        # the layout of the first records: one shared file at the top
        old = commit(dict(files, **{"submission.json": FIRST}))
        # the layout since: one file per submission
        base = commit({"submissions/first.json": FIRST}, remove=("submission.json",))

        def diff(head, since=None):
            return source("--diff", since or base, head)

        def fresh(since=None):
            g("reset", "-q", "--hard", since or base); g("clean", "-q", "-f", "-d")

        A = "submissions/a-person.json"
        LEAN = {"proof/OAI/A/B.lean": "def x := 2\n"}
        h = commit(dict(LEAN, **{"proof/OAI/New.lean": "def n := 1\n", A: META}), remove=("proof/Endgame.lean",))
        rc, r = diff(h)
        check("diff: Lean files and a new metadata file", rc == 0 and r["boards"] == ["main"] and r["metadata"] == A
              and r["changed"] == ["proof/Endgame.lean", "proof/OAI/A/B.lean", "proof/OAI/New.lean", A], r)
        fresh()
        h = commit(dict(LEAN, **{"submissions/first.json": META}))
        rc, r = diff(h)
        check("diff: a metadata file that exists already may be modified", rc == 0 and r["metadata"] == "submissions/first.json", r)
        fresh()
        h = commit({"proof-axioms/OAI/A/B.lean": "def x := 3\n", A: META})
        rc, r = diff(h)
        check("diff: a change under proof-axioms/ is board axioms", rc == 0 and r["boards"] == ["axioms"], r)
        fresh()
        h = commit({"proof-axioms/OAI/A/B.lean": "def x := 3\n", "proof/OAI/A/B.lean": "def x := 3\n", A: META})
        rc, r = diff(h)
        check("diff: changes under both directories are reported as both boards", rc == 0 and r["boards"] == ["axioms", "main"], r)
        fresh()
        h = commit(LEAN)
        rc, r = diff(h)
        check("diff: a proof change without a metadata file is refused",
              rc == 1 and r["boards"] == ["main"] and r["metadata"] is None and said(r, "no file under submissions/ is added or changed"), r)
        fresh()
        h = commit({A: META})
        rc, r = diff(h)
        check("diff: a metadata file alone changes no board", rc == 0 and r["boards"] == [] and r["metadata"] == A, r)
        fresh()
        long_name = "submissions/" + "n" * 64 + ".json"
        h = commit(dict(LEAN, **{long_name: META}))
        rc, r = diff(h)
        check("diff: a NAME of 64 characters is accepted", rc == 0 and r["metadata"] == long_name, r)
        fresh()
        h = commit(dict(LEAN, **{"submissions/A.b_c-9.json": META}))
        rc, r = diff(h)
        check("diff: a tag, and underscores and dashes in it, are accepted", rc == 0 and r["metadata"] == "submissions/A.b_c-9.json", r)
        fresh()
        for what, more, needle in [
                ("two new metadata files", {A: META, "submissions/b.json": META}, "exactly one file under submissions/"),
                ("a new metadata file and a modified one", {A: META, "submissions/first.json": META}, "exactly one file under submissions/"),
                ("a NAME that starts with a dot", {"submissions/.a.json": META}, "submissions/.a.json: not a permitted name"),
                ("a NAME that starts with a dash", {"submissions/-a.json": META}, "not a permitted name"),
                ("a subdirectory of submissions/", {"submissions/a/b.json": META}, "submissions/a/b.json: not a permitted name"),
                ("a NAME of 65 characters", {"submissions/" + "n" * 65 + ".json": META}, "not a permitted name"),
                ("a NAME that is not ASCII", {"submissions/" + chr(0xe9) + ".json": META}, "not a permitted name"),
                ("a NAME with a space", {"submissions/a b.json": META}, "not a permitted name"),
                ("a line break after the name", {"submissions/a.json\n": META}, "not a permitted name"),
                ("a line break in the name", {"submissions/a\nb.json": META}, "not a permitted name"),
                ("markup in the name", {"submissions/<img src=x>.json": META}, "not a permitted name"),
                ("an empty NAME", {"submissions/.json": META}, "not a permitted name"),
                ("another extension", {"submissions/a.txt": META}, "submissions/a.txt: not a permitted name"),
                ("the extension in capitals", {"submissions/a.JSON": META}, "not a permitted name"),
                ("no extension", {"submissions/a": META}, "not a permitted name"),
                ("a second extension", {"submissions/a.json.bak": META}, "not a permitted name"),
                ("a good file and one with a bad name", {A: META, "submissions/notes.md": "x\n"}, "submissions/notes.md: not a permitted name"),
                ("a NAME that differs from another only in case", {"submissions/First.json": META}, "differ only in letter case"),
                ("a file whose name only starts like the directory", {"submissionsX": META}, "submissionsX: a submission may not touch this path"),
                ("submission.json at the top", {"submission.json": META}, "Put the metadata in submissions/YOUR-GITHUB-LOGIN.json"),
                ("submission.json at the top next to a good file", {A: META, "submission.json": META}, "submission.json: no longer used")]:
            h = commit(dict(LEAN, **more))
            rc, r = diff(h)
            check("diff: %s is refused" % what, rc == 1 and said(r, needle), r)
            check("diff: %s: every message is one line of printable ASCII" % what,
                  all(c.isascii() and c.isprintable() for e in r["errors"] for c in e), r["errors"])
            fresh()
        h = commit(dict(LEAN, **{A: META}), remove=("submissions/first.json",))
        rc, r = diff(h)
        check("diff: deleting a metadata file is refused", rc == 1 and r["metadata"] is None
              and said(r, "submissions/first.json: a submission may not delete or rename"), r)
        fresh()
        g("mv", "submissions/first.json", A)
        h = commit(LEAN)
        rc, r = diff(h)
        check("diff: renaming a metadata file is refused", rc == 1 and r["metadata"] is None
              and said(r, "submissions/first.json: a submission may not delete or rename"), r)
        fresh()
        h = commit(LEAN, links=[(A, "first.json")])
        rc, r = diff(h)
        check("diff: a symbolic link as the metadata file is refused", rc == 1 and r["metadata"] is None
              and said(r, A + ": not a regular file (mode 120000)"), r)
        fresh()
        # pull requests that started before submissions/ existed (merge base in the old layout)
        fresh(old)
        h = commit(dict(LEAN, **{"submission.json": META}))
        rc, r = diff(h, old)
        check("diff: changing submission.json at the top is refused, and the message says where the metadata goes",
              rc == 1 and r["metadata"] is None and said(r, "Put the metadata in submissions/YOUR-GITHUB-LOGIN.json")
              and not said(r, "no file under submissions/"), r)
        fresh(old)
        h = commit(dict(LEAN, **{A: META}), remove=("submission.json",))
        rc, r = diff(h, old)
        check("diff: removing submission.json at the top is refused", rc == 1 and said(r, "submission.json: a submission may not touch this path"), r)
        fresh(old)
        h = commit(dict(LEAN, **{A: META}))
        rc, r = diff(h, old)
        check("diff: an old branch that leaves submission.json alone and adds its own file passes", rc == 0 and r["metadata"] == A, r)
        fresh()
        for what, files, needle in [("the lakefile", {"proof/lakefile.toml": "x\n"}, "proof/lakefile.toml"),
                                    ("a file of the judge", {"judge/x.py": "print(2)\n"}, "judge/x.py"),
                                    ("a workflow", {".github/workflows/x.yml": "on: push\n"}, ".github/workflows/x.yml"),
                                    ("the README", {"README.md": "changed\n"}, "README.md"),
                                    ("a non-Lean file under proof/", {"proof/OAI/x.txt": "1\n"}, "proof/OAI/x.txt"),
                                    ("the lakefile of the second board", {"proof-axioms/lakefile.toml": "x\n"}, "proof-axioms/lakefile.toml"),
                                    ("a third proof directory", {"proof-other/FLT.lean": "1\n"}, "proof-other/FLT.lean"),
                                    ("a path with markup in its name", {"proof/<img src=x>.lean": "1\n"}, "may not touch")]:
            h = commit(dict(files, **{A: META}))
            rc, r = diff(h)
            check("diff: touching %s is refused" % what, rc == 1 and any(needle in e for e in r["errors"]), r)
            fresh()
        h = commit({A: META}, remove=("proof/Endgame.lean",), links=[("proof/Endgame.lean", "/etc/passwd")])
        rc, r = diff(h)
        check("diff: a symbolic link at a permitted path is refused", rc == 1 and any("mode 120000" in e for e in r["errors"]), r)
        fresh()
        p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--diff", base, base,
                            "--metadata", "none"], capture_output=True)
        check("diff: --metadata is not an option of --diff", p.returncode == 2, p.stderr)

        # ---- --metadata-name LOGIN: the gate names the GitHub login of the author of the pull request
        def by(login, head, since=None):
            return source("--diff", since or base, head, "--metadata-name=" + login)

        h = commit(dict(LEAN, **{A: META}))
        rc, r = by("a-person", h)
        check("diff --metadata-name: the file named after the author passes", rc == 0 and r["metadata"] == A, r)
        rc, r = by("A-Person", h)
        check("diff --metadata-name: the login in other letter case passes", rc == 0 and r["metadata"] == A, r)
        rc, r = by("someone", h)
        check("diff --metadata-name: a file named after somebody else is refused, and the message says which file",
              rc == 1 and r["metadata"] is None
              and said(r, "the metadata file of this pull request must be submissions/someone.json") and said(r, "not " + A), r)
        rc, r = diff(h)
        check("diff without --metadata-name: any permitted name passes, as before (record side, local use)",
              rc == 0 and r["metadata"] == A and r["errors"] == [], r)
        fresh()
        h = commit(dict(LEAN, **{"submissions/A-PERSON.json": META}))
        rc, r = by("a-person", h)
        check("diff --metadata-name: a file in other letter case than the login passes",
              rc == 0 and r["metadata"] == "submissions/A-PERSON.json", r)
        fresh()
        h = commit(dict(LEAN, **{"submissions/first.json": META}))
        rc, r = by("a-person", h)
        check("diff --metadata-name: modifying the file of another contestant is refused", rc == 1 and r["metadata"] is None
              and said(r, "must be submissions/a-person.json or submissions/a-person.TAG.json (named after the GitHub login of "
                          "its author), not submissions/first.json"), r)
        rc, r = by("FIRST", h)
        check("diff --metadata-name: a contestant who submitted before updates their own file",
              rc == 0 and r["metadata"] == "submissions/first.json", r)
        rc, r = diff(h)
        check("diff without --metadata-name: modifying any existing file passes, as before", rc == 0, r)
        fresh()
        h = commit(dict(LEAN, **{A: META}))
        rc, r = by("First", h)
        check("diff --metadata-name: the file required is the existing one of that login, in its own letter case",
              rc == 1 and said(r, "must be submissions/first.json or submissions/first.TAG.json (named after the GitHub login "
                               "of its author), not " + A), r)
        fresh()
        h = commit({"submissions/first.json": META})
        rc, r = by("a-person", h)
        check("diff --metadata-name: changing the file of another contestant and nothing else is refused too",
              rc == 1 and r["boards"] == [] and said(r, "must be submissions/a-person.json"), r)
        fresh()
        h = commit(LEAN)
        rc, r = by("a-person", h)
        check("diff --metadata-name: without a metadata file, the message names the file required",
              rc == 1 and said(r, "no file under submissions/ is added or changed; this pull request must add or update "
                                  "submissions/a-person.json"), r)
        fresh(old)
        h = commit(dict(LEAN, **{"submission.json": META}))
        rc, r = by("a-person", h, old)
        check("diff --metadata-name: changing submission.json at the top is refused, and the message names the file required",
              rc == 1 and said(r, "submission.json: no longer used") and said(r, "Put the metadata in submissions/a-person.json"), r)
        fresh()
        h = commit(dict(LEAN, **{A: META}))
        for login in ("dependabot[bot]", "", "-a", ".a", "a.b", "a/b", "../a", "a person", "n" * 65, "a\nb", "a" + chr(0xe9)):
            rc, r = by(login, h)
            check("diff --metadata-name: the login %r cannot be a LOGIN and is refused" % login,
                  rc == 1 and r["metadata"] is None and said(r, "cannot be the LOGIN of submissions/LOGIN.json, so this pull request "
                                                                 "cannot be a submission"), r)
            check("diff --metadata-name: the login %r: every message is one line of printable ASCII" % login,
                  all(c.isascii() and c.isprintable() for e in r["errors"] for c in e), r["errors"])
        # ---- tagged names: submissions/LOGIN.json or submissions/LOGIN.TAG.json, the author here being "bob"
        fresh()
        META2 = json.dumps({"submitter": "Bob", "models": [], "summary": "Another change."})
        bob = commit({"submissions/bob.json": META, "submissions/bob.a.json": META, "submissions/bobby.json": META})
        T32 = "t" * 32

        def as_author(files, login="bob", since=None, remove=(), renames=()):
            """A pull request from since (by default the commit bob) that changes a Lean file and the given files."""
            fresh(since or bob)
            for old_path, new_path in renames:
                g("mv", old_path, new_path)
            return by(login, commit(dict(LEAN, **files), remove=remove), since or bob)

        for what, files, login, since, want in [
                ("adding LOGIN.json", {"submissions/bob.json": META}, "bob", base, "submissions/bob.json"),
                ("changing LOGIN.json", {"submissions/bob.json": META2}, "bob", None, "submissions/bob.json"),
                ("adding LOGIN.TAG.json when LOGIN.json exists", {"submissions/bob.axioms.json": META}, "bob", None,
                 "submissions/bob.axioms.json"),
                ("adding LOGIN.TAG.json as the first file of a login", {"submissions/bob.2.json": META}, "bob", base,
                 "submissions/bob.2.json"),
                ("changing LOGIN.TAG.json", {"submissions/bob.a.json": META2}, "bob", None, "submissions/bob.a.json"),
                ("a tag of 1 character", {"submissions/bob.x.json": META}, "bob", None, "submissions/bob.x.json"),
                ("a tag of 32 characters", {"submissions/bob.%s.json" % T32: META}, "bob", None, "submissions/bob.%s.json" % T32),
                ("a tag of a hyphen and an underscore", {"submissions/bob.-_.json": META}, "bob", None, "submissions/bob.-_.json"),
                ("a tag that only begins with json", {"submissions/bob.jsonx.json": META}, "bob", None, "submissions/bob.jsonx.json"),
                ("a login with a hyphen and a tag with one", {"submissions/a-person.t-1.json": META}, "a-person", base,
                 "submissions/a-person.t-1.json"),
                ("a login in other letter case than the file name", {"submissions/bob.b.json": META}, "BoB", None,
                 "submissions/bob.b.json"),
                ("a file name in other letter case than the login", {"submissions/BOB.b.json": META}, "bob", None,
                 "submissions/BOB.b.json"),
                ("changing LOGIN.TAG.json, the login in other letter case", {"submissions/bob.a.json": META2}, "Bob", None,
                 "submissions/bob.a.json"),
                ("LOGIN.TAG of exactly 64 characters", {"submissions/%s.%s.json" % ("n" * 31, T32): META}, "n" * 31, base,
                 "submissions/%s.%s.json" % ("n" * 31, T32))]:
            rc, r = as_author(files, login, since)
            check("tagged names: %s is accepted" % what, rc == 0 and r["metadata"] == want and r["errors"] == [], r)
        NOT_OWN = "must be submissions/bob.json or submissions/bob.TAG.json (named after the GitHub login of its author), not "
        BAD = "not a permitted name; the metadata file of a submission is submissions/LOGIN.json or submissions/LOGIN.TAG.json"
        ONE = "a submission adds or changes exactly one file under submissions/"
        GONE = "a submission may not delete or rename a file under submissions/"
        CASE = "differ only in letter case"
        for what, files, needle, more in [
                # another login that begins or ends with the author's login, or is a part of it
                ("changing bobby.json", {"submissions/bobby.json": META2}, NOT_OWN + "submissions/bobby.json", {}),
                ("adding bobby.t.json", {"submissions/bobby.t.json": META}, NOT_OWN + "submissions/bobby.t.json", {}),
                ("adding bob-x.json", {"submissions/bob-x.json": META}, NOT_OWN + "submissions/bob-x.json", {}),
                ("adding bob_x.json", {"submissions/bob_x.json": META}, NOT_OWN + "submissions/bob_x.json", {}),
                ("adding Bob2.t.json", {"submissions/Bob2.t.json": META}, NOT_OWN + "submissions/Bob2.t.json", {}),
                ("adding xbob.json", {"submissions/xbob.json": META}, NOT_OWN + "submissions/xbob.json", {}),
                ("adding x-bob.t.json", {"submissions/x-bob.t.json": META}, NOT_OWN + "submissions/x-bob.t.json", {}),
                ("adding bo.b.json (a shorter login, the rest as a tag)", {"submissions/bo.b.json": META},
                 NOT_OWN + "submissions/bo.b.json", {}),
                ("changing bob.json as bobby", {"submissions/bob.json": META2}, "must be submissions/bobby.json or", {"login": "bobby"}),
                ("adding bob.t.json as bo", {"submissions/bob.t.json": META}, "must be submissions/bo.json or", {"login": "bo"}),
                ("adding bob.t.json as ob", {"submissions/bob.t.json": META}, "must be submissions/ob.json or", {"login": "ob"}),
                # letter case and look-alike characters
                ("an extension in capitals", {"submissions/bob.t.JSON": META}, BAD, {}),
                ("an extension in mixed case", {"submissions/bob.Json": META}, BAD, {}),
                ("a Kelvin sign as the K of the login kim", {"submissions/%sim.json" % chr(0x212a): META}, BAD, {"login": "kim"}),
                ("a Cyrillic o in the login", {"submissions/b%sb.json" % chr(0x43e): META}, BAD, {}),
                ("a fullwidth b in the login", {"submissions/%sob.json" % chr(0xff42): META}, BAD, {}),
                ("a dotted capital I (login bi)", {"submissions/b%s.json" % chr(0x130): META}, BAD, {"login": "bi"}),
                # the tag
                ("an empty tag (bob..json)", {"submissions/bob..json": META}, BAD, {}),
                ("two tags (bob.a.b.json)", {"submissions/bob.a.b.json": META}, BAD, {}),
                ("a tag with a dot at its end (bob.a..json)", {"submissions/bob.a..json": META}, BAD, {}),
                ("a tag with a slash (a subdirectory bob.a)", {"submissions/bob.a/b.json": META}, BAD, {}),
                ("a tag with a space", {"submissions/bob.a b.json": META}, BAD, {}),
                ("a tag with a tab", {"submissions/bob.a\tb.json": META}, BAD, {}),
                ("a tag that is not ASCII", {"submissions/bob.%s.json" % chr(0xe9): META}, BAD, {}),
                ("a tag with a control character", {"submissions/bob.a%s.json" % chr(1): META}, BAD, {}),
                ("a tag with DEL", {"submissions/bob.a%s.json" % chr(0x7f): META}, BAD, {}),
                ("a tag with a line break", {"submissions/bob.a\nb.json": META}, BAD, {}),
                ("a tag with a carriage return", {"submissions/bob.a\r.json": META}, BAD, {}),
                ("a line break after the name", {"submissions/bob.a.json\n": META}, BAD, {}),
                ("a tag of 33 characters", {"submissions/bob.%s.json" % ("t" * 33): META}, BAD, {}),
                ("bob.json.json (the tag json)", {"submissions/bob.json.json": META}, BAD, {}),
                ("bob.JSON.json (the tag json in capitals)", {"submissions/bob.JSON.json": META}, BAD, {}),
                ("bob.a.json.json", {"submissions/bob.a.json.json": META}, BAD, {}),
                ("a file in a subdirectory of submissions/", {"submissions/bob/bob.json": META}, BAD, {}),
                ("a tagged file in a subdirectory of submissions/", {"submissions/x/bob.a.json": META}, BAD, {}),
                # the length of the name: LOGIN.TAG at most 64 characters
                ("LOGIN.TAG of 65 characters, a login of 39", {"submissions/%s.%s.json" % ("n" * 39, "t" * 25): META}, BAD,
                 {"login": "n" * 39, "since": base}),
                ("LOGIN.TAG of 65 characters, a tag of 32", {"submissions/%s.%s.json" % ("n" * 32, T32): META}, BAD,
                 {"login": "n" * 32, "since": base}),
                # one file, added or changed, and nothing else under submissions/
                ("adding two own files", {"submissions/bob.b.json": META, "submissions/bob.c.json": META}, ONE, {}),
                ("changing one own file and adding another", {"submissions/bob.json": META2, "submissions/bob.c.json": META}, ONE, {}),
                ("changing two own files", {"submissions/bob.json": META2, "submissions/bob.a.json": META2}, ONE, {}),
                ("deleting an own file", {}, GONE, {"remove": ("submissions/bob.a.json",)}),
                ("deleting an own file and changing another", {"submissions/bob.json": META2}, GONE,
                 {"remove": ("submissions/bob.a.json",)}),
                ("renaming an own file", {}, GONE, {"renames": [("submissions/bob.a.json", "submissions/bob.b.json")]}),
                ("renaming an own file to the same name in capitals", {}, GONE,
                 {"renames": [("submissions/bob.a.json", "submissions/BOB.A.json")]}),
                # no two files that differ only in letter case
                ("bob.A.json next to bob.a.json", {"submissions/bob.A.json": META}, CASE, {}),
                ("BOB.a.json next to bob.a.json", {"submissions/BOB.a.json": META}, CASE, {}),
                ("Bob.json next to bob.json", {"submissions/Bob.json": META}, CASE, {})]:
            rc, r = as_author(files, more.get("login", "bob"), more.get("since"), more.get("remove", ()), more.get("renames", ()))
            check("tagged names: %s is refused" % what, rc == 1 and r["metadata"] is None and said(r, needle), r)
            check("tagged names: %s: every message is one line of printable ASCII" % what,
                  all(c.isascii() and c.isprintable() for e in r["errors"] for c in e), r["errors"])
        # the record side and local use (no --metadata-name): the same rule for the name
        fresh(bob)
        h = commit(dict(LEAN, **{"submissions/bob.axioms.json": META}))
        rc, r = diff(h, bob)
        check("diff without --metadata-name: a tagged file passes", rc == 0 and r["metadata"] == "submissions/bob.axioms.json", r)
        for name in ("submissions/bob.a.b.json", "submissions/bob.json.json", "submissions/bob..json"):
            fresh(bob)
            rc, r = diff(commit(dict(LEAN, **{name: META})), bob)
            check("diff without --metadata-name: %s is refused" % name, rc == 1 and r["metadata"] is None and said(r, BAD), r)
        fresh()
        for what, opts in (("--extract", ("--extract", base, os.path.join(TMP, "never-extracted"))), ("a tree", ())):
            p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo] + with_dir(opts)
                               + ["--metadata-name", "a-person"], capture_output=True)
            check("--metadata-name is refused with %s" % what,
                  p.returncode == 2 and b"--metadata-name goes only with --diff" in p.stderr
                  and not os.path.exists(os.path.join(TMP, "never-extracted")), p.stderr)

        # ---- --extract: the proof directory, and the metadata of the commit as submission.json
        def extract(rev, *opts):
            dest = tempfile.mkdtemp(dir=TMP); os.rmdir(dest)
            rc, r = source("--extract", rev, dest, *opts)
            return rc, r, dest

        def written(dest):
            return sorted(os.listdir(dest)) if os.path.isdir(dest) else None

        def metadata_in(dest):
            with open(os.path.join(dest, "submission.json")) as f:
                return json.load(f)["submitter"]

        MINE = json.dumps({"submitter": "Second Person", "models": ["Model 2"], "summary": "Shorter."})
        merged = commit(dict(LEAN, **{A: MINE}))                         # main: a merged submission
        rc, r, dest = extract(merged)
        rc2, r2 = run(dest)
        check("extract: the tree written from git objects passes the tree check, and nothing else is written",
              rc == 0 and rc2 == 0 and written(dest) == ["proof", "report.json", "submission.json"], (r, r2))
        check("extract: the metadata of a commit of main is the file it adds, against its first parent",
              r["metadata"] == A and metadata_in(dest) == "Second Person" and r2["submission"]["submitter"] == "Second Person", (r, r2))
        rc, r, dest = extract(merged, "--proof-dir", "proof-axioms", "--metadata", "parent")
        rc2, r2 = run(dest, "--proof-dir", "proof-axioms")
        check("extract --proof-dir proof-axioms writes only that directory and submission.json",
              rc == 0 and rc2 == 0 and written(dest) == ["proof-axioms", "report.json", "submission.json"], (r, r2))
        again = commit({"proof/OAI/A/B.lean": "def x := 5\n", "submissions/first.json": MINE.replace("Second", "Third")})
        rc, r, dest = extract(again)
        check("extract: the metadata of a commit of main may be a file it modifies",
              rc == 0 and r["metadata"] == "submissions/first.json" and metadata_in(dest) == "Third Person", r)
        rc, r, dest = extract(again, "--metadata", base)
        check("extract: against an older commit two files differ, and nothing is chosen",
              rc == 1 and r["metadata"] is None and said(r, "exactly one file under submissions/")
              and said(r, "relative to commit " + base[:12]) and written(dest) == ["proof"], r)
        rc, r, dest = extract(again, "--metadata", merged)
        check("extract: against a named commit (the merge base of a pull request)",
              rc == 0 and r["metadata"] == "submissions/first.json" and metadata_in(dest) == "Third Person", r)
        rc, r, dest = extract(again, "--metadata", "none")
        rc2, r2 = run(dest, "--metadata", "none")
        rc3, r3 = run(dest)
        check("extract --metadata none writes the proof directory alone", rc == 0 and r["metadata"] is None and rc2 == 0
              and r2["submission"] is None and written(dest) == ["proof", "report.json"] and rc3 == 1
              and said(r3, "submission.json is missing"), (r, r2, r3))
        other = commit({"README.md": "maintenance\n"})
        rc, r, dest = extract(other)
        check("extract: a commit of main that changes nothing under submissions/ has no metadata",
              rc == 1 and r["metadata"] is None and said(r, "no file under submissions/ is added or changed")
              and said(r, "relative to its first parent " + again[:12]) and written(dest) == ["proof"], r)
        rc, r, dest = extract(other, "--metadata", "none")
        check("extract: such a commit can still be written without metadata", rc == 0 and written(dest) == ["proof"], r)
        two = commit({A: META, "submissions/first.json": META})
        rc, r, dest = extract(two)
        check("extract: a commit of main that changes two files under submissions/ has no metadata",
              rc == 1 and r["metadata"] is None and said(r, "exactly one file under submissions/"), r)
        gone = commit({}, remove=("submissions/first.json",))
        rc, r, dest = extract(gone)
        check("extract: a commit of main that deletes a file under submissions/ has no metadata",
              rc == 1 and r["metadata"] is None and said(r, "may not delete or rename"), r)
        for what, content, needle in [
                ("that is not JSON", "{", A + " is not valid JSON"),
                ("with a field too many", MINE[:-1] + ', "email": "x"}', A + " must have exactly the fields"),
                ("with a summary that is too long", json.dumps({"submitter": "a", "models": [], "summary": "x" * 301}),
                 A + ": summary has 301 characters"),
                ("with a submitter that is too long", json.dumps({"submitter": "x" * 81, "models": [], "summary": "s"}),
                 A + ": submitter has 81 characters"),
                ("with too many models", json.dumps({"submitter": "a", "models": ["m"] * 9, "summary": "s"}),
                 A + ": models must be a list of at most 8"),
                ("with a control character", json.dumps({"submitter": "a" + chr(7), "models": [], "summary": "s"}),
                 A + ": submitter must be plain text"),
                ("that is not UTF-8", b'{"submitter": "\xff"}', A + " is not valid JSON")]:
            h = commit({A: content})
            rc, r, dest = extract(h)
            check("extract: a metadata file %s is refused under its own name" % what, rc == 1 and said(r, needle), r)
        h = commit({A: MINE + " " * 65536})
        rc, r, dest = extract(h)
        check("extract: a metadata file of more than 65536 bytes is refused and not written",
              rc == 1 and said(r, A + " is not a regular file of at most 65536 bytes") and written(dest) == ["proof"], r)
        before = g("rev-parse", "HEAD")
        tagged = commit({"proof/OAI/A/B.lean": "def x := 6\n", "submissions/first.axioms.json": MINE.replace("Second", "Fourth")})
        rc, r, dest = extract(tagged)
        check("extract: the metadata of a commit of main may be a tagged file it adds (submissions/LOGIN.TAG.json)",
              rc == 0 and r["metadata"] == "submissions/first.axioms.json" and metadata_in(dest) == "Fourth Person", r)
        rc, r, dest = extract(tagged, "--metadata", before)
        check("extract: a tagged file against a named commit (the merge base of a pull request)",
              rc == 0 and r["metadata"] == "submissions/first.axioms.json" and metadata_in(dest) == "Fourth Person", r)
        retag = commit({"submissions/first.axioms.json": MINE.replace("Second", "Fifth")})
        rc, r, dest = extract(retag)
        check("extract: a tagged file that a later commit changes is the metadata of that commit",
              rc == 0 and r["metadata"] == "submissions/first.axioms.json" and metadata_in(dest) == "Fifth Person", r)
        h = commit({"submissions/first.a.b.json": MINE})
        rc, r, dest = extract(h)
        check("extract: a commit of main whose file has two tags has no metadata",
              rc == 1 and r["metadata"] is None and said(r, "submissions/first.a.b.json: not a permitted name")
              and written(dest) == ["proof"], r)
        rc, r, dest = extract(old)
        check("extract: a commit in the old layout has its metadata in submission.json at the top",
              rc == 0 and r["metadata"] == "submission.json" and metadata_in(dest) == "First Person"
              and written(dest) == ["proof", "submission.json"], r)
        rc, r, dest = extract(base)
        check("extract: the commit that introduced submissions/ has the file it added",
              rc == 0 and r["metadata"] == "submissions/first.json" and metadata_in(dest) == "First Person", r)
        g("checkout", "-q", "--orphan", "island")
        root = commit({})
        rc, r, dest = extract(root)
        check("extract: a commit without a parent has no metadata", rc == 1 and said(r, "has no parent"), r)
        for value in ("main", "HEAD^", "submissions/first.json", "0" * 39, ""):
            dest = os.path.join(TMP, "never"); shutil.rmtree(dest, ignore_errors=True)
            p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--proof-dir", "proof",
                                "--extract", root, dest, "--metadata", value], capture_output=True)
            check("extract: --metadata %r is refused" % value, p.returncode == 2 and not os.path.exists(dest), p.stderr)

    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    shutil.rmtree(TMP, ignore_errors=True)
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
