#!/usr/bin/env python3
"""Tests for flttokens.py (the token leaderboard): the lexer on hand-written cases for every
lexical feature, hostile input, the rule checks, the command line, and pinned totals of the
fixture files in tests/tokens/.  No Lean needed.

  python3 -I judge/tests/test_flttokens.py
"""
import json, os, random, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import flttokens as ft

R = ft.rules()
TMP = tempfile.mkdtemp(prefix="flttokens-test-")
FAILED = []; COUNT = [0]
BS = chr(92)                    # a backslash
BQ = chr(96)                    # a backquote


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:600] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


def same(name, got, want):
    check(name, got == want, "got %r, wanted %r" % (got, want))


def toks(text):
    """(kind, text) of every token; words are split into keyword and name as in the score."""
    return [(ft.kind_of(t, R) if t[0] == "word" else t[0], text[t[1]:t[2]]) for t in ft.lex(text)[0]]


def texts(text):
    return [s for _, s in toks(text)]


def total(text):
    return ft.count_text(text)[0]


def errors(text):
    return [m for _, m in ft.lex(text)[1]]


def violations(text, path="A.lean", blob=None):
    return [(r, w) for r, _, w, _ in ft.check_text(path, text, R, blob)]


def cli(*args):
    out = os.path.join(TMP, "out%d.json" % random.randint(0, 1 << 30))
    p = subprocess.run([sys.executable, "-I", os.path.join(JUDGE, "flttokens.py")] + list(args) + ["--json", out],
                       capture_output=True)
    rep = json.load(open(out)) if os.path.exists(out) else {"stdout": p.stdout.decode(), "stderr": p.stderr.decode()}
    return p.returncode, rep


def lexer_tests():
    # ---- names
    same("a dotted name is one token", texts("Nat.succ_le_of_lt h"), ["Nat.succ_le_of_lt", "h"])
    same("primes, ! and ? are name characters", texts("h' x'' simp? by_contra! h!x"), ["h'", "x''", "simp?", "by_contra!", "h!x"])
    same("numeric components after a dot belong to the name", texts("h.1.2 x.1.le f.2"), ["h.1.2", "x.1.le", "f.2"])
    same("a name does not start with a digit; a final dot is not part of it", texts("x. 1x"), ["x", ".", "1", "x"])
    same("guillemets quote a component", texts("\u00abfoo bar\u00bb.baz x.\u00ab1\u00bb"),
         ["\u00abfoo bar\u00bb.baz", "x.\u00ab1\u00bb"])
    same("quoted components are read without the guillemets", ft.lex("\u00abLean\u00bb.Elab")[0][0][4], ["Lean", "Elab"])
    same("Greek, letterlike and mathematical letters are name characters",
         texts("\u03b1 \u2115 \U0001d538x \u1f00 \u00e9t\u00e9 h\u2081 x\u1d62"),
         ["\u03b1", "\u2115", "\U0001d538x", "\u1f00", "\u00e9t\u00e9", "h\u2081", "x\u1d62"])
    same("lambda, Pi, Sigma, times and the middle dot are symbols",
         texts("\u03bbx\u03a0\u03a3\u00d7\u00b7"), ["\u03bb", "x", "\u03a0", "\u03a3", "\u00d7", "\u00b7"])
    same("a subscript does not start a name", texts("\u2081x"), ["\u2081", "x"])
    same("keywords and names are both words, told apart only in the statistics",
         toks("theorem foo : n := by trivial"),
         [("keyword", "theorem"), ("name", "foo"), ("symbol", ":"), ("name", "n"), ("symbol", ":="), ("keyword", "by"),
          ("keyword", "trivial")])
    same("a dot name is one token", texts(".inl h (f x).le ⟨a, b⟩.1"),
         [".inl", "h", "(", "f", "x", ")", ".le", "⟨", "a", ",", "b", "⟩", ".1"])
    same("two or three dots are a symbol", texts("{ s with .. } [a, ...]"), ["{", "s", "with", "..", "}", "[", "a", ",", "...", "]"])
    same("an unterminated guillemet is an error and one symbol", (texts("\u00abab cd"), errors("\u00abab cd")),
         (["\u00ab", "ab", "cd"], ["unterminated quoted name"]))
    # ---- comments
    same("line comments", texts("a -- b c\nd--e\n"), ["a", "d"])
    same("nested block comments", texts("a /- b /- c -/ d -/ e"), ["a", "e"])
    same("doc and module comments are comments", texts("/-- doc -/ a /-! mod -/ b"), ["a", "b"])
    same("the character after /- is skipped, as in Lean", (texts("/-/ x -/ y"), texts("/--/ x -/ y"), texts("/---/ y")),
         (["y"], ["y"], ["y"]))
    same("comment markers inside a string are text", texts('"-- /- -/" x'), ['"-- /- -/"', "x"])
    same("an unterminated comment runs to the end", (texts("a /- b /- c -/"), errors("a /- b /- c -/")),
         (["a"], ["unterminated comment"]))
    same("a lone /- at the end", errors("a /-"), ["unterminated comment"])
    # ---- strings
    same("escaped quote and backslash", texts('"a' + BS + '"b" "' + BS + BS + '" c'), ['"a' + BS + '"b"', '"' + BS + BS + '"', "c"])
    same("a string gap", texts('"a' + BS + '\n   b" c'), ['"a' + BS + '\n   b"', "c"])
    same("an unterminated string runs to the end", (texts('x "abc'), errors('x "abc')), (["x", '"abc'], ["unterminated string literal"]))
    same("a plain string with braces is not interpolated", texts('"{x}" y'), ['"{x}"', "y"])
    same("an interpolated string is read in pieces", texts('s!"a{x + 1}b{y}c" z'),
         ["s!", '"a{', "x", "+", "1", "}b{", "y", '}c"', "z"])
    same("braces inside an interpolated term", texts('s!"{f {a := 1}}" z'), ["s!", '"{', "f", "{", "a", ":=", "1", "}", '}"', "z"])
    same("an interpolated string inside an interpolated string", texts('s!"a{s!"b{c}"}d"'),
         ["s!", '"a{', "s!", '"b{', "c", '}"', '}d"'])
    same("throwError interpolates", texts('throwError "no {x}"'), ["throwError", '"no {', "x", '}"'])
    same("an escaped brace does not open a term", texts('s!"a' + BS + '{b"'), ["s!", '"a' + BS + '{b"'])
    same("an unterminated interpolation", errors('s!"a{b'), ["unterminated interpolated string"])
    deep = "s!" + '"{s!' * 40 + '"' + '}"' * 40
    check("interpolation nested beyond the limit is an error, not a crash", "interpolated strings nested too deeply" in errors(deep))
    same("raw strings", texts('r"a' + BS + '" b r#"x"y"# r##"a"#b"## c'), ['r"a' + BS + '"', "b", 'r#"x"y"#', 'r##"a"#b"##', "c"])
    same("r alone is a name", texts('r "s" r# x'), ["r", '"s"', "r", "#", "x"])
    same("an unterminated raw string", (texts('r#"abc"'), errors('r#"abc"')), (['r#"abc"'], ["unterminated raw string"]))
    # ---- characters
    q = "'"
    same("character literals", toks(q + "a" + q + " " + q + BS + "n" + q + " " + q + BS + q + q + " " + q + BS + "x41" + q + " "
                                    + q + BS + "u03b1" + q + " " + q + BS + BS + q),
         [("char", q + "a" + q), ("char", q + BS + "n" + q), ("char", q + BS + q + q), ("char", q + BS + "x41" + q),
          ("char", q + BS + "u03b1" + q), ("char", q + BS + BS + q)])
    same("a prime after a name is part of it", texts("f' a 'b'"), ["f'", "a", "'b'"])
    same("two quotes are a symbol (image notation)", texts("f '' s"), ["f", "''", "s"])
    same("a quote after a table symbol belongs to it", texts("∑' i, f i"), ["∑'", "i", ",", "f", "i"])
    same("a lone quote is an error and one symbol", (texts("a ' b"), errors("a ' b")), (["a", "'", "b"], ["malformed character literal"]))
    same("a quote at the end", errors("a '"), ["malformed character literal"])
    # ---- numbers
    same("numerals", texts("0 42 1_000_000 0xFF 0b1010 0o17 1.5 2. 1e10 1.5e-3 2E+7"),
         ["0", "42", "1_000_000", "0xFF", "0b1010", "0o17", "1.5", "2.", "1e10", "1.5e-3", "2E+7"])
    same("a range stops a numeral", texts("[2..5]"), ["[", "2", "..", "5", "]"])
    same("an exponent needs digits", texts("2e x 3ex"), ["2", "e", "x", "3", "ex"])
    same("0x without digits is an error", errors("0x"), ["numeric literal without digits"])
    same("literals are charged by length: ceil(n / 4)", [total(s) for s in ("1", "1234", "12345", '""', '"abcd"', '"abcdefg"', "0xFFFFFFFF")],
         [1, 1, 2, 1, 2, 3, 3])
    # ---- quoted names and symbols
    same("a quoted name is one token", toks(BQ + "Nat.succ " + BQ + BQ + "Nat"),
         [("namelit", BQ + "Nat.succ"), ("symbol", BQ), ("namelit", BQ + "Nat")])
    same("multi-character symbols, longest match", texts("a:=b <;> c →+* d ⁻¹' e ‖x‖₊ @[simp] f"),
         ["a", ":=", "b", "<;>", "c", "→+*", "d", "⁻¹'", "e", "‖", "x", "‖₊", "@[", "simp", "]", "f"])
    same("a # command is one symbol", texts("#eval 1 #check x"), ["#eval", "1", "#check", "x"])
    same("syntax quotations are table symbols", texts(BQ + "(tactic| simp) " + BQ + "(x)"),
         [BQ + "(tactic|", "simp", ")", BQ + "(", "x", ")"])
    same("other characters are one token each", texts("a+b$c"), ["a", "+", "b", "$", "c"])
    same("tokens of the table that start with a name character are not used", texts("Type* ℝ≥0"), ["Type", "*", "ℝ", "≥", "0"])
    same("score of a small proof", total("theorem t (n : ℕ) : n + 0 = n := by\n  simp -- done\n"), 16)


def hostile_tests():
    random.seed(20261221)
    alphabet = ['"', "'", "-", "/", "{", "}", "r", "#", "s!", "\u00ab", "\u00bb", BS, "\n", " ", "a", "1", ".", BQ, "(",
                "\x00", "λ", "x", "0x", "e", "\udcff"]
    ok = True; detail = ""
    for k in range(500):
        text = "".join(random.choice(alphabet) for _ in range(random.randint(0, 200)))
        try:
            ts, errs = ft.lex(text)
            pos = 0
            for t in ts:
                if not (pos <= t[1] < t[2] <= len(text)) or t[3] < 1:
                    ok = False; detail = (text, t); break
                pos = t[2]
            if ft.lex(text)[0] != ts:
                ok = False; detail = ("not deterministic", text)
            ft.check_text("A.lean", text)
        except Exception as e:
            ok = False; detail = (text, repr(e))
        if not ok:
            break
    check("random text: no crash, tokens in order and inside the text, deterministic", ok, detail)

    def timed(name, text, limit=20.0):
        t0 = time.time()
        try:
            ft.count_text(text); ft.check_text("A.lean", text)
            dt = time.time() - t0
            check("%s (%.1f s)" % (name, dt), dt < limit, dt)
        except Exception as e:
            check(name, False, repr(e))
    n = 300000
    timed("many unterminated guillemets in linear time", "\u00ab" * n)
    timed("many comment openers in linear time", "/-" * n)
    timed("many quotes in linear time", '"' * n + "'" * n)
    timed("many raw string openers in linear time", 'r#"' * n)
    timed("a very long line", "a" * (2 * n) + " " + "+" * n)
    timed("many interpolation openers", 's!"{' * n)
    timed("NUL bytes and control characters", "\x00\x01\x02\x7f" * n)
    timed("many lines of set_option without values", "set_option\n" * n)
    data = b"theorem \xff\xfe x : True := trivial\n"
    text, valid = ft.decode(data)
    check("invalid UTF-8 is decoded with replacement and reported", not valid and total(text) == 8, (valid, total(text)))
    d = os.path.join(TMP, "badutf"); os.makedirs(d)
    with open(os.path.join(d, "A.lean"), "wb") as f:
        f.write(data)
    rc, rep = cli("check", "--dir", d)
    check("check refuses a file that is not UTF-8", rc == 1 and rep["counts"].get("lexical") == 1, rep)


def rule_tests():
    same("allowed tactics pass", violations("example : 1 = 1 := by\n  norm_num\n  ring_nf\n"), [])
    check("allowed tactics are tactic keywords of the base", R.allowed_tactics <= R.base_tactics, sorted(R.allowed_tactics - R.base_tactics))
    check("the three variants are allowed", {"case'", "rfl'", "exacts"} <= R.allowed_tactics)
    same("aesop, polyrith, lia, simp_all? and exact? are banned tactics; grind, simp_all and nlinarith are not (record 0 uses them)",
         ([w for w in ("aesop", "polyrith", "lia", "simp_all?", "exact?") if w in R.banned_tactics],
          [w for w in ("grind", "simp_all", "nlinarith") if w in R.allowed_tactics]),
         (["aesop", "polyrith", "lia", "simp_all?", "exact?"], ["grind", "simp_all", "nlinarith"]))
    same("a banned tactic is refused wherever it occurs as a word", violations("theorem a (aesop : Nat) : True := by\n  aesop\n"),
         [("tactic", "aesop"), ("tactic", "aesop")])
    same("but not in a comment, a string, or as part of a dotted name",
         violations('-- aesop\n/- aesop -/ theorem a : "aesop" = "aesop" := Foo.aesop\n'), [])
    same("a quoted name counts as the word", violations("def \u00abaesop\u00bb := 1\n"), [("tactic", "aesop")])
    v = violations('def x := s!"{aesop}"\n')
    check("an interpolated string is searched, and refused outside a frozen file (s! is banned, a string may not "
          "contain a brace)", ("tactic", "aesop") in v and ("metaprogram", "s!") in v and ("literal", '"{') in v, v)
    same("a banned # tactic is refused", violations("example : True := by\n  #check Nat\n  trivial\n"),
         [("tactic", "#check"), ("metaprogram", "#check")])
    for word in ("syntax", "macro", "macro_rules", "elab", "elab_rules", "declare_syntax_cat", "run_cmd", "run_elab", "run_meta",
                 "by_elab", "initialize", "builtin_initialize", "simproc", "dsimproc", "#eval", "unsafe", "implemented_by", "extern",
                 "partial", "meta", "axiom", "binder_predicate", "notation3", "unset_option", "include_str", "run_io", "do", BQ):
        check("banned keyword: " + word, word in R.banned_words)
    for word in ("theorem", "lemma", "def", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "local", "open",
                 "namespace", "section", "variable", "structure", "instance", "set_option", "import", "noncomputable"):
        check("permitted keyword: " + word, word not in R.banned_words and word not in R.banned_tactics)
    v = violations('syntax "foo" : tactic\nmacro_rules | ' + BQ + '(tactic| foo) => ' + BQ + '(tactic| rfl)\n')
    check("a definition of syntax is refused for each keyword", ("metaprogram", "syntax") in v and ("metaprogram", "macro_rules") in v
          and ("metaprogram", BQ + "(tactic|") in v, v)
    same("names of the metaprogramming API",
         violations("open Lean Elab in\ndef f := Lean.Meta.whnf\ndef g := _root_.Qq.q\ndef h := \u00abLean\u00bb.Name\n"
                    "def i := Mathlib.Tactic.Ring.x\n"),
         [("metaprogram", "Lean"), ("metaprogram", "Elab"), ("metaprogram", "Lean.Meta.whnf"), ("metaprogram", "Qq.q"),
          ("metaprogram", "Lean.Name"), ("metaprogram", "Mathlib.Tactic.Ring.x")])
    same("module names after import are exempt", violations("import Mathlib.Tactic.Ring\nimport all Lean.Elab\npublic import Qq\n"), [])
    same("but not elsewhere", violations("import Mathlib\ndef x := Mathlib.Meta.y\n"), [("metaprogram", "Mathlib.Meta.y")])
    same("a quoted name is refused", violations("def x := " + BQ + "Nat\n"), [("metaprogram", BQ + "Nat")])
    same("names that only begin like a banned name pass", violations("def Leanness := 1\ndef x := MetaMorphism.y\ndef IOU := 2\n"), [])
    # ---- options
    same("permitted options", violations("set_option maxHeartbeats 400000 in\nset_option maxRecDepth 5000\n"
                                         "set_option exponentiation.threshold 6000\nset_option autoImplicit false\n"
                                         "example : True := by\n  set_option maxHeartbeats 1600000 in trivial\n"), [])
    same("options outside the limits", violations("set_option maxHeartbeats 0 in\nset_option maxHeartbeats 1600001\n"
                                                  "set_option maxRecDepth 5001\nset_option exponentiation.threshold 6001\n"),
         [("option", "maxHeartbeats 0"), ("option", "maxHeartbeats 1600001"), ("option", "maxRecDepth 5001"),
          ("option", "exponentiation.threshold 6001")])
    same("only decimal numerals", violations("set_option maxHeartbeats 0x10\nset_option maxHeartbeats 1_000\nset_option maxHeartbeats x\n"),
         [("option", "maxHeartbeats"), ("option", "maxHeartbeats"), ("option", "maxHeartbeats")])
    same("other options and values are refused",
         violations("set_option Elab.async false\nset_option autoImplicit true\nset_option synthInstance.maxHeartbeats 100\nset_option\n"),
         [("option", "Elab.async"), ("metaprogram", "Elab.async"), ("option", "autoImplicit true"),
          ("option", "synthInstance.maxHeartbeats"), ("option", "set_option")])
    same("a quoted option name is read like the plain one", violations("set_option \u00abmaxHeartbeats\u00bb 0\n"),
         [("option", "maxHeartbeats 0")])
    # ---- frozen files
    path, blob = sorted(R.frozen.items())[0]
    text = "open Lean in\nsyntax \"x\" : term\n"
    v = violations(text, path, ft.git_blob_id(text.encode()))
    check("a frozen path with other content: rule 4 and rule 3 both report",
          v[:1] == [("frozen", path)] and ("metaprogram", "Lean") in v and ("metaprogram", "syntax") in v, v)
    same("the content given by its blob id is exempt from rule 3 at the frozen path", violations(text, path, blob), [])
    same("but not at another path", violations(text, "Other.lean", blob), [("metaprogram", "Lean"), ("metaprogram", "syntax")])
    # ---- restricted words: a limit for all files together, frozen files included
    def restricted(files):
        """Violations of check over several files: [(rule, file, line, word)]."""
        rep = ft.cmd_check([(p, t.encode()) for p, t in files], R)
        return [(v["rule"], v["file"], v["line"], v["word"]) for v in rep["violations"]], rep

    same("hint has the limit of record 8 (4); bound 106; a word record 8 does not use has limit 0",
         (R.restricted.get("hint"), R.restricted.get("bound"), R.restricted.get("peel"), R.restricted.get("skip")), (4, 106, 0, 0))
    check("39 restricted words, all of them allowed tactic keywords", len(R.restricted) == 39 and set(R.restricted) <= R.allowed_tactics,
          sorted(set(R.restricted) - R.allowed_tactics))
    check("the keywords _, fun, if, open and set_option are allowed and not restricted",
          {"_", "fun", "if", "open", "set_option"} <= R.allowed_tactics - set(R.restricted))
    many = "".join("theorem t%d : True := (fun _ => trivial) (if 0 = 0 then 1 else 2)\n" % i for i in range(12000))
    v, _ = restricted([("A.lean", "open Nat\nset_option maxHeartbeats 400000 in\n" + many)])
    same("12,000 uses each of _, fun and if (more than record 8 has) are no violation", v, [])
    check("the frequent tactics are not restricted", not {"simp", "rw", "exact", "grind", "omega", "ring"} & set(R.restricted))
    four = "theorem t : True := by\n  first | hint | hint\n"
    v, rep = restricted([("A.lean", four), ("B.lean", four)])
    same("as many uses as the limit, in two files: no violation", v, [])
    check("the report gives the uses and the limit", rep["restricted"]["hint"] == {"uses": 4, "limit": 4}, rep["restricted"].get("hint"))
    v, rep = restricted([("A.lean", four), ("B.lean", four), ("C.lean", "-- hint\ndef x := \"hint\"\nexample : True := by\n  hint\n")])
    same("one more in a third file: one violation, at the first occurrence beyond the limit", v,
         [("restricted", "C.lean", 4, "hint")])
    check("its message says how often and how often permitted", "occurs 5 times in the proof; at most 4 are permitted"
          in rep["violations"][0]["message"], rep["violations"])
    v, _ = restricted([("A.lean", "def " + chr(0xab) + "hint" + chr(0xbb) + " := 1\ndef _root_.hint := 2\ndef hint' := 3\n"
                                  "def X.hint := 4\ndef y := X.hint\ndef z := (h).hint\n" + "def w := hint\n" * 3)])
    same("a quoted name and _root_ count; other names that contain the word do not", v, [("restricted", "A.lean", 9, "hint")])
    v, _ = restricted([("A.lean", "theorem t : True := by\n  peel h\n")])
    same("a word with limit 0 is banned", v, [("restricted", "A.lean", 2, "peel")])
    path, blob = sorted(R.frozen.items())[0]
    text = "-- " + "x" * 10 + "\n" + "def hint := 1\n" * 5
    v, _ = restricted([(path, text)])
    check("uses in a frozen file count too", ("restricted", path, 6, "hint") in v, v)

    # ---- data
    same("eight frozen files: the three that define tactics and the five whose definitions they evaluate",
         sorted(p.rsplit("/", 1)[-1] for p in R.frozen),
         ["Bound.lean", "BoundCore.lean", "Ladder.lean", "Pair.lean", "Rate.lean", "Scale.lean", "Tactic.lean", "Upper.lean"])
    check("Rate/Ladder.lean (the definition res, used by rates) is frozen", "OAI/NumberTheory/Beal/Rate/Ladder.lean" in R.frozen)
    check("frozen blob ids are 40 hexadecimal digits", all(len(b) == 40 and all(c in "0123456789abcdef" for c in b) for b in R.frozen.values()))
    check("options are well formed", all(k in ("nat", "bool") for k, _, _ in R.options.values()))
    check("the symbol table has the usual operators", {":=", "=>", "<;>", "->", "..", "@[", "⁻¹"} <= R.symbols)
    check("no symbol of the table contains white space", not any(any(c.isspace() for c in s) for s in R.symbols))


def fixture_tests():
    d = os.path.join(HERE, "tokens")
    rc, rep = cli("count", "--dir", d)
    check("count the fixtures: exit 0", rc == 0, rep)
    same("pinned token totals of the fixtures", rep.get("per_file"), PINNED)
    check("the total is the sum, and the kinds add up", rep.get("total") == sum(PINNED.values()) == sum(rep["kinds"].values()), rep)
    rc, rep = cli("check", "--dir", d)
    check("the fixtures Basic and Names pass the rules; Literals breaks the rules on literals (a character literal, a "
          "raw string, an interpolated string after s!)",
          rc == 1 and rep["by_file"] == {"Literals.lean": {"layout": 1, "literal": 4, "metaprogram": 1}}, rep.get("by_file"))
    repo = os.path.join(TMP, "repo")
    os.makedirs(os.path.join(repo, "proof-tokens"))
    for name in PINNED:
        shutil.copy(os.path.join(d, name), os.path.join(repo, "proof-tokens", name))
    with open(os.path.join(repo, "proof-tokens", "Bad.lean"), "w") as f:
        f.write("theorem t : True := by\n  aesop\nmacro \"x\" : term => " + BQ + "(1)\n")
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": TMP, "GIT_CONFIG_NOSYSTEM": "1"}
    for c in (["init", "-q"], ["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@example.org", "commit", "-q", "-m", "t"]):
        subprocess.run(["git", "-C", repo] + c, check=True, env=env, capture_output=True)
    rc, rep = cli("count", "--repo", repo, "--rev", "HEAD")
    check("count from git objects", rc == 0 and {k: v for k, v in rep.get("per_file", {}).items() if k in PINNED} == PINNED
          and "Bad.lean" in rep["per_file"], rep)
    rc, rep = cli("check", "--repo", repo, "--rev", "HEAD")
    check("check from git objects: exit 1, violations with file and line",
          rc == 1 and {(v["rule"], v["file"], v["line"], v["word"]) for v in rep.get("violations", [])} >=
          {("tactic", "Bad.lean", 2, "aesop"), ("metaprogram", "Bad.lean", 3, "macro")}, rep)
    rc, rep = cli("count", "--repo", repo, "--rev", "--upload-pack=x")
    check("an option-like revision is refused as an error of the caller (exit 3)", rc == 3, rep)
    rc, rep = cli("count", "--repo", repo, "--rev", "HEAD", "--path", "../x")
    check("a path outside the tree is refused as an error of the caller (exit 3)", rc == 3, rep)
    rc, rep = cli("count", "--repo", os.path.join(TMP, "no-such-repo"), "--rev", "HEAD")
    check("a failure of git is an error of the tool (exit 3), not a refusal of the files", rc == 3, rep)
    rc, rep = cli("count", "--repo", repo, "--rev", "0123456789012345678901234567890123456789")
    check("an unknown commit is an error of the tool (exit 3)", rc == 3, rep)
    big = os.path.join(TMP, "big")
    os.makedirs(big)
    with open(os.path.join(big, "A.lean"), "w") as f:
        f.write("x " * (ft.MAX_FILE_BYTES // 2 + 1))
    rc, rep = cli("check", "--dir", big)
    check("files over the limits of the tool are refused (exit 2)", rc == 2, rep)
    top = os.path.dirname(JUDGE)
    proof = os.path.join(top, "proof-tokens")
    tree = subprocess.run(["git", "-C", top, "rev-parse", "-q", "--verify", "HEAD:proof-tokens"], capture_output=True,
                          text=True).stdout.strip()
    if os.path.isdir(proof):
        rc, rep = cli("check", "--dir", proof)
        check("proof-tokens/ of this checkout passes every rule", rc == 0 and rep.get("ok"), rep.get("counts"))
        sys.path.insert(0, os.path.join(JUDGE, "tokens"))
        import make_atoms
        found, problems = make_atoms.atoms_of(ft.files_from_dir(proof), R)
        check("the notation atoms of proof-tokens/ are allowed atoms", not problems and set(found) <= R.allowed_atoms,
              (problems, sorted(set(found) - R.allowed_atoms)))
    if tree == RECORD8_TREE:
        rc, rep = cli("count", "--dir", proof)
        same("record 8 (proof-tokens/ of this checkout, tree %s): pinned score" % tree[:12], rep.get("total"), 1046985)
        rc, rep = cli("check", "--dir", proof)
        check("record 8 uses every restricted word exactly as often as its limit",
              all(x["uses"] == x["limit"] for x in rep.get("restricted", {}).values()) and len(rep.get("restricted", {})) == 39,
              rep.get("restricted"))
        same("the atoms of allowed_atoms.txt are exactly those that the notation commands of record 8 declare",
             set(found), set(R.allowed_atoms))
        blobs = {}
        for p, data in ft.files_from_dir(proof):
            blobs[p] = ft.git_blob_id(data)
        same("the blob ids of the frozen files are those of record 8", {p: blobs.get(p) for p in R.frozen}, R.frozen)
    else:
        print("SKIP  the pinned checks of record 8 (proof-tokens/ is %s, not record 8)" % (tree[:12] or "not in git"))
    have = subprocess.run(["git", "-C", top, "rev-parse", "-q", "--verify", "main-0000^{commit}"], capture_output=True).returncode == 0
    if have:
        rc, rep = cli("check", "--repo", top, "--rev", "main-0000", "--path", "proof")
        check("record 0 exceeds some limits (hint: 11 uses)", rc == 1 and rep["restricted"]["hint"] == {"uses": 11, "limit": 4},
              rep.get("restricted", {}).get("hint"))
    else:
        print("SKIP  record 0 (the tag main-0000 is not in this clone)")

def reading_tests():
    """The rules layout, literal, notation and reading, which keep Lean's reading and the lexer's
    together, and the word rules on dot words, numeric names and guillemets."""
    def rules_of(text, path="A.lean"):
        return sorted(set(r for r, _ in violations(text, path)))
    # ---- layout
    same("comments and strings after white space or at the start pass",
         violations('-- a\n/- b -/ def x := 1 -- c\n/-- d -/\ndef s : String := "e"\n'), [])
    same("a comment directly after code is refused", rules_of("def x := 1--c\n"), ["layout"])
    same("a block comment directly after a symbol is refused", rules_of("def x := (1)/- c -/\n"), ["layout"])
    same("a string directly after a bracket is refused", rules_of('def s : String := ("x")\n'), ["layout"])
    same("-- inside a symbol is refused (<- then -)", rules_of("def x := f <--y\n"), ["layout"])
    same("/- inside a symbol is refused (// then -)", rules_of("def x := a //- b\n"), ["layout"])
    for opener in ("/--", "/-!"):
        for inner in ("--", "/-", "/--"):
            same("a doc comment %s that begins with %s is refused" % (opener, inner),
                 ("layout", inner[:2]) in violations("%s %s x -/\ndef y := 1\n" % (opener, inner)), True)
    same("a doc comment that begins with text passes", violations("/-- text -- not a comment -/\ndef y := 1\n"), [])
    # ---- literals
    same("a character literal is refused", rules_of("def c : Char := 'x'\n"), ["literal"])
    same("a raw string is refused", rules_of('def s : String := r"x"\n'), ["literal"])
    same("a raw string with number signs is refused", rules_of('def s : String := r#"x"#\n'), ["literal"])
    same("a string directly after a name is refused (Lean could read r and the string as a raw string)",
         rules_of('def s : String := f"x"\n'), ["layout"])
    same("a string with a brace is refused", rules_of('def s : String := "{x}"\n'), ["literal"])
    same("a closing brace too", rules_of('def s : String := "x}"\n'), ["literal"])
    same("primes in names pass", violations("def x'' := 1\ndef y := x'' + x'\n"), [])
    same("a quote that Lean could take for a character literal is refused: one character between two quotes",
         rules_of("def y := x'a'\n"), ["literal"])
    same("a quote followed by a backslash is refused", rules_of("def y := x'" + BS + "n\n"), ["literal"])
    same("after an atom with a quote too (the lexer reads one symbol, Lean may read a character)",
         rules_of("def y := f " + chr(0x2211) + "'x'\n"), ["literal"])
    same("inside guillemets quotes are part of the name", violations("def " + chr(0xab) + "a'b'c" + chr(0xbb) + " := 1\n"), [])
    for w in ("s!", "f!", "m!", "throwError", "dbg_trace", "trace[", "Macro.trace["):
        check("an interpolating word is banned: " + w, w in R.banned_words)
    same("trace[ (an atom that begins like a name) is refused where Lean can read it",
         ("reading", "trace[") in violations('def f := trace[x] "y"\n'), True)
    same("the plain word trace is not", [v for v in violations("def f := trace x\n") if v[0] == "reading"], [])
    # ---- notation
    same("an allowed atom passes", violations('local notation "p" => (2 : Nat)\nscoped notation:max "eK" x => x\n'), [])
    same("an atom with spaces around it is the atom", violations('local infixl:65 " p " => Nat.add\n'), [])
    same("an atom not on the list is refused", violations('notation "' + chr(0x2298) + '" => 0\n'), [("notation", chr(0x2298))])
    same("so is an atom with a comment marker", rules_of('infix:50 " ' + chr(0x2298) + '/- " => f\n'), ["notation"])
    same("an atom with a backslash is refused", rules_of('notation "' + BS + 'u0070" => 0\n'), ["notation"])
    same("two atoms in one literal are refused", rules_of('notation "p q" => 0\n'), ["notation"])
    same("a notation command must reach =>", rules_of('notation "p"\ndef x := 1\n'), ["notation"])
    same("only names, numerals, atoms and : ( ) := + - , before =>",
         violations('notation:50 (name := foo) (priority := high + 1) "p" x:max => x\n'), [])
    same("anything else before => is refused", rules_of('notation "p" x ' + "' '" + ' => x\n'), ["literal", "notation"])
    same("prefix, postfix, infix, infixl and infixr are notation commands",
         sorted(set(r for r, _ in violations("".join('%s "%s" => f\n' % (c, chr(0x2298))
                                                  for c in ("prefix", "postfix", "infix", "infixl", "infixr"))))), ["notation"])
    check("37 allowed atoms, the atoms of the notation commands of record 8", len(R.allowed_atoms) == 37, len(R.allowed_atoms))
    sys.path.insert(0, os.path.join(JUDGE, "tokens"))
    import audit_atoms
    same("the facts about the atoms that the argument uses hold (audit_atoms.py)", audit_atoms.facts(), [])
    # ---- reading: where Lean can begin a token that the lexer reads as part of a longer one
    sigma = chr(0x3a3) + "K"                     # an allowed atom: a symbol, then a letter
    same("after the allowed atom capital sigma K a word directly behind it can be a token of its own",
         violations("def x := %saesop\n" % sigma), [("reading", "aesop")])
    same("so a hidden set_option is refused", ("reading", "set_option") in violations("def x := %sset_option maxHeartbeats 0 in\n" % sigma), True)
    same("and a hidden notation command", ("reading", "notation") in violations('def x := %snotation "p" => 1\n' % sigma), True)
    same("an ordinary word there is harmless", violations("def x := %sfoo\n" % sigma), [])
    same("with a space it is an ordinary word", violations("def x := %s foo\n" % sigma), [])
    arrow = chr(0x2192) + "+o"                   # the base's order homomorphisms: the lexer reads this as one symbol
    same("after an arrow atom of the base Lean may read a restricted word", violations("def f := a %srder\n" % arrow),
         [("reading", "order")])
    same("a banned atom that begins like a name is refused", ("reading", "compile_def%") in violations("compile_def% foo\n"), True)
    same("projections after numeric components are fields, not keywords", violations("example := h.1.mono h2\n"), [])
    same("the notation of the base for congruences passes", violations("example : a = b [ZMOD n] := h\n"), [])
    # ---- dot words, numeric names, guillemets
    same("a banned tactic after the focusing dot is refused (.native_decide is · native_decide)",
         violations("theorem t : 2 + 2 = 4 := by\n  .native_decide\n"), [("tactic", "native_decide")])
    same("a banned tactic as the first component of a numeric name is refused", violations("example := aesop.1\n"),
         [("tactic", "aesop")])
    v = ft.cmd_check([("A.lean", "example := by\n  exact .stop h\n  exact (h).stop\n  exact h.stop\n".encode())], R)
    same("a restricted word after a dot counts unless the dot follows a name or a closing bracket",
         v["restricted"]["stop"]["uses"], 1)
    same("guillemets are removed before every word rule",
         sorted(set(violations("def " + chr(0xab) + "aesop" + chr(0xbb) + " := " + chr(0xab) + "s!" + chr(0xbb) + "\n"))),
         [("metaprogram", "s!"), ("tactic", "aesop")])
    # ---- the rules on reading do not apply in a frozen file (which is fixed)
    path, blob = sorted(R.frozen.items())[0]
    text = "def x := 1--c\n"
    same("a frozen file is exempt from the rules on reading", violations(text, path, ft.git_blob_id(text.encode())),
         [("frozen", path), ("layout", "--")])
    R2 = ft.Rules()
    R2.frozen = dict(R.frozen); R2.frozen["F.lean"] = ft.git_blob_id(text.encode())
    same("with its blob id, not even the rule layout applies",
         [(r, w) for r, _, w, _ in ft.check_text("F.lean", text, R2, ft.git_blob_id(text.encode()))], [])


def reading_fixture_tests():
    """judge/tests/reading: the five inputs of the review that hid code from the lexer, and one
    case for each rule that keeps the readings together; Lean compiles each of them (they were
    made with Lean 4.34.1, see compare_reading.py).  ok/ passes."""
    want = {
        "guil": {"layout", "literal", "metaprogram"},     # a function named s! in guillemets before "{/-}"
        "hidden": {"layout", "notation"},                 # notation atoms with comment markers
        "interp": {"layout", "literal"},                  # a function k! before "{/-}"
        "linec": {"layout", "notation"},                  # an atom ending in --
        "rawtok": {"layout", "literal", "notation"},      # an atom ending in r before a string
        "doccomment": {"layout"},                         # a doc comment that begins with a line comment
        "dottactic": {"tactic"},                          # .native_decide
        "hiddenoption": {"reading"},                      # set_option directly after an allowed atom ending in K
        "hiddennotation": {"reading"},                    # a notation command directly after it
        "charlit": {"literal"},
        "brace": {"literal"},
        "interpolation": {"literal", "metaprogram"},
        "stringplace": {"layout"},
        "atom": {"notation"},
        "markerinsymbol": {"layout"},
        "ok": set(),
    }
    top = os.path.join(HERE, "reading")
    same("every fixture directory has an expectation", sorted(os.listdir(top)), sorted(want))
    for name, rules_wanted in sorted(want.items()):
        rc, rep = cli("check", "--dir", os.path.join(top, name))
        got = set(rep.get("counts", {}))
        check("reading fixture %s: %s" % (name, ", ".join(sorted(rules_wanted)) or "passes"),
              got == rules_wanted and rc == (1 if rules_wanted else 0), (rc, rep.get("counts")))


def memory_tests():
    """Many violations: all are counted, a bounded number is kept."""
    text = "theorem t : True := by\n" + "  aesop\n" * 20000 + "def x := " + "hint " * 20000 + "\n"
    rep = ft.cmd_check([("A.lean", text.encode())], R)
    check("20,000 banned tactics and 20,000 uses of a restricted word: all counted, %d listed" % ft.MAX_LISTED,
          rep["counts"].get("tactic") == 20000 and rep["restricted"]["hint"]["uses"] == 20000
          and len(rep["violations"]) == ft.MAX_LISTED, (rep["counts"], len(rep["violations"])))
    msg = [v for v in rep["violations"] if v["rule"] == "restricted"]
    uses = ft.Uses(R); uses.path = "A.lean"
    for k in range(100000):
        uses.append(("hint", k))
    check("the occurrences of a restricted word keep a few places only",
          len(uses.first["hint"]) == ft.Uses.SHOWN and uses.over["hint"][2] == 4, uses.over)


PINNED = {"Basic.lean": 125, "Literals.lean": 80, "Names.lean": 112}
RECORD8_TREE = "4e58d84404937e5f3131626c36c5111804da60f7"      # git tree of proof/ at main-0008


def main():
    lexer_tests()
    hostile_tests()
    rule_tests()
    reading_tests()
    reading_fixture_tests()
    memory_tests()
    fixture_tests()
    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    shutil.rmtree(TMP, ignore_errors=True)
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
