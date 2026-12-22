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


def free_tests():
    """The tokens that count nothing: the header, the section of a module and visibility."""
    body = "theorem t : True := trivial\n"
    n = total(body)
    same("the header of a module is free",
         total("module\npublic import A.B\nimport C\npublic meta import D\nimport all E\n" + body), n)
    same("imports without the module system are free", total("-- c\nimport Mathlib\nimport A.B /- d -/ import C\n" + body), n)
    same("a file of imports counts nothing", total("module\npublic import A\n"), 0)
    same("an empty file counts nothing", (total(""), total("module")), (0, 0))
    for opening in ("public section", "@[expose] public section", "public meta section"):
        same("%s after the header is free" % opening, total("module\nimport A\n%s\n" % opening + body), n)
    same("noncomputable section costs the same in a module and outside",
         (total("module\n@[expose] public noncomputable section\n" + body), total("noncomputable section\n" + body)), (n + 2, n + 2))
    same("a plain section after the header counts", total("import A\nsection\n" + body), n + 1)
    same("only the first section is free", total("module\npublic section\npublic section\n" + body), n + 1)
    same("a later public section counts one", total(body + "public section\n"), n + 1)
    same("visibility is free on every declaration",
         [total(w + " " + body) for w in ("public", "private", "meta", "@[expose]", "@[expose] public")], [n] * 5)
    same("expose is free only as @[expose]",
         [total(s) for s in ("expose", "@[expose, simp]", "@[simp, expose]", "attribute [expose] f", "@[expose")], [1, 5, 5, 5, 2])
    same("longer names and quoted names are not visibility",
         [total(s) for s in ("private.x", "x.private", ".public", "\u00abpublic\u00bb", "\u00abmeta\u00bb", "privateX")], [1] * 6)
    same("import and module count after the header", (total(body + "import A"), total(body + "module")), (n + 2, n + 1))
    same("import without a module name counts", (total("import"), total("import 1"), total("public import")), (1, 2, 1))
    same("strings and comments are not visibility", total('"private" -- public\n'), 3)
    text = "module\nimport A\npublic section\n@[expose] public def f := 12345 -- c\n"
    toks_ = ft.lex(text)[0]
    same("every token is still listed once and in order", [t for t, _ in ft.scored(text, toks_)], toks_)
    same("a token costs its charge or nothing", [c for _, c in ft.scored(text, toks_)], [0] * 5 + [0] * 4 + [1, 1, 1, 2])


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
            costs = list(ft.scored(text, ts))
            if [t for t, _ in costs] != ts or any(c not in (0, t[3]) for t, c in costs):
                ok = False; detail = ("scored", text)
            if ft.lex(text)[0] != ts:
                ok = False; detail = ("not deterministic", text)
            ft.check_text("A.lean", text)
        except Exception as e:
            ok = False; detail = (text, repr(e))
        if not ok:
            break
    check("random text: no crash, tokens in order and inside the text, deterministic", ok, detail)

    def seconds(text):
        """The processor time of count and check on text, the best of three runs."""
        best = None
        for _ in range(3):
            t0 = time.process_time()
            ft.count_text(text); ft.check_text("A.lean", text)
            dt = time.process_time() - t0
            best = dt if best is None else min(best, dt)
        return best

    def linear(name, make, n=20000, factor=8):
        """The time for an input made of factor * n units is less than 2.5 * factor times that for
        n units (plus 0.05 s for the noise of tiny times): linear work, not quadratic (a quadratic
        rule takes factor ** 2 times as long).  It measures processor time, the best of three runs,
        so a loaded machine does not make it fail."""
        try:
            small, large = seconds(make(n)), seconds(make(factor * n))
            check("%s: linear time (%.2f s for %d, %.2f s for %d)" % (name, small, n, large, factor * n),
                  large < 2.5 * factor * small + 0.05, (small, large))
        except Exception as e:
            check(name, False, repr(e))
    G = chr(0xab)
    # the input of the second review (S2): rule reading scanned to the end of the text from each
    # unterminated guillemet (16 files of 1 MiB took more than the 600 s of the judge job)
    linear("many unterminated guillemets", lambda n: G * n)
    linear("lines of names with unterminated guillemets", lambda n: ("x " + G) * n)
    linear("many guillemets and one closing guillemet at the end", lambda n: G * n + chr(0xbb))
    linear("a name with many primes (a quote hazard scan per prime)", lambda n: "a" + "'" * n)
    linear("quoted components full of quotes", lambda n: (G + "'" * 10 + chr(0xbb) + " ") * (n // 10))
    linear("many places where Lean reads a word that the lexer does not (rule reading)",
           lambda n: ("a " + chr(0x2192) + "+order\n") * (n // 10))
    linear("field indices and names after them", lambda n: "h" + ".1.mono" * (n // 6))
    linear("a long dotted name", lambda n: "a" + ".b" * (n // 2))
    linear("a long name of _root_ components", lambda n: "_root_." * (n // 7) + "x")
    linear("banned names after field indices", lambda n: "h" + ".1.Lean" * (n // 7))
    linear("many comment openers", lambda n: "/-" * n)
    linear("many quotes", lambda n: '"' * n + "'" * n)
    linear("many raw string openers", lambda n: 'r#"' * n)
    linear("a very long line", lambda n: "a" * (2 * n) + " " + "+" * n)
    linear("many interpolation openers", lambda n: 's!"{' * n)
    linear("NUL bytes and control characters", lambda n: "\x00\x01\x02\x7f" * n)
    linear("many lines of set_option without values", lambda n: "set_option\n" * n)
    linear("many notation commands", lambda n: 'local notation "p" => 1\n' * (n // 10))
    data = b"theorem \xff\xfe x : True := trivial\n"
    text, valid = ft.decode(data)
    check("invalid UTF-8 is decoded with replacement and reported", not valid and total(text) == 8, (valid, total(text)))
    d = os.path.join(TMP, "badutf"); os.makedirs(d)
    with open(os.path.join(d, "A.lean"), "wb") as f:
        f.write(data)
    rc, rep = cli("check", "--dir", d)
    check("check refuses a file that is not UTF-8", rc == 1 and rep["counts"].get("lexical") == 1, rep)


def rule_tests():
    same("allowed tactics pass", violations("theorem e : 1 = 1 := by\n  norm_num\n  ring_nf\n"), [])
    check("the allowed words are words of the vocabulary of the base", R.allowed_words <= set(R.base_words),
          sorted(R.allowed_words - set(R.base_words)))
    check("the vocabulary has the words of every kind of syntax: tactics, terms, commands, attributes, conv",
          all(any(c in where for where in R.base_words.values()) for c in ("tactic", "term", "command", "attr",
                                                                              "attribute", "conv", "token")))
    same("2151 words of the base, 320 that record 8 uses, 1831 banned",
         (len(R.base_words), len(R.allowed_words), len(R.banned_vocabulary)), (2151, 320, 1831))
    banned = ("aesop", "polyrith", "lia", "simp_all?", "exact?", "native_decide", "by?", "simp?", "eval%", "type_of%",
              "#eval", "#print", "run_tac", "by_elab", "infix", "postfix", "case", "apply_fun")
    same("banned: tactics, terms that run code, commands and notation commands that record 8 does not use",
         [w for w in banned if w not in R.banned_vocabulary], [])
    same("allowed: what record 8 uses, grind, simp_all and nlinarith among them",
         [w for w in ("grind", "simp_all", "nlinarith", "omega", "decide", "by", "fun", "notation", "case'", "exacts",
                      "Type*", "set_option") if w not in R.allowed_words], [])
    same("a banned word is refused wherever it occurs as a word", violations("theorem a (aesop : Nat) : True := by\n  aesop\n"),
         [("vocabulary", "aesop"), ("vocabulary", "aesop")])
    same("but not in a comment, a string, or as part of a dotted name",
         violations('-- aesop\n/- aesop -/ theorem a : "aesop" = "aesop" := Foo.aesop\n'), [])
    same("a quoted name counts as the word", violations("def \u00abaesop\u00bb := 1\n"), [("vocabulary", "aesop")])
    v = violations('def x := s!"{aesop}"\n')
    check("an interpolated string is searched, and refused outside a frozen file (s! is banned, a string may not "
          "contain a brace)", ("vocabulary", "aesop") in v and ("vocabulary", "s!") in v and ("literal", '"{') in v, v)
    same("a banned # command is refused, in tactic mode too", violations("theorem e : True := by\n  #check Nat\n  trivial\n"),
         [("vocabulary", "#check")])
    for word in ("syntax", "macro", "macro_rules", "elab", "elab_rules", "declare_syntax_cat", "run_cmd", "run_elab", "run_meta",
                 "by_elab", "initialize", "builtin_initialize", "simproc", "dsimproc", "#eval", "unsafe", "implemented_by", "extern",
                 "partial", "meta", "axiom", "binder_predicate", "notation3", "unset_option", "include_str", "run_io", "do",
                 "csimp", "term_elab", "command_elab", "macro_inline", "eval%", "compile_def%", BQ):
        check("banned keyword: " + word, word in R.banned_vocabulary or word in R.banned_words)
    for word in ("theorem", "lemma", "def", "notation", "local", "scoped", "open", "namespace", "section", "variable",
                 "structure", "instance", "set_option", "import", "noncomputable"):
        check("permitted keyword: " + word, word not in R.banned_words and word not in R.banned_vocabulary)
    v = violations('syntax "foo" : tactic\nmacro_rules | ' + BQ + '(tactic| foo) => ' + BQ + '(tactic| rfl)\n')
    check("a definition of syntax is refused for each keyword", ("vocabulary", "syntax") in v and ("vocabulary", "macro_rules") in v
          and ("vocabulary", BQ + "(tactic|") in v, v)
    same("banned_words.txt holds only what the vocabulary cannot: the backquote and the syntax quotations without a "
         "letter, two names, and the four configuration fields through which an allowed tactic evaluates natively or "
         "runs code given as a value", sorted(R.banned_words),
         sorted([BQ, BQ + "(", BQ + "+", BQ + "@", BQ * 3, "aesop_trace", "level_parser", "native", "config", "oracle",
                 "preprocessors"]))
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
                                         "theorem e : True := by\n  set_option maxHeartbeats 1600000 in trivial\n"), [])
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
          v[:1] == [("frozen", path)] and ("metaprogram", "Lean") in v and ("vocabulary", "syntax") in v, v)
    same("the content given by its blob id is exempt from rule 3 at the frozen path", violations(text, path, blob), [])
    same("but not at another path", violations(text, "Other.lean", blob), [("metaprogram", "Lean"), ("vocabulary", "syntax")])
    # ---- restricted words: a limit for all files together, frozen files included
    def restricted(files):
        """Violations of check over several files: [(rule, file, line, word)]."""
        rep = ft.cmd_check([(p, t.encode()) for p, t in files], R)
        return [(v["rule"], v["file"], v["line"], v["word"]) for v in rep["violations"]], rep

    same("hint has the limit of record 8 (4), bound 123, trace 13, init 5; peel, which record 8 does not use, is banned",
         (R.restricted.get("hint"), R.restricted.get("bound"), R.restricted.get("trace"), R.restricted.get("init"),
          "peel" in R.banned_vocabulary), (4, 123, 13, 5, True))
    check("40 restricted words, all of them allowed words", len(R.restricted) == 40 and set(R.restricted) <= R.allowed_words,
          sorted(set(R.restricted) - R.allowed_words))
    check("the keywords fun, if, open and set_option are allowed and not restricted (record 8 uses them in their role)",
          {"fun", "if", "open", "set_option"} <= R.allowed_words - set(R.restricted))
    many = "".join("theorem t%d : True := (fun _ => trivial) (if 0 = 0 then 1 else 2)\n" % i for i in range(12000))
    v, _ = restricted([("A.lean", "open Nat\nset_option maxHeartbeats 400000 in\n" + many)])
    same("12,000 uses each of _, fun and if (more than record 8 has) are no violation", v, [])
    check("the frequent tactics are not restricted", not {"simp", "rw", "exact", "grind", "omega", "ring"} & set(R.restricted))
    four = "theorem t : True := by\n  first | hint | hint\n"
    v, rep = restricted([("A.lean", four), ("B.lean", four)])
    same("as many uses as the limit, in two files: no violation", v, [])
    check("the report gives the uses and the limit", rep["restricted"]["hint"] == {"uses": 4, "limit": 4}, rep["restricted"].get("hint"))
    v, rep = restricted([("A.lean", four), ("B.lean", four), ("C.lean", "-- hint\ndef x := \"hint\"\ntheorem e : True := by\n  hint\n")])
    same("one more in a third file: one violation, at the first occurrence beyond the limit", v,
         [("restricted", "C.lean", 4, "hint")])
    check("its message says how often and how often permitted", "occurs 5 times in the proof; at most 4 are permitted"
          in rep["violations"][0]["message"], rep["violations"])
    v, _ = restricted([("A.lean", "def " + chr(0xab) + "hint" + chr(0xbb) + " := 1\ndef _root_.hint := 2\ndef hint' := 3\n"
                                  "def X.hint := 4\ndef y := X.hint\ndef z := (h).hint\n" + "def w := hint\n" * 3)])
    same("a quoted name, _root_ and a field after a bracket count; names that contain the word do not", v,
         [("restricted", "A.lean", 8, "hint")])
    same("a word that record 8 does not use is banned", violations("theorem t : True := by\n  peel h\n"),
         [("vocabulary", "peel")])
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
    check("the fixture Names passes the rules; Basic uses example, which record 8 does not use; Literals breaks the "
          "rules on literals (a character literal, a raw string, an interpolated string after s!)",
          rc == 1 and rep["by_file"] == {"Basic.lean": {"vocabulary": 1},
                                         "Literals.lean": {"layout": 1, "literal": 4, "vocabulary": 1}}, rep.get("by_file"))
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
          {("vocabulary", "Bad.lean", 2, "aesop"), ("vocabulary", "Bad.lean", 3, "macro")}, rep)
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
        same("record 8 (proof-tokens/ of this checkout, tree %s): pinned score" % tree[:12], rep.get("total"), 1040384)
        rc, rep = cli("check", "--dir", proof)
        check("record 8 uses every restricted word exactly as often as its limit",
              all(x["uses"] == x["limit"] for x in rep.get("restricted", {}).values()) and len(rep.get("restricted", {})) == 40,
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
        check("an interpolating word is banned: " + w, w in R.banned_vocabulary)
    same("trace[ (an atom that begins like a name) is refused where Lean can read it",
         ("vocabulary", "trace[") in violations('def f := trace[x] "y"\n'), True)
    same("the plain word trace is not", [v for v in violations("def f := trace x\n") if v[0] == "reading"], [])
    # ---- notation
    same("an allowed atom passes", violations('local notation "p" => (2 : Nat)\nscoped notation:max "eK" x => x\n'), [])
    same("an atom with spaces around it is the atom", violations('local notation:65 a " p " b => Nat.add a b\n'), [])
    same("an atom not on the list is refused", violations('notation "' + chr(0x2298) + '" => 0\n'), [("notation", chr(0x2298))])
    same("so is an atom with a comment marker", rules_of('notation:50 a " ' + chr(0x2298) + '/- " b => f a b\n'), ["notation"])
    same("an atom with a backslash is refused", rules_of('notation "' + BS + 'u0070" => 0\n'), ["notation"])
    same("two atoms in one literal are refused", rules_of('notation "p q" => 0\n'), ["notation"])
    same("a notation command must reach =>", rules_of('notation "p"\ndef x := 1\n'), ["notation"])
    same("only names, numerals, atoms and : ( ) := + - , before =>",
         violations('notation:50 (name := foo) (priority := high + 1) "p" x:max => x\n'), [])
    same("anything else before => is refused", rules_of('notation "p" x ' + "' '" + ' => x\n'), ["literal", "notation"])
    same("prefix, postfix, infix, infixl and infixr are notation commands, and banned (record 8 does not use them)",
         sorted(set(r for r, _ in violations("".join('%s "%s" => f\n' % (c, chr(0x2298))
                                                  for c in ("prefix", "postfix", "infix", "infixl", "infixr"))))),
         ["notation", "vocabulary"])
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
    same("after an arrow atom of the base Lean may read a restricted word (the arrow is banned itself: record 8 does "
         "not use it)", violations("def f := a %srder\n" % arrow), [("vocabulary", arrow), ("reading", "order")])
    same("a banned atom that begins like a name is refused", ("vocabulary", "compile_def%") in violations("compile_def% foo\n"), True)
    same("a restricted word after a field index is counted, not refused", violations("def e := h.1.mono h2\n"), [])
    same("the notation of the base for congruences is read as one atom (banned: record 8 does not use it), no word "
         "hides after it", violations("theorem e : a = b [ZMOD n] := h\n"), [("vocabulary", "[ZMOD")])
    # ---- dot words, numeric names, guillemets
    same("a banned tactic after the focusing dot is refused (.native_decide is · native_decide)",
         violations("theorem t : 2 + 2 = 4 := by\n  .native_decide\n"), [("vocabulary", "native_decide")])
    same("a banned tactic as the first component of a numeric name is refused", violations("def e := aesop.1\n"),
         [("vocabulary", "aesop")])
    v = ft.cmd_check([("A.lean", "def e := by\n  exact .stop h\n  exact (h).stop\n  exact h.stop\n".encode())], R)
    same("a restricted word counts after every dot that Lean reads as a token of its own (.stop, (h).stop), not inside "
         "a name (h.stop)", v["restricted"]["stop"]["uses"], 2)
    same("guillemets are removed before every word rule",
         sorted(set(violations("def " + chr(0xab) + "aesop" + chr(0xbb) + " := " + chr(0xab) + "s!" + chr(0xbb) + "\n"))),
         [("vocabulary", "aesop"), ("vocabulary", "s!")])
    # ---- the rules on reading do not apply in a frozen file (which is fixed)
    path, blob = sorted(R.frozen.items())[0]
    text = "def x := 1--c\n"
    same("a frozen file is exempt from the rules on reading", violations(text, path, ft.git_blob_id(text.encode())),
         [("frozen", path), ("layout", "--")])
    R2 = ft.Rules()
    R2.frozen = dict(R.frozen); R2.frozen["F.lean"] = ft.git_blob_id(text.encode())
    same("with its blob id, not even the rule layout applies",
         [(r, w) for r, _, w, _ in ft.check_text("F.lean", text, R2, ft.git_blob_id(text.encode()))], [])


def third_round_tests():
    """The rules of the third round: one vocabulary for all syntax, the word after every dot that
    Lean reads as a token, options as an allow-list in every position, no tactic block in a
    notation command."""
    def rules_of(text, path="A.lean"):
        return sorted(set(r for r, _ in violations(text, path)))
    # ---- vocabulary: atoms that carry symbols are read the way Lean reads them
    same("eval% (a term that runs code while the file is built) is one atom, not eval and %",
         violations("def big : Nat := eval% (List.range 2000).foldl (fun a b => a * 31 + b) 7\n"),
         [("vocabulary", "eval%")])
    same("type_of% and eval% after a dot and after a field index",
         violations("def e := (type_of% 1)\ndef e := .eval% 1\ndef e := h.1.eval% 2\n"),
         [("vocabulary", "type_of%"), ("vocabulary", "eval%"), ("vocabulary", "eval%")])
    same("an atom that begins like a name counts only if it is at least as long as the identifier there",
         violations("def e := evalx% 1\n"), [])
    same("by? and simp? are words of their own", violations("theorem e : True := by?\n  simp?\n"),
         [("vocabulary", "by?"), ("vocabulary", "simp?")])
    same("#eval and #print are refused", rules_of("#eval 1\n#print axioms x\n"), ["vocabulary"])
    same("a word of the base used only inside a name is no use of it (Foo.aesop, h.symm)",
         violations("def e := Foo.aesop\ndef e := h.native_decide\n"), [])
    same("an attribute that registers code is refused (the names of the registered attributes are words of the "
         "vocabulary)", violations("@[implemented_by f] def g := 1\n@[csimp] theorem h : f = g := rfl\n"),
         [("vocabulary", "implemented_by"), ("vocabulary", "csimp")])
    # ---- the word after a dot
    same("set_option after the focusing dot obeys the option rule (the bypass of the second review, B1)",
         violations("theorem t1 : True := by\n  .set_option maxRecDepth 100000 in\n  trivial\n"),
         [("option", "maxRecDepth 100000")])
    same("with permitted values it passes", violations("theorem t1 : True := by\n  .set_option maxRecDepth 5000 in\n  trivial\n"), [])
    same("after a closing bracket, after a field index, after the middle dot",
         violations("def e := (h).set_option maxRecDepth 9999\ndef e := h.1.set_option maxRecDepth 9999\n"
                    "theorem e : True := by\n  " + chr(0xb7) + " set_option maxRecDepth 9999 in trivial\n"),
         [("option", "maxRecDepth 9999")] * 3)
    same("set_option that does not end its name is refused", violations("def e := h.1.set_option.2\n"),
         [("option", "set_option")])
    same("an option that is not on the list is refused in every position: command, term, tactic, conv, open ... in",
         violations("set_option synthInstance.maxHeartbeats 0\n"
                    "def e := (set_option synthInstance.maxHeartbeats 0 in 1)\n"
                    "theorem e : True := by\n  set_option synthInstance.maxHeartbeats 0 in trivial\n"
                    "theorem e : 1 = 1 := by\n  conv => set_option synthInstance.maxHeartbeats 0 in rfl\n"
                    "open Nat in set_option synthInstance.maxHeartbeats 0 in\ndef e := 1\n"),
         [("option", "synthInstance.maxHeartbeats")] * 5)
    same("the name of an option is one name token: _root_ and a dot are refused",
         violations("set_option _root_.maxRecDepth 100\nset_option .maxRecDepth 100\n"),
         [("option", "_root_.maxRecDepth"), ("option", "set_option")])
    same("the numeric limits hold after a dot, and in open ... in",
         violations("open Nat in set_option maxHeartbeats 1600001 in\ndef e := 1\ntheorem e : True := by\n"
                    "  .set_option exponentiation.threshold 6001 in trivial\n"),
         [("option", "maxHeartbeats 1600001"), ("option", "exponentiation.threshold 6001")])
    v = ft.cmd_check([("A.lean", "def e := by\n  .hint\n  exact (h).hint\n".encode())], R)
    same("a restricted word after the focusing dot and after a bracket counts", v["restricted"]["hint"]["uses"], 2)
    sigma = chr(0x3a3) + "K"
    same("after an atom that ends with a letter, a dot is a token of its own for Lean: the word after it is looked at",
         ("reading", "set_option") in violations("def x := %s.set_option maxRecDepth 100000 in 1\n" % sigma), True)
    # ---- no tactic block in a notation command
    nota = ('local notation "fee" => (by first | omega | positivity | nlinarith)\n'
            'local notation "cap" h => (by nlinarith [h])\n')
    same("a notation with a tactic block is refused (the notations of the second review, S1)", violations(nota),
         [("notation", "by"), ("notation", "by")])
    same("also when the body goes on at the start of the next line", violations('local notation "fee" =>\n(by omega)\n'),
         [("notation", "by")])
    same("and the assumption brackets", violations('local notation "fee" => ' + chr(0x2039) + "_" + chr(0x203a) + "\n"),
         [("notation", chr(0x2039))])
    same("the body ends at a word that can only begin a command: by after it is not in the notation",
         violations('local notation "p" => 5\nopen Nat in\ntheorem t : True := by trivial\n'
                    'local notation "p" => 6\n@[simp] lemma u : True := by trivial\n'), [])
    same("a word in guillemets does not end it", violations('local notation "p" => f ' + chr(0xab) + "theorem" + chr(0xbb)
                                                           + " (by omega)\n"), [("notation", "by")])
    same("instance ends it (SF2 of the third review), so by after it is not in the notation",
         violations('local notation "p" => 5\ninstance : Inhabited Nat := by exact ' + chr(0x27e8) + "0" + chr(0x27e9) + "\n"),
         [])
    same("a term abbreviation passes", violations('local notation "p" => fun (x : Nat) => x + 1\n'), [])
    # ---- the frozen files
    text = "elab \"x\" : tactic => pure ()\n"
    R2 = ft.Rules()
    R2.frozen = dict(R.frozen); R2.frozen["F.lean"] = ft.git_blob_id(text.encode())
    same("the vocabulary does not apply in a frozen file with its blob id",
         [(r, w) for r, _, w, _ in ft.check_text("F.lean", text, R2, ft.git_blob_id(text.encode()))], [])
    same("but at another path", rules_of(text), ["vocabulary"])
    same("example, which record 8 does not use, is banned like every other such word", violations("example := 1\n"),
         [("vocabulary", "example")])
    # ---- record 8
    top = os.path.dirname(JUDGE)
    proof = os.path.join(top, "proof-tokens")
    if os.path.isdir(proof):
        n, bad = 0, []
        for p, data in ft.files_from_dir(proof):
            text = data.decode("utf-8")
            n += sum(1 for t in ft.lex(text)[0] if t[0] == "word" and t[4] in (["notation"], ["infix"], ["infixl"],
                                                                                ["infixr"], ["prefix"], ["postfix"]))
            bad += [v for v in ft.check_text(p, text, R, ft.git_blob_id(data)) if v[0] == "notation"]
        same("the 67 notation commands of proof-tokens/ pass the rule notation", (n, bad), (67, []))


def native_tests():
    """After the third review: SF1, no native evaluation (the words native and config, and the
    fields oracle and preprocessors of linarith, in every spelling), and SF2, instance and class
    end the body of a notation outside attribute brackets."""
    L, RA = chr(0x27e8), chr(0x27e9)
    G, GR = chr(0xab), chr(0xbb)
    goal = "theorem t : (List.range 50).sum = 1225 := by\n  "
    spellings = [
        ("the flag", "decide +native", ["native"]),
        ("the flag in guillemets", "decide +" + G + "native" + GR, ["native"]),
        ("with another flag before it", "decide -kernel +native", ["native"]),
        ("a value item", "decide (native := true)", ["native"]),
        ("a value item with a computed value", "decide (native := !false)", ["native"]),
        ("a value item on two lines", "decide (native :=\n    true)", ["native"]),
        ("a configuration structure", "decide (config := { native := true })", ["config", "native"]),
        ("a configuration structure on two lines", "decide (config := {\n    native := true })", ["config", "native"]),
        ("a positional configuration", "decide (config := " + L + "false, true, true, false" + RA + ")", ["config"]),
        ("a configuration by its constructor", "decide (config := .mk false true true false)", ["config"]),
        ("a configuration computed by a function", "decide (config := (fun b => " + L + "false, b, true, false" + RA
         + ") true)", ["config"]),
        ("inside a combinator", "first | decide +native", ["native"]),
        ("as the discharger of simp", "simp (disch := decide +native)", ["native"]),
    ]
    for what, tac, words in spellings:
        same("native evaluation is refused: %s (%s)" % (what, tac.replace("\n", " ")), violations(goal + tac + "\n"),
             [("metaprogram", w) for w in words])
    same("a word that switches on native evaluation is refused wherever Lean begins an identifier: after a field "
         "index, after a bracket, after the focusing dot, as a name", violations("def e := h.1.native\ndef f := (h).native\n"
                                                                                "theorem t : True := by\n  .native\n"
                                                                                "def native := 1\n"),
         [("metaprogram", "native")] * 4)
    same("and where Lean could read it after an atom that ends with a letter",
         violations("def x := " + chr(0x3a3) + "Knative\n"), [("reading", "native")])
    same("but not in a comment, a string or inside a dotted name", violations('-- native config\n/- oracle -/\n'
                                                                            'def s : String := "native"\ndef g := Foo.native\n'), [])
    same("linarith and nlinarith may not run code given as a value to build the proof",
         violations("theorem t (a : Nat) (h : a < 2) : a < 3 := by\n  linarith (oracle := " + L + "fun _ _ => pure {}" + RA + ")\n"
                    "theorem u (a : Nat) (h : a < 2) : a < 3 := by\n  nlinarith (preprocessors := [])\n"
                    "theorem v (a : Nat) (h : a < 2) : a < 3 := by\n  linarith (config := { discharger := pure () })\n"),
         [("metaprogram", "oracle"), ("metaprogram", "preprocessors"), ("metaprogram", "config")])
    permitted = ("theorem t (a : Nat) (h : a < 2) : a < 3 := by\n"
                 "  constructor <;> first | trivial | rfl\n  try simp\n  repeat' constructor\n  iterate 2 constructor\n"
                 "  all_goals trivial\n  focus\n    simpa using h\n  simp (disch := omega) only [h]\n"
                 "  simp +arith +contextual\n  decide +kernel\n  linarith (splitHypotheses := false)\n"
                 "  first | simp | simp_all | simp_rw [h] | grind | omega | decide | norm_num | linarith | nlinarith"
                 " | positivity | gcongr | fun_prop | ring | ring_nf | field_simp | tauto\n")
    same("everything that RULES.md (section 6) names as permitted passes", violations(permitted), [])
    v = ft.check_text("A.lean", goal + "decide +native\n", R)
    check("the message names the reason", "natively" in v[0][3] and "banned_words.txt" in v[0][3], v)
    same("decide +kernel (kernel reduction), and other flags and values of allowed words, pass",
         violations("theorem t : 2 + 2 = 4 := by\n  decide +kernel\ntheorem u (a : Nat) : a + 1 = 1 + a := by\n"
                    "  simp +arith +contextual\ntheorem w (a : Nat) (h : a < 2) : a < 3 := by\n"
                    "  linarith (splitHypotheses := false)\n"), [])
    # ---- SF2: instance and class end the body of a notation, outside attribute brackets
    review = ("import Mathlib\n-- term abbreviation proving a decidable prop without by/" + chr(0x2039) + chr(0x203a) + "\n"
              'local notation "PF" => of_decide_eq_true (Eq.refl true)\nexample : (2 = 2) := PF\n'
              "-- doubt 6: instance ... := by right after a notation (should be falsely refused by check)\n"
              'local notation "zero" => (0 : ' + chr(0x2115) + ")\ninstance : Inhabited " + chr(0x2115) + " := " + L
              + "by exact 0" + RA + "\n")
    same("the input of the third review (S/nota/N.lean): by after instance is no longer refused (its atoms and example "
         "are, as before)", violations(review), [("notation", "PF"), ("vocabulary", "example"), ("notation", "zero")])
    same("with allowed atoms and theorem instead of example it passes",
         violations(review.replace('"PF"', '"p"').replace("PF\n", "p\n").replace('"zero"', '"eK"').replace("example", "theorem e")),
         [])
    same("a tactic block inside a notation is still refused when an instance follows",
         violations('local notation "p" => (by omega)\ninstance : Inhabited Nat := ' + L + "0" + RA + "\n"),
         [("notation", "by")])
    same("instance inside the attribute brackets of a let rec does not end the notation",
         violations('local notation "p" => let rec @[instance] f : Nat := 0; (by omega)\n'), [("notation", "by")])
    same("nor class, nor instance after another attribute in the same brackets",
         violations('local notation "p" => let rec @[class] f : Nat := 0; (by omega)\n'
                    'local notation "fee" => let rec @[simp, instance 100] f : Nat := 0; (by omega)\n'),
         [("notation", "by")] * 2)
    same("brackets inside the attribute are counted, a bracket of a longer symbol too",
         violations('local notation "p" => let rec @[simp [a, b], instance] f : Nat := 0; (by omega)\n'
                    'local notation "fee" => let rec @[foo (a ' + chr(0x2192) + 'L[R] b), instance] f : Nat := 0; (by omega)\n'),
         [("notation", "by")] * 2)
    same("instance after attribute brackets and class end it; so does instance in the brackets of the next command, at "
         "the def after them", violations('local notation "p" => 5\n@[simp] instance : Inhabited Nat := by exact ' + L + "0"
                                          + RA + '\nlocal notation "fee" => 5\nclass Foo where\n  x : Nat := by exact 0\n'
                                          'local notation "eK" => 5\n@[instance] def f : Inhabited Nat := by exact ' + L
                                          + "0" + RA + "\n"), [])
    same("a word that begins a command ends the notation only after white space (Lean could read it as part of a "
         "longer name after an atom that is not in scope)",
         violations('local notation "p" => f ' + chr(0x2202) + "Ltheorem (by omega)\n"
                    'local notation "fee" => f (x)instance (by omega)\n'), [("notation", "by")] * 2)


def reading_fixture_tests():
    """judge/tests/reading: the five inputs of the review that hid code from the lexer, and one
    case for each rule that keeps the readings together; Lean compiles each of them (they were
    made with Lean 4.34.1, see compare_reading.py).  ok/ passes."""
    want = {
        "guil": {"layout", "literal", "vocabulary"},      # a function named s! in guillemets before "{/-}"
        "hidden": {"layout", "notation", "vocabulary"},   # notation atoms with comment markers (and infix)
        "interp": {"layout", "literal"},                  # a function k! before "{/-}"
        "linec": {"layout", "notation", "vocabulary"},    # an atom ending in -- (with infixl)
        "rawtok": {"layout", "literal", "notation", "vocabulary"},   # an atom ending in r before a string
        "doccomment": {"layout"},                         # a doc comment that begins with a line comment
        "dottactic": {"vocabulary"},                      # .native_decide
        "dotoption": {"option"},                          # .set_option with values beyond the limits (review 2, B1)
        "evalterm": {"vocabulary"},                       # eval%, a term that runs code (review 2, B2)
        "notationtactic": {"notation"},                   # notations that are tactic macros (review 2, S1)
        "native": {"metaprogram"},                        # decide +native (review 3, SF1)
        "hiddenoption": {"reading"},                      # set_option directly after an allowed atom ending in K
        "hiddennotation": {"reading"},                    # a notation command directly after it
        "charlit": {"literal"},
        "brace": {"literal"},
        "interpolation": {"literal", "vocabulary"},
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
          rep["counts"].get("vocabulary") == 20000 and rep["restricted"]["hint"]["uses"] == 20000
          and len(rep["violations"]) == ft.MAX_LISTED, (rep["counts"], len(rep["violations"])))
    msg = [v for v in rep["violations"] if v["rule"] == "restricted"]
    uses = ft.Uses(R); uses.path = "A.lean"
    for k in range(100000):
        uses.append(("hint", k))
    check("the occurrences of a restricted word keep a few places only",
          len(uses.first["hint"]) == ft.Uses.SHOWN and uses.over["hint"][2] == 4, uses.over)


PINNED = {"Basic.lean": 123, "Literals.lean": 80, "Names.lean": 112}
RECORD8_TREE = "4e58d84404937e5f3131626c36c5111804da60f7"      # git tree of proof/ at main-0008


def main():
    lexer_tests()
    free_tests()
    hostile_tests()
    rule_tests()
    reading_tests()
    third_round_tests()
    native_tests()
    reading_fixture_tests()
    memory_tests()
    fixture_tests()
    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    shutil.rmtree(TMP, ignore_errors=True)
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
