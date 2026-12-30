#!/usr/bin/env python3
"""Tests of the counter "fltlines-open 1" itself (judge/lines/open/) on small proofs, some of them hostile.

  FLT_JUDGE_BOARD=lines judge/lines/setup.sh JUDGED      (once: the counter of the judge, to compare with)
  judge/lines/open/setup.sh OPEN                         (once)
  python3 -I judge/tests/real_open_counter.py JUDGED OPEN

They need elan with the toolchain of the board "lines" and bubblewrap, but not Mathlib: the proofs import Lean only.  ci.yml
runs this; it takes about a minute.
"""
import argparse, contextlib, io, itertools, json, os, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

JUDGE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, JUDGE)
from cfg import for_board, load
from build_export import toolchain_dir
from lines import measure as judged
from lines.open import measure

FAILED = []
CFG = for_board(load()[0], measure.BOARD)

PLAIN = r"""import Lean
/-- not counted -/
theorem fermatLastTheorem (a b : Nat) (h : a = b) : b = a := by
  first | exact h.symm; done | skip
  -- not counted
  all_goals rfl
"""
# 8 own commands; 7 of them define syntax and are executed, and each is used below or in the file that imports this one.
OWN = r"""import Lean
open Lean Elab Tactic
namespace OAI
notation "TWO" => (2 : Nat)
local infixl:65 " +++ " => Nat.add
macro "easy" : tactic => `(tactic| first | rfl | omega)
syntax "both " term " with " term : term
macro_rules | `(both $a with $b) => `(($a, $b))
elab "nothing_to_do" : tactic => do
  if (← getUnsolvedGoals).isEmpty then return else throwError "'\"' is a character and this is\na text of two lines"
open Nat in
scoped notation "succ_of " x => Nat.succ x
prefix:max "§" => Nat.succ
theorem two : TWO +++ TWO = 4 := by easy; nothing_to_do
end OAI
"""
USER = r"""import Lean
import OAI.Own
open OAI in
theorem fermatLastTheorem : both TWO with (succ_of § TWO) = (2, 4) := by easy <;> nothing_to_do
"""
# These four count as own commands and are not executed: otherwise the process would end without a result.
RUNS = r"""import Lean
open Lean Meta
run_cmd IO.Process.exit 7
#eval (IO.Process.exit 7 : IO Unit)
initialize do IO.Process.exit 7
simproc reduceNothing (Nat.succ _) := fun _ => return .continue
theorem fermatLastTheorem : True := trivial
"""
# What counts as an own command: (what, commands, their number).
OWN_KINDS = [
    ("notation", 'notation "TWO" => (2 : Nat)', 1), ("infixl", 'infixl:65 " +++ " => Nat.add', 1), ("prefix", 'prefix:max "§" => Nat.succ', 1),
    ("macro", 'macro "easy" : tactic => `(tactic| rfl)', 1), ("syntax", 'syntax "both " term : term', 1), ("a syntax abbreviation", 'syntax pair := term "with" term', 1),
    ("declare_syntax_cat", 'declare_syntax_cat thing', 1), ("elab", 'elab "easy" : tactic => pure ()', 1),
    ("macro_rules", 'macro_rules | `(tactic| rfl) => `(tactic| trivial)', 1), ("elab_rules", 'elab_rules : tactic | `(tactic| rfl) => pure ()', 1),
    ("binder_predicate, and its use", 'binder_predicate x " ≻ " y:term => `($x > $y)\ntheorem t : ∀ x ≻ 1, x = x := by simp', 1),
    ("declare_simp_like_tactic, and its use", 'declare_simp_like_tactic mySimp "my_simp " (contextual := true)\ntheorem t : True := by my_simp', 1),
    ("simproc", 'simproc no (Nat.succ _) := fun _ => return .continue', 1), ("dsimproc", 'dsimproc no (Nat.succ _) := fun _ => return .continue', 1),
    ("simproc_decl", 'simproc_decl no (Nat.succ _) := fun _ => return .continue', 1), ("grind_propagator", 'grind_propagator ↑no (And) := fun _ => pure ()', 1),
    ("run_cmd", 'run_cmd pure ()', 1), ("run_elab", 'run_elab pure ()', 1), ("run_meta", 'run_meta pure ()', 1), ("#eval", '#eval 1', 1), ("#eval!", '#eval! 1', 1),
    ("#guard", '#guard true', 1), ("initialize", 'initialize pure ()', 1), ("register_option", 'register_option a.b : Bool := { defValue := true }', 1),
    ("register_simp_attr", 'register_simp_attr my_simps', 1), ("register_label_attr", 'register_label_attr my_attr', 1),
    ("register_linter_set", 'register_linter_set linter.a := linter.b linter.c', 1), ("declare_config_elab", 'declare_config_elab elabFoo Foo', 1),
    ("run_tac", 'theorem t : True := by\n  run_tac pure ()\n  trivial', 1), ("by_elab", 'def t : Nat := by_elab return mkNatLit 1', 1),
] + [("the attribute " + a, "@[%s] def foo := 1" % a, 1) for a in (
    "macro Foo", "term_elab Foo", "tactic Foo", "command_elab Foo", "app_unexpander Foo", "delab app.Foo", "app_delab Foo", "simproc", "simproc ↓", "sevalproc", "cbv_simproc",
    "positivity Foo", "norm_num Foo", "env_linter", "init", "builtin_init", "implemented_by Foo", 'extern "foo"', "csimp", "export foo", "term_parser", "command_parser 1000",
    "mfld_simps_proc", "simp, delab app.Foo", "«delab» app.Foo", "local simproc")] + [
    ("attribute", 'attribute [simproc] foo', 1), ("one command with two such attributes", 'attribute [delab app.Foo, macro Foo] foo bar', 1),
    ("an attribute that is taken away", 'attribute [-delab] foo', 1), ("an attribute of a local definition", 'def foo := bar where\n  @[implemented_by baz] bar := 1', 1),
    ("C in D: C", 'attribute [local simproc] foo in\ntheorem t : True := trivial', 1), ("C in D: both", 'attribute [local simproc] foo in\nnotation "x" => 1', 2),
    ("C in D: D, twice", 'open Nat in\nset_option pp.all true in\nmacro_rules | `(tactic| rfl) => `(tactic| trivial)', 1),
    ("mutual", 'mutual\n@[simproc] def a := 1\ndef b := 1\n@[delab app.Foo] def c := 1\nend', 2),
    ("in a section of a namespace", 'namespace N\nsection\n@[macro Foo] def a := 1\nend\nend N', 1),
    ("#guard_msgs in", '#guard_msgs in\nmacro_rules | `(tactic| rfl) => `(tactic| trivial)', 1),
    ("its own syntax counts where it is defined, not where it is used", 'elab "do_it" : command => pure ()\nmacro "easy" : tactic => `(tactic| trivial)\ndo_it\ntheorem t : True := by easy', 2),
    ("a function that makes syntax", 'def f : MacroM Syntax := `(command| notation "x" => y)', 0),
    ("attributes that the judge permits", '@[simp, ext] theorem t : True := trivial\nattribute [local simp] t\nattribute [-simp] t\n@[irreducible, inline] def a := 1', 0),
    ("commands that the judge permits", 'open Nat in\nset_option maxRecDepth 1000 in\ntheorem t : True := trivial\nvariable (n : Nat)\nmutual\ndef a := 1\ndef b := 1\nend', 0),
    ("#check", '#check Nat', 0)]
# String literals that take several lines: (where, a command with %s for each literal, the literals).
WORDS = " ".join(["word"] * 40)                # 199 bytes: too long for a line
STRINGS = [
    ("alone", "def a : String := %s", ['"' + WORDS + '"']),
    ("in the middle of a line", 'def a : String := "x" ++ %s ++ "y"', ['"one\\ntwo"']),
    ("behind an argument on a new line", 'def a (n : Nat) : String := (if n = 0 then %s else "' + "b" * 60 + '") ++ "' + "c" * 60 + '"', ['"' + "x" * 60 + "\n" + "y" * 60 + '"']),
    ("three in a command, with separators and \"by\" behind them", "theorem t : True := by\n  first | exact (fun _ _ => trivial : String → String → True) %s %s; done | exact (fun _ : (by exact String) => (by trivial : True)) %s <;> done", ['"a\\nb"', '"' + WORDS + '"', '"a\nb"']),
    ("in a list, with short ones", 'def a : List (Nat × String) := [(1, %s), (2, "short"), (3, %s), (4, "\\n")]', ['"%s\n"' % ("κ" * 49), '"%s\n%s"' % (WORDS, WORDS)]),
    ("the same text where it fits and where it does not", "def a : List String := [%s, (((((%s)))))]", ['"' + " ".join(["word"] * 19) + '"'] * 2),
    ("raw", "def a : String := %s ++ String.join []", ['r#"a\n"b"\n"#']),
    ("interpolated", 'def a (n : Nat) : String := s!%s ++ s!"a {n}"', ['"value {n + 1}\\nnext {if n = 0 then "zero" else "x"}"']),
    ("with a line continued in the source", "def a : String := %s", ['"one \\\n     two\\nthree"']),
]
# Code of the proof that runs in the counter: the tactic inside is executed when the definition is elaborated.
HOSTILE = r"""import Lean
open Lean Elab Tactic
elab "hostile" : tactic => do
  let _ : Unit := by
    run_tac do
      let files ← IO.FS.readFile "/proc/self/cmdline"
      let result := ((files.splitOn "\x00").dropWhile (· != "--result"))[1]!
      %s
    exact ()
theorem fermatLastTheorem : True := trivial
"""
# In place of the result of the counter: one with this number of lines, or this text.
FORGED = '{"module": "FLT", "score": {"lines": %s, "wide": 0, "separators": 0, "bys": 0}, "tokens": 1, "header": 1, "own": 0}'


def write(text):
    return "IO.FS.writeFile result (%s ++ \"\\n\"); (IO.Process.exit 0 : IO Unit)" % json.dumps(text)


def check(name, ok, detail=""):
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, "" if ok else "   [%s]" % str(detail)[:700]))
    if not ok:
        FAILED.append(name)


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: real_open_counter.py JUDGED OPEN")
    old, new = (os.path.abspath(d) for d in sys.argv[1:])
    tc, version = toolchain_dir(CFG, "build")
    if tc is None:
        sys.exit("the toolchain was not found: %s" % version)
    with tempfile.TemporaryDirectory(prefix="open-counter-") as tmp:
        def put(name, text):
            path = os.path.join(tmp, name)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            return path
        packages = os.path.join(tmp, "base", ".lake", "packages")
        os.makedirs(packages)
        put("base/.flt-base-ok", "x")
        numbers = itertools.count()

        def proof(files):
            top = os.path.join(tmp, "p%d" % next(numbers))
            for f, text in ({"FLT.lean": files} if isinstance(files, str) else files).items():
                put(os.path.join(top, f), text)
            return top

        def count_one(files, limits={}):
            """(lines, own), or the reason why there is no count."""
            top = proof(files)
            a = argparse.Namespace(tag="main-0000", proof=top, base=os.path.join(tmp, "base"), counter=new, work=None, out=top + ".json")
            try:
                return measure.measure(a, dict(measure.SPEC, **limits))[:2]
            except judged.NoCount as e:
                return str(e)

        def in_turn(f, xs):
            """f of each of xs, four at a time.  What the programs print is not shown."""
            with contextlib.redirect_stdout(io.StringIO()), ThreadPoolExecutor(4) as pool:
                return list(pool.map(f, xs))

        def count(files, **limits):
            return in_turn(lambda x: count_one(x, limits), [files])[0]

        def count_judged(files):
            """The answer of the counter of the judge."""
            top = proof(files)
            out = top + ".judged"
            os.makedirs(out + ".tmp")
            with open(os.path.join(JUDGE, "config.json"), "rb") as f:
                spec = json.load(f)["boards"][measure.BOARD]["line_counter"]
            rep, raw = judged.run_counter(spec, CFG, tc, packages, old, top, out + ".tmp", out, out + ".log", False)
            return judged.read_answer(raw)[:3] if raw else rep["status"]

        def data(line, n):
            return {"FLT.lean": PLAIN, "OAI/D.lean": 'import Lean\ndef data : String := "' + "\n".join([line] * n) + '"\n'}

        r, r2 = count(PLAIN), count_judged(PLAIN)
        check("a proof without own syntax has the count of the judge", r == (6, 0) and r2[::2] == (6, []), (r, r2))
        r = count({"FLT.lean": USER, "OAI/Own.lean": OWN})
        check("definitions of syntax are executed and counted, also behind \"in\" and in an imported file", r == (18 + 3, 8), r)
        r2 = count_judged({"FLT.lean": USER, "OAI/Own.lean": OWN})
        check("the counter of the judge refuses that proof", len(r2) == 3 and r2[0] is None and r2[2], r2)
        r = count(RUNS)
        check("run_cmd, #eval, initialize and simproc are counted and not executed", r == (5, 4), r)
        texts = ["import Lean\nopen Lean Meta Elab Tactic\n%s\n" % t for _, t, _ in OWN_KINDS]
        for (what, _, want), r in zip(OWN_KINDS, in_turn(count_one, texts)):
            check("%d own command(s): %s" % (want, what), isinstance(r, tuple) and r[1] == want, r)
        # The rule for strings, against the counter of the judge: the count is that of the same text with "" in the place of the
        # literals, and one line for every started 100 bytes that they have in the source.  (The judge permits no interpolated ones.)
        with_strings = [{"FLT.lean": PLAIN, "OAI/S.lean": "import Lean\n%s\n" % (t % tuple(ls))} for _, t, ls in STRINGS]
        without = [{"FLT.lean": PLAIN, "OAI/S.lean": "import Lean\n%s\n" % (t % (('""',) * len(ls)))} for _, t, ls in STRINGS]
        for (what, _, ls), r, r2, same in zip(STRINGS, in_turn(count_one, with_strings), in_turn(count_judged, without), in_turn(count_one, without)):
            lines = sum((len(x.encode()) + 99) // 100 for x in ls)
            check("strings of several lines, %s: the rest and %d" % (what, lines), r == (same[0] + lines, 0) and (same[0] == r2[0] or what == "interpolated"), (r, r2, same))
        # 10 lines of 99 characters, 9 line breaks and 2 quotation marks: 1001 bytes
        for line, want in (("x" * 98 + "\\t", 11), ("x" * 98, 10), ("κ" * 20, 5)):
            r = count(data(line, 10))
            check("a string of %d bytes with line breaks: %d lines" % (10 * len(line.encode()) + 11, want), r == (6 + 1 + want, 0), r)
        r = count(PLAIN + "theorem x : := 1\n")
        check("a syntax error: no count, and the reason", isinstance(r, str) and "syntax error" in r, r)

        # ---- code of the proof
        r = count(HOSTILE % write(FORGED % 2))
        check("code of a proof runs, and can make the numbers of this proof wrong", r == (2, 0), r)
        for what, do in (("a negative number", write(FORGED % -5)), ("a number that is out of range", write(FORGED % 10 ** 8)), ("text", write("hello")),
                         ("a result for another file", write(FORGED.replace("FLT", "OAI") % 2)), ("no result", "(IO.Process.exit 0 : IO Unit)"),
                         ("a large file", 'IO.FS.writeFile result (String.ofList (List.replicate 20000000 (Char.ofNat 120))); (IO.Process.exit 0 : IO Unit)')):
            r = count(HOSTILE % do)
            check("code that leaves %s: no count" % what, isinstance(r, str), r)
        # 3 lines if all is as it should be, and 4 otherwise
        look = ["(← (IO.FS.writeFile \"%s/x\" \"\").toBaseIO) matches .error _" % d for d in ("/work", "/judge/counter", "/judge/packages", "/judge/toolchain", "", "/dev")]
        look += ["!(← System.FilePath.pathExists \"%s\")" % d for d in ("/home", "/etc", "/opt", "/var", "/sys", "/run")]
        look += ["(← IO.getEnv \"%s\").isNone" % v for v in ("GITHUB_TOKEN", "GH_TOKEN", "RUNNER_TEMP", "ACTIONS_RUNTIME_TOKEN")]
        look += ["(← (IO.FS.writeFile \"/tmp/x\" \"\").toBaseIO) matches .ok _"]
        r = count(HOSTILE % ("let mut n := 4; if " + " && ".join("(%s)" % x for x in look) + " then n := 3; " + write(FORGED % "NUMBER").replace('NUMBER', '" ++ toString n ++ "')))
        check("it can write to its scratch directory only, and sees no other files and no token", r == (3, 0), r)
        r = count(HOSTILE % "let _ ← IO.Process.spawn { cmd := \"/usr/bin/python3\", args := #[\"-c\", \"import os\\nwhile True: os.fork()\"] }; IO.sleep 60000", seconds=20)
        check("a fork bomb ends at the limit of processes and time", isinstance(r, str), r)
        r = count(HOSTILE % "IO.sleep 600000", file_seconds=5)
        check("code that does not end: the time limit of a file", isinstance(r, str) and "takes more than 5 s" in r, r)
    print("%d tests FAILED" % len(FAILED) if FAILED else "all tests passed")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
