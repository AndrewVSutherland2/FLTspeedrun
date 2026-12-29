#!/usr/bin/env python3
"""
End-to-end tests of the judge.  They need Lean and the base (unlike the unit tests):

  judge/setup_base.sh BASE           (once, about 8 GB)
  judge/build_lean4export.sh         (once)
  judge/fetch_base_table.sh TABLE    (once; or regenerate with judge/base/make_base_table.sh)
  python3 -I judge/tests/e2e.py --base BASE --table TABLE --work WORK [--only NAME,...]
                                [--proof DIR --board NAME [--counter TOOLS] [--expect N] [--slow]]
                                [--skip-part1]

Part 1 (about ten minutes) builds the small trees of judge/tests/trees/ in the sandbox and
judges them.  Each must be stopped at the stage named below:

  sorry               judge, export checks: axiom sorryAx
  new_axiom           judge, export checks: new axiom
  wrong_statement     judge, export checks: the theorem's type is not the statement
  shadowed_statement  judge, export checks: the type is another constant of the same name
  escape              build: every attempt to reach the network or the rest of the machine
                      fails (then the export checks refuse the sorry)
  extra_files         source check: a lakefile and a data file are refused; and the build
                      ignores them (it uses the judge's own lakefile)
  forged_unchecked    kernels: a declaration added without the kernel's check passes the
                      export checks, with a tiny score, and is refused by every required kernel
  forged_olean        kernels: the same after the build overwrote one of its compiled files
  bomb_build          build: an honest proof by a huge kernel computation hits the time limit
  bomb_kernel         kernels: the same computation smuggled past the build gets no verdict
                      from any kernel (Lean's kernel reaches the time limit, con-ron
                      runs out of its own fuel)
The two bomb tests use a copy of config.json with limits of 45 seconds.

Part 2 (with --proof DIR and --board NAME, a complete proof tree such as proof/ of this
repository; 30 to 60 minutes) runs the whole pipeline on it and expects a valid result (with
--expect N: exactly that score on the chosen board).  On a board ranked by source tokens the
build has that board's time limit, and the count of the source check is the score given to
the judge.  A board ranked by instructions needs --counter TOOLS, a directory made by
judge/cost/setup.sh outside /home, /root, /run, /tmp and /var; two counts of one export are not
equal, so there N is met by a score that differs from it by at most 0.5%.  A board ranked by lines
needs --counter DIR as well, a directory made by judge/lines/setup.sh.  If the board has a base of
its own, BASE and TABLE are those of that base (FLT_JUDGE_BOARD=NAME for the three scripts above),
--skip-part1 is needed, because the small trees are for the base of the season, and --slow is not possible.
It then changes the export after the build in two ways (a literal of a base declaration:
refused by the export checks; one line of the theorem's own proof: refused by the kernels)
and changes the source in three ways that the source check must refuse (a line of 101
characters, an unused file, a file that is not Lean).  With --slow it also rebuilds the proof twice with a changed entry
module: once depending on native_decide (refused by the export checks: Lean 4.34 turns
each native_decide into an axiom of its own) and once declaring a constant under the
name of a base declaration (refused by the export checks: differs from the base).

Exit status 0 if every expectation holds.  WORK receives one directory per case.
"""
import argparse, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
TREES = os.path.join(HERE, "trees")
sys.path.insert(0, JUDGE)
from cfg import board_of, for_board
FAILED = []; COUNT = [0]
with open(os.path.join(JUDGE, "config.json"), encoding="utf-8") as _f:
    REQUIRED = len(json.load(_f)["judging"]["kernels"])      # number of required kernels


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:700] + "]") if not ok else ""), flush=True)
    if not ok:
        FAILED.append(name)


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, **kw)


def load(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


class Env:
    def __init__(self, a):
        self.base = os.path.abspath(a.base); self.table = os.path.abspath(a.table); self.work = os.path.abspath(a.work)
        self.jobs = a.jobs
        os.makedirs(self.work, exist_ok=True)

    def config(self, name, **limits):
        """A copy of config.json with other limits."""
        cfg = load(os.path.join(JUDGE, "config.json"))
        cfg["limits"].update(limits)
        path = os.path.join(self.work, name)
        with open(path, "w") as f:
            json.dump(cfg, f, indent=2)
        return path

    def build(self, case, proof, config=None, keep=False, board=None):
        out = os.path.join(self.work, case)
        shutil.rmtree(out, ignore_errors=True)
        cmd = ["sh", os.path.join(JUDGE, "build_export.sh"), "--proof", proof, "--base", self.base, "--out", out]
        if board:
            cmd += ["--board", board]
        if self.jobs:
            cmd += ["--jobs", self.jobs]
        if config:
            cmd += ["--config", config]
        if keep:
            cmd.append("--keep-work")
        p = run(cmd)
        return p.returncode, load(os.path.join(out, "build.json")), out

    def judge(self, case, export, config=None, board="main", current="none", keep_going=False, tokens=None, counter=None, opened=None,
              line_report=None, current_tokens=None):
        out = os.path.join(self.work, case, "judge")
        shutil.rmtree(out, ignore_errors=True)
        cmd = [sys.executable, "-I", os.path.join(JUDGE, "judge.py"), "verify", "--export", export, "--base-table", self.table,
               "--current-record", current, "--board", board, "--out", out]
        if tokens is not None:
            cmd += ["--tokens", str(tokens)]
        if counter:
            cmd += ["--counter", counter]
        if line_report:
            cmd += ["--line-report", line_report]
            build = os.path.join(os.path.dirname(export), "build.json")
            cmd += ["--build-json", build] if os.path.exists(build) else []
        if current_tokens is not None:
            cmd += ["--current-tokens", str(current_tokens)]
        if opened:
            cmd += ["--opened", opened]
        if config:
            cmd += ["--config", config]
        if keep_going:
            cmd.append("--keep-going")
        p = run(cmd)
        return p.returncode, load(os.path.join(out, "verdict.json"))

    def lines(self, case, proof, board, counter, config=None):
        """The report of judge/lines/measure.py on a proof directory, for judge()."""
        out = os.path.join(self.work, case, "lines.json")
        os.makedirs(os.path.dirname(out), exist_ok=True)
        p = run([sys.executable, "-I", os.path.join(JUDGE, "lines", "measure.py"), "--board", board, "--proof", proof, "--base", self.base,
                 "--counter", counter, "--out", out] + (["--config", config] if config else []))
        return p.returncode, load(out), out

    def source(self, repo, *opts):
        out = os.path.join(repo, "source.json")
        if "--proof-dir" not in opts:
            opts = ("--proof-dir", "proof") + tuple(opts)
        p = run([sys.executable, "-I", os.path.join(JUDGE, "check_source.py"), "--repo", repo, "--json", out] + list(opts))
        return p.returncode, load(out)


def as_repo(work, name, tree, proof_dir="proof", adopt=False):
    """A directory laid out as check_source.py --extract writes one: the tree as proof/, the judge's
    Lake files, and the metadata file under the name submission.json."""
    repo = os.path.join(work, name)
    shutil.rmtree(repo, ignore_errors=True)
    shutil.copytree(tree, os.path.join(repo, proof_dir), ignore=shutil.ignore_patterns(".lake"))
    cfg = load(os.path.join(JUDGE, "config.json"))
    cfg = for_board(cfg, board_of(cfg, proof_dir))
    for f in cfg["build"]["project_files"]:
        dst = os.path.join(repo, proof_dir, f)
        if not os.path.exists(dst) or adopt:      # adopt: the tree under test may carry older copies
            shutil.copyfile(os.path.join(JUDGE, cfg["project_dir"], f), dst)
    with open(os.path.join(repo, "submission.json"), "w") as f:
        json.dump({"submitter": "End-to-end test", "models": [], "summary": "A test."}, f)
    return repo


# What the counter says to the examples of judge/lines/test/ex: a rule and a line, or None if they are counted.  h2d_forge and
# i1_forge_code are proofs for Lean, and print a count of 1 line if a counter runs the code in them.
EXAMPLES = {"h10_eval": ("command", 2), "h11_export": None, "h1_open": ("comment", 5), "h1_open_clean": ("comment", 5), "h2_in_exec": ("command", 2), "h2b_in_thm": None,
            "h2c_ax": ("command", 3), "h2d_forge": ("comment", 5), "h2e_inspect": ("comment", 5), "h3_ws_string": ("layout", 2), "h4_rawstr": None, "h4_wsdata": ("string", 6),
            "h5_hiding": None, "h6_trace": ("name", 8), "h7_lrat": ("syntax", 2), "h8_exit": ("string", 4), "h9_focus": None, "i1_forge_code": ("comment", 4),
            "i2_eval_code": ("command", 2), "i3_runtac_code": ("syntax", 3), "i4_elab_code": ("command", 2), "j1_dash": ("comment", 3), "j2_block": ("comment", 2),
            "j3_doc": ("comment", 2), "j4_string": ("string", 3), "j5_char": ("string", 2), "j6_quoted_name": ("name", 2), "j8_attr_name": ("open", 4), "j9_export": ("open", 5),
            "k1_ok": None}


def line_rules(env, board, counter):
    """The compiled counter (judge/lines/counter/FltLines.lean) on small files: the same count whatever the layout and
    the names, and the rules of the source."""
    cfg = load(os.path.join(JUDGE, "config.json"))
    small, slow = (os.path.join(env.work, n) for n in ("config-small.json", "config-slow.json"))
    cfg["boards"][board]["line_counter"]["plausible"] = {"min_lines": 1, "min_tokens": 1, "tokens_percent": 10**9, "tokens_per_line": 10**9}
    with open(small, "w") as f:
        json.dump(cfg, f)
    cfg["boards"][board]["line_counter"].update(file_seconds=0)
    with open(slow, "w") as f:
        json.dump(cfg, f)

    def count(case, text, config=small):
        d = os.path.join(env.work, "lines_" + case, "proof")
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, "FLT.lean"), "w", encoding="utf-8") as f:
            f.write("import Mathlib\n" + text)
        return env.lines("lines_" + case, d, board, counter, config)[:2]

    plain = "theorem foo (a b : Nat) (h : a = b) : b = a := by\n  have k := h\n  symm\n  exact k\n"
    dense = "/-- Text. -/ theorem f (x y : Nat) (p : x = y) : y = x := by have q := p; symm; exact q -- text\n"
    r = [count("plain", plain), count("dense", dense)]
    check("lines: neither the layout nor the names nor comments change the count (%s lines, %s tokens)" % (r[0][1].get("lines"), r[0][1].get("tokens")),
          all(rc == 0 and x["ok"] for rc, x in r) and r[0][1]["lines"] == r[1][1]["lines"], r)
    for case, text, rule, line in (
            ("deriving", "\nstructure S where\n  x : Nat\n  deriving Repr\n", "deriving", 5), ("attribute", "@[term_parser] def x := 1\n", "attribute", 2),
            ("option", "set_option doc.verso true\n", "option", 2), ("nested", "set_option autoImplicit true in\ntheorem x : True := trivial\n", "option", 2),
            ("quotation", "def x := `Nat.add\n", "quotation", 2), ("panic", "def x : Nat := panic! \"x\"\n", "syntax", 2),
            ("raw", "def x := raw\N{MATHEMATICAL LEFT WHITE SQUARE BRACKET} 1 \N{MATHEMATICAL RIGHT WHITE SQUARE BRACKET}\n", "syntax", 2),
            ("parse", "theorem x : True := := trivial\n", "syntax", 2), ("name", "def %s := 1\n" % ("x" * 101), "name", 2), ("comment", "theorem x : 2/- a -/1 = 2 := rfl\n", "comment", 2),
            ("in", "example : True := by\n  run_tac (throwError \"x\" : Lean.Elab.Tactic.TacticM Unit)\n  trivial\nin open Nat\n", "syntax", 3)):
        rc, x = count(case, text)
        got = [(v["rule"], v["line"]) for v in x.get("violations", [])]
        check("lines: %s: refused with the rule and the line" % case, rc == 0 and not x["ok"] and (rule, line) in got, (rc, x.get("violations"), x.get("error")))
    # Commands that define syntax, run code or register it, and those that begin with #: by their kind, wherever they stand.
    for k, text in enumerate(("notation \"x\" => 1", "local infixl:65 \" +++ \" => Nat.add", "open Nat in\nscoped prefix:max \"x\" => Nat.succ", "syntax \"x\" : term", "macro \"x\" : term => `(1)",
                              "macro_rules | `(1) => `(2)", "elab \"x\" : term => return .bvar 0", "declare_syntax_cat x", "simproc x (1) := fun _ => return .continue", "simproc_decl x (1) := fun _ => return .continue",
                              "initialize pure ()", "run_cmd pure ()", "run_meta pure ()", "register_option x : Nat := { defValue := 1 }", "#eval 1", "#check 1", "#print Nat", "#synth Inhabited Nat",
                              "#guard_msgs in\ntheorem x : True := trivial", "#adaptation_note /-- x -/", "theorem x : True := by\n  #adaptation_note /-- x -/\n  trivial", "def x := #adaptation_note 1")):
        rc, x = count("command%d" % k, text + "\n")
        check("lines: %s: refused by its kind" % ascii(text), rc == 0 and x["error"] is None and not x["ok"] and x["violations"][0]["rule"] in ("command", "syntax"), (rc, x.get("violations"), x.get("error")))
    for case, text in (("a comment without an end", "theorem x : True := trivial\n/- a"), ("a string without an end", "def x := \"a\n")):
        rc, x = count(case.replace(" ", "_"), text)
        check("lines: %s: refused" % case, rc == 0 and x["error"] is None and not x["ok"] and x["violations"], (rc, x))
    # A word of such a command is permitted as a name.  An attribute that is not on the list is refused.
    for case, good, text in (("name", True, "theorem List.prefix_x («prefix» : Nat) : «prefix» = «prefix» := rfl\n"),
                       ("simproc", False, "attribute [local simproc] Nat.divisors_ofNat\ntheorem x : True := trivial\n")):
        rc, x = count("word_" + case, text)
        check("lines: %s: %s" % (case, "permitted" if good else "refused"), rc == 0 and x["error"] is None and x["ok"] is good and x["counts"] == ({} if good else {"attribute": 1, "syntax": 1}), (rc, x))
    # The examples: hidden comments, strings and code.  Code of a submission must not run in the counter.
    top = os.path.join(JUDGE, "lines", "test", "ex")
    check("lines: every example has its expectation", sorted(os.listdir(top)) == sorted(EXAMPLES), sorted(set(os.listdir(top)) ^ set(EXAMPLES)))
    for case, want in sorted(EXAMPLES.items()):
        rc, x, _ = env.lines("lines_ex_" + case, os.path.join(top, case), board, counter, small)
        got = [(v["rule"], v["line"]) for v in x["violations"]][:1]
        check("lines: example %s: %s" % (case, "refused, and no number" if want else "counted"), rc == 0 and x["error"] is None and x["ok"] == (want is None)
              and got == ([want] if want else []) and (x["lines"] is None) == (x["tokens"] is None) == (want is not None), (rc, x))
    # The build prints a warning for an open with two readings, which the judge refuses.
    rc, b, _ = env.build("ambiguous", os.path.join(top, "h2d_forge"), board=board)
    warned = (b or {}).get("refused_warnings") or []
    check("lines: an open with two readings: the build says so, with the line", len(warned) == 1 and warned[0].startswith("linter.ambiguousOpen: FLT.lean:4:"), (rc, warned))
    rc, x = count("tiny", plain, None)
    check("lines: a count of a few lines: an error, and no number", rc == 0 and not x["ok"] and x["lines"] is None and "not plausible" in (x["error"] or ""), (rc, x))
    rc, x = count("slow", plain, slow)
    check("lines: the time limit for a file: an error, and no number", rc == 0 and not x["ok"] and x["lines"] is None
          and "more than 0 s" in (x["error"] or ""), (rc, x))


def reasons(v):
    return " | ".join(v.get("reasons") or [])


def refused_by_export_checks(env, case, needle):
    rc, b, out = env.build(case, os.path.join(TREES, case))
    check("%s: builds and exports" % case, rc == 0 and b.get("ok"), b.get("reason"))
    rc, v = env.judge(case, os.path.join(out, "export.ndjson"))
    check("%s: refused by the export checks (%s); no kernel is run" % (case, needle),
          rc == 1 and v.get("verdict") == "invalid" and v["checks"] == {"export": "fail", "kernels": "not-run"} and needle in reasons(v),
          (rc, v.get("verdict"), v.get("checks"), reasons(v)))
    return out


def refused_by_kernels(env, case):
    rc, b, out = env.build(case, os.path.join(TREES, case))
    check("%s: builds and exports" % case, rc == 0 and b.get("ok"), b.get("reason"))
    rc, v = env.judge(case, os.path.join(out, "export.ndjson"), keep_going=True)
    check("%s: passes the export checks with a score of %s" % (case, v.get("score")),
          v.get("checks", {}).get("export") == "pass" and isinstance(v.get("score"), int) and v["score"] < 10000, v.get("checks"))
    results = {k["id"]: k["result"] for k in v.get("kernels", [])}
    check("%s: every required kernel refuses it %s" % (case, results),
          rc == 1 and v.get("verdict") == "invalid" and not v.get("valid") and len(results) == REQUIRED
          and all(r == "fail" for r in results.values()), (rc, v.get("verdict"), reasons(v)))


def part1(env, only):
    want = lambda n: not only or n in only
    if want("sorry"):
        refused_by_export_checks(env, "sorry", "axiom sorryAx is not permitted")
    if want("new_axiom"):
        refused_by_export_checks(env, "new_axiom", "new axiom cheat")
    if want("wrong_statement"):
        refused_by_export_checks(env, "wrong_statement", "whose type is the constant FermatLastTheorem")
    if want("shadowed_statement"):
        refused_by_export_checks(env, "shadowed_statement", "whose type is the constant FermatLastTheorem")
    if want("escape"):
        out = refused_by_export_checks(env, "escape", "axiom sorryAx is not permitted")
        log = open(os.path.join(out, "build.log"), encoding="utf-8", errors="replace").read()
        probes = re.findall(r"PROBE ([^:]+): (failed|SUCCEEDED)", log)
        check("escape: all %d probes failed (network, files outside the workspace, writes, environment)" % len(probes),
              len(probes) == 9 and all(r == "failed" for _, r in probes), probes)
    if want("extra_files"):
        repo = as_repo(env.work, "extra_files_repo", os.path.join(TREES, "extra_files"))
        rc, r = env.source(repo)
        errs = " | ".join(r.get("errors", []))
        check("extra_files: the source check refuses the lakefile and the data file",
              rc == 1 and "proof/lakefile.lean: not a permitted file" in errs and "proof/data.bin: not a permitted file" in errs
              and "proof/lakefile.toml belongs to the judge" in errs, errs)
        rc, b, out = env.build("extra_files", os.path.join(TREES, "extra_files"), keep=True)
        ws = os.path.join(out, "work", "ws")
        same = open(os.path.join(ws, "lakefile.toml"), "rb").read() == open(os.path.join(JUDGE, "project", "lakefile.toml"), "rb").read()
        check("extra_files: the build copies only FLT.lean and uses the judge's lakefile",
              rc == 0 and b.get("source", {}).get("files") == 1 and same
              and sorted(f for f in os.listdir(ws) if not f.startswith(".")) == ["FLT.lean", "lake-manifest.json", "lakefile.toml", "lean-toolchain"],
              (b.get("reason"), os.listdir(ws)))
        shutil.rmtree(os.path.join(out, "work"), ignore_errors=True)
    if want("forged_unchecked"):
        refused_by_kernels(env, "forged_unchecked")
    if want("forged_olean"):
        refused_by_kernels(env, "forged_olean")
    if want("bomb_build"):
        cfg = env.config("config-bomb.json", build_export_seconds=45, kernel_seconds=45)
        t = time.time()
        rc, b, out = env.build("bomb_build", os.path.join(TREES, "bomb_build"), config=cfg)
        check("bomb_build: the build is stopped at its time limit (%.0f s) and no export exists" % (time.time() - t),
              rc == 1 and b.get("stage") == "build" and b.get("build", {}).get("status") == "timeout"
              and "did not finish within 45 s" in (b.get("reason") or "") and not os.path.exists(os.path.join(out, "export.ndjson")), b.get("reason"))
    if want("bomb_kernel"):
        cfg = env.config("config-bomb.json", build_export_seconds=45, kernel_seconds=45)
        rc, b, out = env.build("bomb_kernel", os.path.join(TREES, "bomb_kernel"), config=cfg)
        check("bomb_kernel: builds within the limit and exports", rc == 0 and b.get("ok"), b.get("reason"))
        rc, v = env.judge("bomb_kernel", os.path.join(out, "export.ndjson"), config=cfg, keep_going=True)
        results = {k["id"]: k["result"] for k in v.get("kernels", [])}
        check("bomb_kernel: passes the export checks (score %s); no kernel reaches a verdict %s" % (v.get("score"), results),
              rc == 1 and v.get("verdict") == "invalid" and v.get("checks", {}).get("export") == "pass" and len(results) == REQUIRED
              and results.get("lean") == "timeout" and all(r in ("timeout", "error") for r in results.values()),
              (rc, v.get("verdict"), reasons(v)))


def part2(env, a):
    cfg = load(os.path.join(JUDGE, "config.json"))
    proof_dir = cfg["boards"][a.board]["proof_dir"]
    proof = os.path.abspath(a.proof)
    repo = as_repo(env.work, "proof_repo", proof, proof_dir, adopt=True)
    rc, r = env.source(repo, "--proof-dir", proof_dir)
    check("proof: the source check passes %s" % (r.get("stats"),), rc == 0 and r.get("ok"), r.get("errors"))
    # the score of a board ranked by source tokens is the count of the source check
    tokens = (r.get("stats") or {}).get("tokens") if cfg["boards"][a.board]["ranked"] == "tokens" else None
    counted = cfg["boards"][a.board]["ranked"] == "instructions"
    counter = a.counter if counted else None
    # the export of a board with a base of its own can be judged on that board only
    own = {"board": a.board} if cfg["boards"][a.board].get("base") else {}
    line_report = None
    if cfg["boards"][a.board]["ranked"] == "lines":
        rc, lr, line_report = env.lines("proof_lines", os.path.join(repo, proof_dir), a.board, a.counter)
        check("proof: %s lines, %s tokens, and the rules of the board are met" % (lr.get("lines"), lr.get("tokens")),
              rc == 0 and lr.get("ok"), (rc, lr.get("counts"), lr.get("problem"), lr.get("error"), lr.get("violations")))
        own["line_report"] = line_report
        line_rules(env, a.board, a.counter)
    # three changes of the source that the source check must refuse
    for what, change, needle in [
            ("a line of 101 characters", lambda d: open(os.path.join(d, "FLT.lean"), "a").write("-- " + "x" * 98 + "\n"), "line of 101 characters"),
            ("an unused file", lambda d: open(os.path.join(d, "OAI", "Unused.lean"), "w").write("def unused := 1\n"), "is not imported"),
            ("a file that is not Lean", lambda d: open(os.path.join(d, "notes.pdf"), "wb").write(b"%PDF"), "not a permitted file")]:
        bad = as_repo(env.work, "proof_bad_repo", os.path.join(repo, proof_dir), proof_dir)
        os.makedirs(os.path.join(bad, proof_dir, "OAI"), exist_ok=True)
        change(os.path.join(bad, proof_dir))
        rc, r2 = env.source(bad, "--proof-dir", proof_dir)
        check("proof with %s: refused by the source check" % what, rc == 1 and needle in " | ".join(r2.get("errors", [])), r2.get("errors"))
    shutil.rmtree(os.path.join(env.work, "proof_bad_repo"), ignore_errors=True)
    # the whole pipeline
    rc, b, out = env.build("proof", proof, board=a.board)
    check("proof: builds and exports (build %s s, export %s s, limit %s s)"
          % (b.get("seconds", {}).get("build"), b.get("seconds", {}).get("export"),
             (b.get("build", {}).get("limits") or {}).get("seconds")),
          rc == 0 and b.get("ok"), b.get("reason"))
    export = os.path.join(out, "export.ndjson")
    rc, v = env.judge("proof", export, board=a.board, tokens=tokens, counter=counter, line_report=line_report)
    check("proof: valid on board %s with score %s (main %s, total %s)"
          % (a.board, v.get("score"), (v.get("main") or {}).get("score"), (v.get("total") or {}).get("score")),
          rc == 0 and v.get("verdict") == "record" and v.get("valid") and all(k["result"] == "pass" for k in v["kernels"])
          and (a.expect is None or 1000 * abs(v.get("score") - a.expect) <= (5 * a.expect if counted else 0)), (rc, v.get("verdict"), reasons(v)))
    if rc == 0:
        rc, v2 = env.judge("proof_not_better", export, board=a.board, current=str(v["score"]), tokens=tokens, counter=counter,
                           line_report=line_report, current_tokens=v.get("tokens") if line_report else None,
                           opened="2027-01-01T00:00:00Z")      # a second count may be smaller, but not by 0.5%
        check("proof: not a record against its own score; no kernel is run",
              rc == 1 and v2.get("verdict") == "not-a-record" and v2.get("kernels") == [], (rc, v2.get("verdict")))
    # the export changed after the build
    lines = open(export, "rb").read().split(b"\n")
    k = next(i for i, l in enumerate(lines) if b'"natVal":"' in l)
    t1 = os.path.join(env.work, "tampered_base.ndjson")
    changed = list(lines); changed[k] = re.sub(rb'"natVal":"(\d+)"', lambda m: b'"natVal":"%d"' % (int(m.group(1)) + 1), lines[k])
    open(t1, "wb").write(b"\n".join(changed))
    os.makedirs(os.path.join(env.work, "tampered_base"), exist_ok=True)
    rc, v = env.judge("tampered_base", t1, **own)
    check("export with a literal of a base declaration changed: refused by the export checks",
          rc == 1 and v.get("verdict") == "invalid" and "has the name of a base declaration but differs" in reasons(v), reasons(v))
    os.remove(t1)
    # the proof term of the theorem itself: change its outermost node so that it stays well-formed
    # and still uses everything it used, but no longer type-checks (function and argument of an
    # application are exchanged; a lambda binds a variable of the theorem's own type)
    name = next(int(l[6:l.index(b",")]) for l in lines if l.endswith(b'{"pre":0,"str":"%s"}}' % cfg["theorem"].encode()))
    thm = next(i for i, l in enumerate(lines) if l.startswith(b'{"thm":') and b'"name":%d,' % name in l)
    value = int(re.search(rb'"value":(\d+)', lines[thm]).group(1))
    stmt = int(re.search(rb'"type":(\d+)', lines[thm]).group(1))
    pos = next(i for i in range(thm, 0, -1) if lines[i].endswith(b',"ie":%d}' % value) or lines[i].startswith(b'{"ie":%d,' % value))
    changed = list(lines)
    m = re.fullmatch(rb'\{"app":\{"arg":(\d+),"fn":(\d+)\},"ie":(\d+)\}', lines[pos])
    m2 = re.fullmatch(rb'(\{"ie":\d+,"lam":\{"binderInfo":"\w+","body":\d+,"name":\d+,"type":)(\d+)(\}\})', lines[pos])
    if m:
        changed[pos] = b'{"app":{"arg":%s,"fn":%s},"ie":%s}' % (m.group(2), m.group(1), m.group(3))
    elif m2:
        changed[pos] = m2.group(1) + b"%d" % stmt + m2.group(3)
    if m or m2:
        t2 = os.path.join(env.work, "tampered_proof.ndjson")
        open(t2, "wb").write(b"\n".join(changed))
        os.makedirs(os.path.join(env.work, "tampered_proof"), exist_ok=True)
        rc, v = env.judge("tampered_proof", t2, **own)
        results = {x["id"]: x["result"] for x in v.get("kernels", [])}
        check("export with the theorem's proof term changed: passes the export checks, refused by the kernels %s" % results,
              rc == 1 and v.get("verdict") == "invalid" and v["checks"]["export"] == "pass" and results.get("lean") == "fail", reasons(v))
        os.remove(t2)
    else:
        print("SKIP  the theorem's value is neither an application nor a lambda; no proof-term tampering test")
    if a.slow:
        for case, extra, needle in [
                ("native_decide", "theorem e2e_two_plus_two : (2 : Nat) + 2 = 4 := by native_decide\n",
                 "_native.native_decide"),
                ("base_name", "def Lake.ArgList : Nat := 0\n\ntheorem e2e_two_plus_two : Lake.ArgList = 0 := rfl\n",
                 "Lake.ArgList has the name of a base declaration but differs")]:
            tree = os.path.join(env.work, case + "_tree")
            shutil.rmtree(tree, ignore_errors=True)
            shutil.copytree(proof, tree, ignore=shutil.ignore_patterns(".lake"))
            os.makedirs(os.path.join(tree, "FLT"), exist_ok=True)
            text = open(os.path.join(tree, "FLT.lean"), encoding="utf-8").read()
            open(os.path.join(tree, "FLT", "E2EOrig.lean"), "w", encoding="utf-8").write(
                re.sub(r"\bfermatLastTheorem\b", "fermatLastTheoremE2EOrig", text))
            open(os.path.join(tree, "FLT.lean"), "w", encoding="utf-8").write(
                "import FLT.E2EOrig\n\n" + extra + "\ntheorem fermatLastTheorem : FermatLastTheorem :=\n"
                "  And.right ⟨e2e_two_plus_two, fermatLastTheoremE2EOrig⟩\n")
            rc, b, out = env.build(case, tree)
            check("%s: builds and exports" % case, rc == 0 and b.get("ok"), b.get("reason"))
            rc, v = env.judge(case, os.path.join(out, "export.ndjson"))
            check("%s: refused by the export checks (%s)" % (case, needle),
                  rc == 1 and v.get("verdict") == "invalid" and v["checks"]["export"] == "fail" and needle in reasons(v), reasons(v))
            shutil.rmtree(tree, ignore_errors=True)
            if os.path.exists(os.path.join(out, "export.ndjson")):
                os.remove(os.path.join(out, "export.ndjson"))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", required=True); ap.add_argument("--table", required=True); ap.add_argument("--work", required=True)
    ap.add_argument("--only", help="comma-separated names of part 1 (default: all)")
    ap.add_argument("--jobs", help="LEAN_NUM_THREADS for the builds")
    ap.add_argument("--proof"); ap.add_argument("--board"); ap.add_argument("--expect", type=int)
    ap.add_argument("--counter", metavar="TOOLS"); ap.add_argument("--slow", action="store_true"); ap.add_argument("--skip-part1", action="store_true")
    a = ap.parse_args()
    if a.proof and not a.board:
        ap.error("--proof needs --board (main, axioms, tokens, cost or lines)")
    if a.board in ("cost", "lines") and not a.counter:
        ap.error("--board %s needs --counter" % a.board)
    if a.board == "lines" and (a.slow or not a.skip_part1):
        ap.error("--board lines needs --skip-part1 and is not possible with --slow")
    env = Env(a)
    if not a.skip_part1:
        part1(env, set(a.only.split(",")) if a.only else None)
    if a.proof:
        part2(env, a)
    print()
    print("%d of %d checks FAILED" % (len(FAILED), COUNT[0]) if FAILED else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
