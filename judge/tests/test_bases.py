#!/usr/bin/env python3
"""Tests for the bases of the boards (judge/cfg.py for_board, config.json "bases"): every program and
every shell script takes the toolchain, the files and the hashes of the base of the board it is told,
and nothing of the other base.  No Lean needed.

  python3 -I judge/tests/test_bases.py
"""
import copy, hashlib, json, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import cfg as config

CFG, SHA = config.load()
TMP = tempfile.mkdtemp(prefix="bases-test-")
FAILED = []; COUNT = [0]


def check(name, ok, detail=""):
    COUNT[0] += 1
    print("%s  %s%s" % ("PASS" if ok else "FAIL", name, ("   [" + str(detail)[:600] + "]") if not ok else ""))
    if not ok:
        FAILED.append(name)


def put(name, data):
    p = os.path.join(TMP, name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "wb") as f:
        f.write(data if isinstance(data, bytes) else (data if isinstance(data, str) else json.dumps(data)).encode("utf-8"))
    return p


def run(*argv, env=None, cwd=TMP):
    p = subprocess.run(list(argv), capture_output=True, cwd=cwd, env={"PATH": os.environ["PATH"], "HOME": TMP, **(env or {})})
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def cfg_py(*argv):
    return run(sys.executable, "-I", os.path.join(JUDGE, "cfg.py"), *argv)


def other_base():
    """A configuration with a board "extra" on a base "other", which has a value of its own for everything."""
    c = copy.deepcopy(CFG)
    base = {k: copy.deepcopy(CFG[k]) for k in config.BASE_SECTIONS}
    base.update(project_dir="elsewhere/project", modules="elsewhere/modules.txt")
    base["build"].update(toolchain="leanprover/lean4:v0.0.1", lean_version="0.0.1", lean_githash="1" * 40)
    base["judging"].update(toolchain="leanprover/lean4:v0.0.2", lean_version="0.0.2", lean_githash="2" * 40)
    base["base_table"]["sha256"] = "3" * 64
    base["challenge"].update(export="elsewhere/challenge.ndjson", sha256="4" * 64)
    c["bases"] = {"other": base}
    c["boards"]["extra"] = {"name": "Extra", "proof_dir": "proof-extra", "release_tag_prefix": "extra-", "ranked": "result",
                            "unit": "canonical bytes", "description": "a board of the tests", "base": "other"}
    return c


def test_for_board():
    c = other_base(); before = copy.deepcopy(c)
    x = config.for_board(c, "extra")
    check("for_board: every section of the base is that of the board's base",
          all(x[k] is c["bases"]["other"][k] for k in config.BASE_SECTIONS))
    check("for_board: everything else is common", all(x[k] is c[k] for k in c if k not in config.BASE_SECTIONS))
    check("for_board: the configuration itself is left as it is", c == before)
    old = [b for b in CFG["boards"] if "base" not in CFG["boards"][b]]
    check("for_board: the four boards of the season, and no board, have the base at the top of the file",
          set(old) >= {"main", "axioms", "tokens", "cost"} and all(config.for_board(c, b) is c for b in old + [None]), old)
    for name, change in (("a base that is not there", lambda c: c["bases"].clear()),
                         ("no table of bases", lambda c: c.pop("bases")),
                         ("a base without a section", lambda c: c["bases"]["other"].pop("challenge")),
                         ("a base with an unknown section", lambda c: c["bases"]["other"].update(limits={}))):
        bad = other_base(); change(bad)
        try:
            config.for_board(bad, "extra"); refused = False
        except ValueError:
            refused = True
        check("for_board: %s is refused, and nothing is taken from the other base" % name, refused)
    check("for_board: the bases of config.json are complete",
          all(config.for_board(CFG, b) for b in CFG["boards"]) and all(set(v) == set(config.BASE_SECTIONS)
                                                                       for v in CFG.get("bases", {}).values()))
    used = {v["base"] for v in CFG["boards"].values() if "base" in v}
    check("config.json: every base is used by a board", used == set(CFG.get("bases", {})), used)


def test_cfg_py():
    c = put("config.json", other_base())
    for argv, want in (((), "4.34.1"), (("--board", "main"), "4.34.1"), (("--board", "extra"), "0.0.1")):
        rc, out, err = cfg_py("--config", c, *argv, "build.lean_version")
        check("cfg.py %s build.lean_version" % " ".join(argv), rc == 0 and out == want + "\n", (rc, out, err))
    rc, out, err = cfg_py("--config", c, "--board", "nothing", "build.lean_version")
    check("cfg.py: an unknown board is refused", rc == 1 and out == "" and "no such board" in err, (rc, out, err))
    check("cfg.py --board-of", [cfg_py("--config", c, "--board-of", d)[1] for d in ("proof", "proof-extra", "proof-cost", "x")]
          == ["main\n", "extra\n", "cost\n", "\n"])
    check("cfg.py --sha256 is that of the file", cfg_py("--sha256")[1] == SHA + "\n")
    lib = ". %s/lib.sh; cfg build.lean_version; cfg challenge.sha256" % JUDGE
    for env, want in (({}, "4.34.1\n%s\n" % CFG["challenge"]["sha256"]), ({"FLT_JUDGE_BOARD": "tokens"}, "4.34.1\n%s\n" % CFG["challenge"]["sha256"]),
                      ({"FLT_JUDGE_BOARD": "extra"}, "0.0.1\n" + "4" * 64 + "\n")):
        rc, out, err = run("sh", "-c", lib, env={"HERE": JUDGE, "FLT_JUDGE_CONFIG": c, **env})
        check("lib.sh: cfg with %s" % (env or "no board"), rc == 0 and out == want, (rc, out, err))


def test_files():
    """The files of each base are those that config.json names, and they agree with one another."""
    import tomllib
    for name, c in [("the base of the season", CFG)] + sorted(CFG.get("bases", {}).items()):
        path = lambda rel: os.path.join(JUDGE, *rel.split("/"))
        project = {f: open(os.path.join(path(c["project_dir"]), f), encoding="utf-8").read() for f in c["build"]["project_files"]}
        check("%s: lean-toolchain is the build toolchain" % name, project["lean-toolchain"].strip() == c["build"]["toolchain"]
              and c["build"]["toolchain"].endswith(":v" + c["build"]["lean_version"]))
        manifest = json.loads(project["lake-manifest.json"])
        check("%s: the packages of the manifest are those of config.json" % name, {p["name"]: p["rev"] for p in manifest["packages"]}
              == {p["name"]: p["rev"] for p in c["build"]["packages"]})
        lakefile = tomllib.loads(project["lakefile.toml"])
        check("%s: the lakefile requires Mathlib at the revision of config.json" % name, [(r["name"], r["rev"]) for r in lakefile["require"]]
              == [("mathlib", c["build"]["packages"][0]["rev"])])
        check("%s: the lakefile names the file that it is" % name, "(judge/%s/lakefile.toml)" % c["project_dir"] in project["lakefile.toml"])
        with open(path(c["modules"]), "rb") as f:
            raw = f.read()
        check("%s: the list of the modules" % name, hashlib.sha256(raw).hexdigest() == c["base_table"]["modules_sha256"]
              and len(raw.split()) == len(set(raw.split())) == c["base_table"]["modules"])
        with open(path(c["challenge"]["export"]), "rb") as f:
            raw = f.read()
        meta = json.loads(raw.split(b"\n", 1)[0])["meta"]
        check("%s: the challenge export, made by the build toolchain in the format of config.json" % name,
              hashlib.sha256(raw).hexdigest() == c["challenge"]["sha256"] and len(raw) == c["challenge"]["bytes"]
              and meta["format"]["version"] == c["export"]["format"] and meta["lean"]["githash"] == c["build"]["lean_githash"], meta)
        ids = [k["id"] for k in c["judging"]["kernels"]]
        check("%s: Lean's kernel first, and con-ron" % name, ids[:2] == ["lean", "con-ron"]
              and not set(ids) & {k["id"] for k in c["judging"]["optional_kernels"]}, ids)
    options = lambda c: tomllib.load(open(os.path.join(JUDGE, c["project_dir"], "lakefile.toml"), "rb"))["leanOptions"]
    lines = config.for_board(CFG, "lines")
    check("the board lines is built with meta.restrict, the other boards as before", options(lines) == {"autoImplicit": False, "meta": {"restrict": True}}
          and options(CFG) == {"autoImplicit": False}, options(lines))
    urls = [c["base_table"]["url"] for c in [CFG] + list(CFG["bases"].values())]
    check("each base has a base table of its own", len(set(urls)) == len(urls))


def test_programs():
    """The programs that are told a board use its base."""
    lines = config.for_board(CFG, "lines")
    sys.path.insert(0, JUDGE)
    import build_export, check_source, fltscore
    meta = lambda b: fltscore.expected_meta(fltscore.load_config(config.CONFIG, b))
    check("fltscore: the first line of an export is that of the base of the board", meta("lines")["lean"]["version"] == lines["build"]["lean_version"]
          and meta("lines")["format"]["version"] == "3.2.0" and meta("main") == meta(None) and meta("main")["format"]["version"] == "3.1.0")
    proof = os.path.join(TMP, "stage", "proof"); put("stage/proof/FLT.lean", "import Mathlib\n"); put("stage/proof/lakefile.toml", "# of the submission\n")
    for board in ("main", "lines"):
        ws = os.path.join(TMP, "stage", board); os.makedirs(ws); c = config.for_board(CFG, board)
        build_export.stage(proof, ws, c)
        same = [open(os.path.join(ws, f), "rb").read() == open(os.path.join(JUDGE, c["project_dir"], f), "rb").read() for f in c["build"]["project_files"]]
        check("build_export: board %s is built with the Lake files of its base, never with those of the submission" % board, all(same) and len(same) == 3)
    check("check_source: the board follows from the directory", [check_source.Checker(CFG, d).cfg["modules"] for d in ("proof", "proof-lines", "")]
          == [CFG["modules"], lines["modules"], CFG["modules"]])
    # Without the toolchain the programs stop, and say which one they want.
    fake = os.path.dirname(os.path.dirname(put("tc/bin/lean", "#!/bin/sh\necho 'Lean (version 0, commit 0000)'\n"))); os.chmod(os.path.join(fake, "bin", "lean"), 0o755)
    env = {"FLT_TOOLCHAIN_BUILD": fake, "FLT_TOOLCHAIN_JUDGING": fake}
    for board, c in (("main", CFG), ("lines", lines)):
        rc, _, err = run(sys.executable, "-I", os.path.join(JUDGE, "run_kernels.py"), "--board", board, "--export", "x", "--out", os.path.join(TMP, "k" + board), env=env)
        check("run_kernels: board %s wants the judging toolchain of its base" % board, rc == 2 and c["judging"]["toolchain"] + " was not found" in err, err)
        rc, _, err = run(sys.executable, "-I", os.path.join(JUDGE, "build_export.py"), "--board", board, "--proof", proof, "--base", "x", "--out", os.path.join(TMP, "b" + board), env=env)
        check("build_export: board %s wants the build toolchain of its base" % board, rc == 2 and c["build"]["toolchain"] + " was not found" in err, err)
        rc, _, err = run("sh", os.path.join(JUDGE, "setup_base.sh"), os.path.join(TMP, "base-" + board), env={**env, "FLT_JUDGE_BOARD": board})
        check("setup_base.sh: board %s wants the build toolchain of its base" % board, rc == 2 and c["build"]["toolchain"] in err, err)
    rc, _, err = run(sys.executable, "-I", os.path.join(JUDGE, "run_kernels.py"), "--board", "nothing", "--export", "x", "--out", TMP)
    check("run_kernels: an unknown board is refused", rc == 2 and "--board must be one of" in err, err)
    rc, _, err = run(sys.executable, "-I", os.path.join(JUDGE, "fltscore.py"), "--board", "nothing", "probe", "x")
    check("fltscore: an unknown board is refused", rc == 2 and "--board must be one of" in err, err)
    # The exporter: that of the toolchain for a base that names one.
    lean = "#!/bin/sh\necho 'Lean (version x, commit %s)'\n" % lines["build"]["lean_githash"]
    os.chmod(put("tc38/bin/lean", lean), 0o755); env = {"FLT_TOOLCHAIN_BUILD": os.path.join(TMP, "tc38"), "FLT_JUDGE_BOARD": "lines"}
    script = os.path.join(JUDGE, "build_lean4export.sh")
    rc, out, err = run("sh", script, env=env)
    check("build_lean4export.sh: the toolchain of the board lacks its exporter: an error", rc == 2 and "no exporter at" in err, (rc, out, err))
    os.chmod(put("tc38/bin/leanexport", "#!/bin/sh\n"), 0o755)
    rc, out, err = run("sh", script, env=env)
    check("build_lean4export.sh: nothing to build when the toolchain has the exporter", rc == 0 and "tc38/bin/leanexport" in out, (rc, out, err))
    put("exp/.flt-base-ok", ""); os.makedirs(os.path.join(TMP, "exp/.lake/packages"))
    rc, out, err = run(sys.executable, "-I", os.path.join(JUDGE, "build_export.py"), "--board", "lines", "--proof", proof, "--base", os.path.join(TMP, "exp"),
                       "--out", os.path.join(TMP, "exp-out"), "--exporter", "/bin/true", env=env)
    check("build_export: another exporter than that of the toolchain is refused", rc == 2 and "--exporter is not possible" in err, (rc, out, err))


def main():
    for test in (test_for_board, test_cfg_py, test_files, test_programs):
        test()
    shutil.rmtree(TMP, ignore_errors=True)
    print("%s: %d of %d checks failed: %s" % (os.path.basename(__file__), len(FAILED), COUNT[0], FAILED) if FAILED
          else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
