#!/usr/bin/env python3
"""Tests for the bases of the boards (judge/cfg.py for_board, config.json "bases"): every program and
every shell script takes the toolchain, the files and the hashes of the base of the board it is told,
and nothing of the other base.  No Lean needed.

  python3 -I judge/tests/test_bases.py
"""
import copy, json, os, shutil, subprocess, sys, tempfile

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


def main():
    for test in (test_for_board, test_cfg_py):
        test()
    shutil.rmtree(TMP, ignore_errors=True)
    print("%s: %d of %d checks failed: %s" % (os.path.basename(__file__), len(FAILED), COUNT[0], FAILED) if FAILED
          else "all %d checks passed" % COUNT[0])
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
