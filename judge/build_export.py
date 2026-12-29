#!/usr/bin/env python3
"""
build_export.py -- build a proof tree from source and export the theorem, in a sandbox.

  build_export.sh --proof DIR --base DIR --out DIR [--board NAME] [--record] [--exporter FILE]
                  [--work DIR] [--keep-work] [--jobs N] [--config FILE]

  --proof DIR     directory holding FLT.lean and the other Lean files (a proof directory)
  --board NAME    the board the proof is built for (judge/config.json, "boards"); its
                  build_export_seconds, if it has one, is the time limit for build and
                  export together (the board tokens: 30 minutes).  Without it, or for a
                  board without its own limit, the limit is limits.build_export_seconds
                  (90 minutes).  A board with a base of its own (judge/cfg.py) is built with
                  the toolchain, the packages and the Lake files of that base.
  --record        this is the rebuild of a submission that was accepted and merged: the limit
                  is record_build_export_seconds in the same place (150 minutes; the board
                  tokens: 50), so that a slower machine does not fail it.
  --base DIR      base directory prepared by setup_base.sh
  --out DIR       receives export.ndjson, build.json, build.log, export.log
  --exporter FILE the pinned lean4export binary
                  (default: $FLT_JUDGE_HOME/lean4export/.lake/build/bin/lean4export); not for a
                  base whose toolchain has the exporter (config.json, "export": "exporter")
  --work DIR      scratch directory for the workspace; must not exist (default: OUT/work)
  --jobs N        LEAN_NUM_THREADS for the build (default: all processors)

What happens:
  1. A fresh workspace receives ONLY the permitted .lean files of DIR (the same path rule
     as check_source.py) and the judge's own lakefile.toml, lake-manifest.json and
     lean-toolchain from judge/project/ (or those of the base of the board).  Nothing else
     of DIR is read.
  2. "lake build +FLT" runs in the sandbox of sandbox.py: no network, the toolchain and
     the base packages read-only, the workspace as the only writable place, an empty
     environment, a time limit and a memory limit.
  3. lean4export runs in the same kind of sandbox (it loads the compiled files of the
     submission, which are untrusted) with the workspace read-only, and writes the export
     of the theorem with Comparator's list of targets.
  4. The export is hashed and probed as data (fltscore.py probe).

Fails closed: export.ndjson exists only if every step succeeded.  build.json always says
what happened ("ok", "stage", "reason", timings, peak memory, tool versions).
Exit status: 0 ok; 1 the proof did not build or export within the limits; 2 the
environment is not usable (no sandbox, no base, no exporter).

The export is NOT trusted by anyone afterwards: the judge checks it as data.  The sandbox
protects this machine, not the verdict.
"""
import argparse, hashlib, json, os, platform, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sandbox
from cfg import for_board
from check_source import module_of_path


def tool_output(argv):
    try:
        return subprocess.run(argv, capture_output=True, timeout=60).stdout.decode("utf-8", "replace").strip()
    except (OSError, subprocess.TimeoutExpired):
        return None


def toolchain_dir(cfg, which):
    """The pinned toolchain: FLT_TOOLCHAIN_BUILD if set, otherwise from elan."""
    d = os.environ.get("FLT_TOOLCHAIN_" + which.upper())
    if not d:
        d = tool_output(["elan", "run", "--install", cfg[which]["toolchain"], "lean", "--print-prefix"])
    version = tool_output([os.path.join(d or "", "bin", "lean"), "--version"]) if d else None
    if not version or ("commit " + cfg[which]["lean_githash"]) not in version:
        return None, version
    return d, version


def stage(proof, ws, cfg):
    """Copy the permitted Lean files and the judge's Lake files into the workspace."""
    lim = cfg["source_limits"]
    files = 0; nbytes = 0
    for root, dirs, names in os.walk(proof, followlinks=False):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and not os.path.islink(os.path.join(root, d)))
        for name in sorted(names):
            src = os.path.join(root, name)
            rel = os.path.relpath(src, proof).replace(os.sep, "/")
            if os.path.islink(src) or not os.path.isfile(src) or module_of_path(rel, cfg) is None:
                continue                          # not a permitted Lean module: never copied
            size = os.path.getsize(src)
            files += 1; nbytes += size
            if files > lim["max_files"] or nbytes > 4 * lim["max_total_bytes"]:
                raise ValueError("the source tree exceeds the limits on number or size of files")
            dst = os.path.join(ws, *rel.split("/"))
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copyfile(src, dst)
    for name in cfg["build"]["project_files"]:   # always the judge's, never the submission's
        shutil.copyfile(os.path.join(HERE, cfg["project_dir"], name), os.path.join(ws, name))
    if not os.path.isfile(os.path.join(ws, cfg["entry_module"] + ".lean")):
        raise ValueError("%s.lean is missing" % cfg["entry_module"])
    return {"files": files, "bytes": nbytes}


def build_seconds(cfg, board, record=False):
    """The time limit of build and export together: the board's own, or the general one.
    record: for the rebuild of a merged submission, which has more time."""
    key = "record_build_export_seconds" if record else "build_export_seconds"
    own = cfg["boards"].get(board, {}).get(key) if board else None
    return own if own else cfg["limits"][key]


def refused_warnings(log, linters):
    """The warnings of these linters in the output of the build: one string for each, with the file and the line (the first
    20, cut).  Lean ends such a warning with "This linter can be disabled with `set_option NAME false`"."""
    place, found = "?", []
    with open(log, encoding="utf-8", errors="replace") as f:
        for line in iter(lambda: f.readline(1 << 16), ""):
            if line.startswith("warning: "):
                place = line[9:].strip()[:200]
            found += ["%s: %s" % (name, place) for name in linters if name in line and len(found) < 20]
    return found


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--proof", required=True); ap.add_argument("--base", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--exporter"); ap.add_argument("--work"); ap.add_argument("--keep-work", action="store_true")
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--board"); ap.add_argument("--record", action="store_true")
    ap.add_argument("--config", default=os.environ.get("FLT_JUDGE_CONFIG") or os.path.join(HERE, "config.json"))
    a = ap.parse_args()
    with open(a.config, "rb") as f:
        raw = f.read()
    cfg = json.loads(raw.decode("utf-8"))
    if a.board is not None and a.board not in cfg["boards"]:
        ap.error("--board must be one of: %s" % ", ".join(cfg["boards"]))
    cfg = for_board(cfg, a.board)
    out = os.path.abspath(a.out); os.makedirs(out, exist_ok=True)
    for name in ("export.ndjson", "export.ndjson.partial", "build.json"):
        if os.path.exists(os.path.join(out, name)):
            os.remove(os.path.join(out, name))
    t_start = time.time()
    result = {"ok": False, "stage": "setup", "reason": None, "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
              "config_sha256": hashlib.sha256(raw).hexdigest(), "seconds": {}, "tools": {},
              "host": {"machine": platform.machine(), "cpus": len(os.sched_getaffinity(0)),
                       "memory_mb": os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") >> 20, "jobs": a.jobs or None}}

    def finish(code, stage_name=None, reason=None):
        if stage_name:
            result["stage"] = stage_name
        result["reason"] = reason
        result["ok"] = code == 0
        result["seconds"]["total"] = round(time.time() - t_start, 1)
        with open(os.path.join(out, "build.json"), "w", encoding="utf-8") as f:
            json.dump(result, f, indent=1); f.write("\n")
        if code:
            print("build_export: FAILED at %s: %s" % (result["stage"], reason), file=sys.stderr)
        else:
            print("build_export: ok, %d bytes, sha256 %s" % (result["export"]["bytes"], result["export"]["sha256"]))
        if work and not a.keep_work:
            shutil.rmtree(work, ignore_errors=True)
        return code

    # ---- the environment (trusted things only)
    work = None
    tc, version = toolchain_dir(cfg, "build")
    if tc is None:
        return finish(2, "setup", "the pinned toolchain %s was not found (got: %s)" % (cfg["build"]["toolchain"], version))
    home = os.environ.get("FLT_JUDGE_HOME") or os.path.join(
        os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "fltspeedrun")
    # The exporter: a program of the build toolchain, for a base that names one, or the pinned lean4export.
    bundled = cfg["export"].get("exporter")
    if bundled and a.exporter:
        return finish(2, "setup", "board %s is exported with %s of its toolchain: --exporter is not possible" % (a.board, bundled))
    exporter = (os.path.join(tc, "bin", bundled) if bundled else
                os.path.abspath(a.exporter or os.path.join(home, "lean4export", ".lake", "build", "bin", "lean4export")))
    if not os.access(exporter, os.X_OK):
        return finish(2, "setup", "no exporter at %s (run judge/build_lean4export.sh)" % exporter)
    base = os.path.abspath(a.base); packages = os.path.join(base, ".lake", "packages")
    if not os.path.isfile(os.path.join(base, ".flt-base-ok")) or not os.path.isdir(packages):
        return finish(2, "setup", "%s is not a base directory (run judge/setup_base.sh)" % base)
    if sandbox.self_test("bwrap") != 0:
        return finish(2, "setup", "the bubblewrap sandbox does not work on this machine")
    with open(exporter, "rb") as f:
        exporter_sha = hashlib.file_digest(f, "sha256").hexdigest()
    result["tools"] = {"lean": version, "lake": tool_output([os.path.join(tc, "bin", "lake"), "--version"]),
                       "lean4export": {"commit": cfg["export"].get("commit"), "sha256": exporter_sha},
                       "bwrap": tool_output(["bwrap", "--version"]), "python": platform.python_version()}

    # ---- 1. a fresh workspace
    work = os.path.abspath(a.work or os.path.join(out, "work"))
    if os.path.exists(work):
        work_given = work; work = None
        return finish(2, "setup", "the work directory %s already exists" % work_given)
    ws = os.path.join(work, "ws"); tmp = os.path.join(work, "tmp")
    os.makedirs(os.path.join(ws, ".lake", "packages")); os.makedirs(tmp)
    try:
        result["source"] = stage(os.path.abspath(a.proof), ws, cfg)
    except (ValueError, OSError) as e:
        return finish(1, "stage", str(e))

    # ---- 2. build, in the sandbox
    limits = cfg["limits"]; budget = build_seconds(cfg, a.board, a.record)
    result["board"] = a.board; result["seconds_allowed"] = budget
    env = [("PATH", "/judge/toolchain/bin:/usr/bin"), ("HOME", "/tmp"), ("LANG", "C.UTF-8")]
    if a.jobs:
        env.append(("LEAN_NUM_THREADS", str(a.jobs)))
    binds = [("ro", tc, "/judge/toolchain"), ("rw", ws, "/work"), ("ro", packages, "/work/.lake/packages"),
             ("rw", tmp, "/tmp")]
    rep = sandbox.run_command(cfg["build"]["command"], binds=binds, env=env, chdir="/work", seconds=budget,
                              memory_mb=limits["memory_mb"], file_mb=4096, stack_unlimited=True,
                              stdout=os.path.join(out, "build.log"), stderr=os.path.join(out, "build.log"))
    result["build"] = rep; result["seconds"]["build"] = rep["wall_seconds"]
    if rep["status"] != "ok":
        why = {"timeout": "the build did not finish within %d s" % budget,
               "memory": "the build used more than %d MB of memory" % limits["memory_mb"],
               "exit": "lake build failed with exit status %s (see build.log)" % rep["exit_code"],
               "signal": "the build was killed by signal %s" % rep["signal"],
               "launch-error": "the build could not be started"}[rep["status"]]
        return finish(2 if rep["status"] == "launch-error" else 1, "build", why)
    if not os.path.isfile(os.path.join(ws, ".lake", "build", "lib", "lean", cfg["entry_module"] + ".olean")):
        return finish(1, "build", "the build produced no %s.olean" % cfg["entry_module"])

    # Warnings that the rules of the board refuse.  The judge reads them here (judge.py --build-json).
    linters = (cfg["boards"].get(a.board) or {}).get("refused_warnings")
    if linters:
        result["refused_warnings"] = refused_warnings(os.path.join(out, "build.log"), linters)

    # ---- 3. export, in the sandbox (the workspace is now read-only)
    lean_path = ["/judge/toolchain/lib/lean"]
    for p in cfg["build"]["packages"]:
        if os.path.isdir(os.path.join(packages, p["name"], ".lake", "build", "lib", "lean")):
            lean_path.append("/work/.lake/packages/%s/.lake/build/lib/lean" % p["name"])
    lean_path.append("/work/.lake/build/lib/lean")
    x = cfg["export"]
    where = "/judge/toolchain/bin" if bundled else "/judge/exporter"
    command = ([where + "/" + os.path.basename(exporter), cfg["entry_module"], "--"]
               + x["targets_before"] + [cfg["theorem"]] + x["targets_after"])
    partial = os.path.join(out, "export.ndjson.partial")
    rep = sandbox.run_command(
        command, chdir="/work", seconds=max(1, budget - result["seconds"]["build"]), memory_mb=limits["memory_mb"],
        file_mb=(x["max_bytes"] + (1 << 20) - 1) >> 20, stack_unlimited=True,
        binds=[("ro", tc, "/judge/toolchain")] + ([] if bundled else [("ro", os.path.dirname(exporter), where)])
        + [("ro", ws, "/work"), ("ro", packages, "/work/.lake/packages"), ("rw", tmp, "/tmp")],
        env=[("PATH", "/judge/toolchain/bin:/usr/bin"), ("HOME", "/tmp"), ("LANG", "C.UTF-8"),
             ("LEAN_PATH", ":".join(lean_path)), ("LEAN_ABORT_ON_PANIC", "1")],
        stdout=partial, stderr=os.path.join(out, "export.log"))
    result["export_step"] = rep; result["seconds"]["export"] = rep["wall_seconds"]
    if rep["status"] != "ok":
        os.remove(partial)
        why = {"timeout": "build and export did not finish within %d s" % budget,
               "memory": "the exporter used more than %d MB of memory" % limits["memory_mb"],
               "exit": "lean4export failed with exit status %s (see export.log); is the theorem %s missing?"
                       % (rep["exit_code"], cfg["theorem"]),
               "signal": "lean4export was killed by signal %s (25 means the export exceeds %d bytes; 6 means a "
                         "panic, for example because the theorem %s is missing)" % (rep["signal"], x["max_bytes"], cfg["theorem"]),
               "launch-error": "lean4export could not be started"}[rep["status"]]
        return finish(2 if rep["status"] == "launch-error" else 1, "export", why)

    # ---- 4. look at the export, as data
    p = subprocess.run([sys.executable, "-I", os.path.join(HERE, "fltscore.py"), "--config", a.config,
                        *(["--board", a.board] if a.board else []), "probe", partial], capture_output=True)
    try:
        probe = json.loads(p.stdout)
    except ValueError:
        probe = {"ok": False, "problem": "the export could not be read"}
    if p.returncode != 0 or not probe.get("ok"):
        os.remove(partial)
        return finish(1, "probe", probe.get("problem"))
    result["export"] = {"sha256": probe["sha256"], "bytes": probe["bytes"], "lines": probe["lines"]}
    os.rename(partial, os.path.join(out, "export.ndjson"))
    return finish(0, "done")


if __name__ == "__main__":
    sys.exit(main())
