#!/usr/bin/env python3
"""The modules of the frozen base.

  modules.py list  --base DIR --toolchain DIR      print the base modules found on disk
  modules.py check --base DIR --toolchain DIR      compare them with modules.txt (must be equal)
  modules.py digest --base DIR --toolchain DIR     SHA-256 over the compiled files of modules.txt
  modules.py others --base DIR --toolchain DIR     print the importable modules that are not base
                                                   modules (those excluded below)
  Options: --board NAME for the base of this board (judge/cfg.py), --config FILE.

DIR for --base is a directory prepared by judge/setup_base.sh; --toolchain is the
directory of the pinned Lean toolchain.

A base module is a module with a compiled .olean file in the toolchain's lib/lean or in
<base>/.lake/packages/<package>/.lake/build/lib/lean for a package of the manifest,
except the modules excluded below.  modules.txt (next to this file) is the normative list; for another
base it is the file that config.json names.
"""
import argparse, hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
from cfg import for_board

# Not libraries: the main modules of the toolchain's executables.  Each defines a
# constant named main (or its auxiliaries), so they cannot be imported together.
EXCLUDED_MODULES = {"LakeMain", "LeanChecker", "LeanIR", "Leanc"}
# Mathlib's cache tool.  "lake exe cache get" compiles it locally; it is not part of the
# Mathlib library and Cache.Lean clashes with Mathlib.Lean.Expr.Basic.
EXCLUDED_ROOTS = {"Cache"}


def library_dirs(cfg, base, toolchain):
    dirs = [os.path.join(toolchain, "lib", "lean")]
    for p in cfg["build"]["packages"]:
        dirs.append(os.path.join(base, ".lake", "packages", p["name"], ".lake", "build", "lib", "lean"))
    return dirs


def found(cfg, base, toolchain, excluded=True):
    """module name -> path of its .olean (without the excluded ones unless excluded is False)"""
    mods = {}
    for d in library_dirs(cfg, base, toolchain):
        for root, _, files in os.walk(d):
            for f in files:
                if not f.endswith(".olean"):
                    continue
                rel = os.path.relpath(os.path.join(root, f), d)[:-len(".olean")]
                mod = rel.replace(os.sep, ".")
                if excluded and (mod in EXCLUDED_MODULES or mod.split(".")[0] in EXCLUDED_ROOTS):
                    continue
                if mod in mods:
                    sys.exit("module %s is compiled in two places" % mod)
                mods[mod] = os.path.join(root, f)
    return mods


def normative(cfg):
    with open(os.path.join(JUDGE, cfg["modules"]), encoding="utf-8") as f:
        return [line.strip() for line in f if line.strip()]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["list", "check", "digest", "others"])
    ap.add_argument("--base", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--config", default=os.path.join(JUDGE, "config.json"))
    ap.add_argument("--board")
    a = ap.parse_args()
    with open(a.config, encoding="utf-8") as f:
        cfg = json.load(f)
    if a.board is not None and a.board not in cfg["boards"]:
        ap.error("--board must be one of: %s" % ", ".join(cfg["boards"]))
    cfg = for_board(cfg, a.board)
    if a.cmd == "others":
        # every module that a file could import but that is not a base module: the main modules
        # of the toolchain's executables and Mathlib's cache tool (judge/tokens/make_lists.sh
        # dumps their syntax too, each imported on its own)
        everything, base = found(cfg, a.base, a.toolchain, excluded=False), found(cfg, a.base, a.toolchain)
        for m in sorted(set(everything) - set(base)):
            print(m)
        return 0
    mods = found(cfg, a.base, a.toolchain)
    if a.cmd == "list":
        for m in sorted(mods):
            print(m)
        return 0
    want = normative(cfg)
    missing = sorted(set(want) - set(mods)); extra = sorted(set(mods) - set(want))
    if missing or extra or len(want) != len(set(want)):
        print("base modules differ from modules.txt: %d missing (%s), %d extra (%s)"
              % (len(missing), ", ".join(missing[:5]), len(extra), ", ".join(extra[:5])), file=sys.stderr)
        return 1
    if a.cmd == "check":
        print("base modules: %d, as in modules.txt" % len(want))
        return 0
    h = hashlib.sha256()
    for m in sorted(want):
        for suffix in ("", ".server", ".private"):
            path = mods[m] + suffix
            if os.path.exists(path):
                with open(path, "rb") as f:
                    d = hashlib.file_digest(f, "sha256").hexdigest()
                h.update(("%s%s\t%s\n" % (m, suffix, d)).encode())
    print(h.hexdigest())
    return 0


if __name__ == "__main__":
    sys.exit(main())
