#!/usr/bin/env python3
"""
local.py -- for contestants: counts the lines of a proof on your own machine, as the judge does.

  python3 judge/lines/local.py [DIR] [--jobs N] [--text OUT] [--build-log FILE]
  python3 judge/lines/local.py --env COMMAND [ARGUMENT ...]

  DIR               the proof directory (default: proof-lines), in which "lake exe cache get" was run
  --jobs N          files at a time (default 4; each needs up to 3 GB, most of it shared)
  --text OUT        also write every file to OUT as the judge lays it out: these are the lines that count
  --build-log FILE  the output of your "lake build": the judge refuses a proof whose build prints the warning
                    linter.ambiguousOpen, and with this option so does this program
  --env             run a command with the environment of the counter, for the programs in judge/lines/test/

It checks the rules of the source, builds the counter (once, with elan and the toolchain of the board, in
~/.cache/fltspeedrun), and prints the lines, the tokens, or what is refused.  Unlike the judge it uses no sandbox.
The counter does not run what it reads, but the sandbox is there in case that fails: count only proofs that you trust.
Exit status: 0 counted, 1 refused, 3 not counted.  Standard library only.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
JUDGE = os.path.dirname(HERE)
sys.path.insert(0, JUDGE)
import cfg as config
import flttokens as ft
from build_export import toolchain_dir
from check_source import count_lines
from lines import source_rules

SOURCES = ("setup.sh", "count.py", "count_entry.py", "counter/FltLines.lean", "counter/rules.txt", "counter/kinds.txt")


class Stop(Exception):
    pass


def counter(toolchain):
    """The directory of the compiled counter, for these sources."""
    h = hashlib.sha256()
    for f in SOURCES:
        with open(os.path.join(HERE, f), "rb") as x:
            h.update(hashlib.sha256(x.read()).digest())
    home = os.environ.get("FLT_JUDGE_HOME") or os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "fltspeedrun")
    d = os.path.join(home, "line-counter-" + h.hexdigest()[:12])
    if not os.path.exists(os.path.join(d, "count")):
        shutil.rmtree(d, ignore_errors=True)
        print("Building the counter in %s ..." % d, file=sys.stderr)
        p = subprocess.run(["sh", os.path.join(HERE, "setup.sh"), d], env=dict(os.environ, FLT_JUDGE_BOARD="lines", FLT_TOOLCHAIN_BUILD=toolchain), stdout=sys.stderr)
        if p.returncode != 0:
            raise Stop("the counter could not be built")
    return d


def environment(cfg, top):
    """The environment of the counter: the toolchain and the packages of the proof directory."""
    tc, version = toolchain_dir(cfg, "build")
    if tc is None:
        raise Stop("the toolchain %s was not found (got: %s); install elan" % (cfg["build"]["toolchain"], version))
    path = [os.path.join(tc, "lib", "lean")]
    path += [os.path.join(top, ".lake", "packages", p["name"], ".lake", "build", "lib", "lean") for p in cfg["build"]["packages"]]
    if not any(os.path.exists(os.path.join(d, "Mathlib.olean")) for d in path):
        raise Stop("there is no compiled Mathlib in %s: run \"lake exe cache get\" there" % os.path.join(top, ".lake"))
    d = counter(tc)
    return dict(os.environ, LEAN_SYSROOT=tc, LEAN_PATH=":".join(x for x in path if os.path.isdir(x)), PATH=os.path.join(tc, "bin") + ":" + os.environ.get("PATH", ""),
                FLTLINES=os.path.join(d, "counter", "fltlines")), d


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    cfg = config.for_board(config.load()[0], "lines")
    try:
        if argv[:1] == ["--env"]:
            if not argv[1:]:
                raise Stop("--env needs a command")
            return subprocess.run(argv[1:], env=environment(cfg, os.path.abspath(cfg["boards"]["lines"]["proof_dir"]))[0]).returncode
        ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
        ap.add_argument("dir", nargs="?", default=cfg["boards"]["lines"]["proof_dir"])
        ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--text"); ap.add_argument("--build-log")
        a = ap.parse_args(argv)
        top = os.path.abspath(a.dir)
        files = ft.files_from_dir(top)
        rules = source_rules.check(files)
        for v in rules["violations"]:
            print("%s:%d: %s: %s" % (v["file"], v["line"], v["word"], v["message"]))
        if not rules["ok"]:
            return 1
        env, d = environment(cfg, top)
        cmd = [sys.executable, "-I", os.path.join(d, "count_entry.py"), top, "-j", str(a.jobs), "--timeout", str(cfg["boards"]["lines"]["line_counter"]["file_seconds"])]
        for name, x in (("--text", a.text), ("--build-log", a.build_log)):
            cmd += [name, os.path.abspath(x)] if x else []
        p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE)
        j = json.loads(p.stdout)
        for e in j["errors"]:
            print("not counted: %s" % e)
        for v in j["violations"]:
            module, _, rest = v.partition(":")
            print("%s.lean:%s" % (module.replace(".", "/"), rest) if " " not in module else v)
        if j["score"] is not None:
            print("%d lines, %d tokens (%d lines of code as they are written; %.0f s)"
                  % (j["score"], j["tokens"], sum(count_lines(raw.decode("utf-8"))[2] for _, raw in files), j["seconds"]))
        return p.returncode
    except (Stop, ft.SourceError, OSError, ValueError) as e:
        print("not counted: %s" % e, file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
