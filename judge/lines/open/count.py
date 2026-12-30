#!/usr/bin/env python3
"""
count.py -- the command that judge/lines/open/measure.py runs in the sandbox: the counter "fltlines-open 1" on a proof.

  count.py DIR [--jobs N] [--file-seconds S] [--processes P]

Runs the counter once for each file of DIR, every file after those that it imports, and prints one JSON object:
  {"lines": N, "own": K, "files": F}
  lines   the score by RULES.md, section 5.6, except that a string literal that takes several lines is laid out as "" and
          counts one line for every started 100 bytes that it has in the source
  own     the number of commands that define or change syntax or tactics, register code with Lean, or run code while the
          proof is built (the lists are in open.patch)
Exit status 0: there is a count.  3: there is none; the last line on standard error says why.

The files are found, ordered and run by judge/lines/count_entry.py, as for the judge.  setup.sh puts it, and the directory
counter/, next to this program.  CODE OF THE PROOF RUNS IN THE COUNTER (open.patch), with the rights of this program: it can
make the numbers of this proof wrong, and nothing outside the sandbox believes more than that they are two numbers.
--processes: a limit on the processes and threads of this user, which in the sandbox are those of the counter.
Environment: LEAN_PATH has the compiled base.  Files are written to a new directory in TMPDIR (/tmp) only.  Standard library only.
"""
import argparse, json, os, re, resource, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import count_entry as ce

# The other things that the counter lists are violations of the rules of the board "lines", which do not matter here.
FATAL = re.compile(r"\d+: (syntax error|cannot be counted|the imports cannot be loaded)")


class Failed(Exception):
    """There is no count."""


def result(module, status, j):
    """The result of one file: that of the judge's counter, with the number of its own commands."""
    if status == 1 and isinstance(j, dict) and isinstance(j.get("violations"), list):
        why = [v for v in map(str, j.get("all", j["violations"])) if FATAL.match(v)]
        raise Failed("%s:%s" % (module, (why + ["no reason was given"])[0][:300]))
    own = j.pop("own", None) if isinstance(j, dict) else None
    if not ce.natural(own):
        raise ce.Bad("no number of own commands (status %s)" % status)
    return dict(ce.check(j, module, status), own=own)


def count(top, jobs, seconds):
    exe, rules, kinds = (os.path.join(HERE, "counter", f) for f in ("fltlines", "rules.txt", "kinds.txt"))
    files, bad = ce.entry_files(top)
    if bad or not files:
        raise Failed((bad + ["no Lean files"])[0])
    mods = sorted(files)
    tmp = tempfile.mkdtemp(prefix="count-")
    try:
        ol = os.path.join(tmp, "ol")
        os.mkdir(ol)
        env = dict(os.environ, LEAN_PATH=os.environ["LEAN_PATH"] + ":" + ol, LEAN_NUM_THREADS="1")

        def job(m):
            try:
                return True, result(m, *ce.call([exe, "--result", "RESULT", "--rules", rules, "--kinds", kinds, "--olean", ol, m, files[m]], tmp, env, seconds))
            except subprocess.TimeoutExpired:
                return False, Failed("%s: takes more than %d s to count" % (m, seconds))
            except Exception as e:                # also what the counter wrote is not what it should be
                return False, e if isinstance(e, Failed) else Failed("%s: %s: %s" % (m, type(e).__name__, e))

        _, imports = ce.call([exe, "--imports", "RESULT"] + [files[m] for m in mods], tmp, env, 600)
        if type(imports) is not list or [x.get("file") for x in imports] != [files[m] for m in mods]:
            raise Failed("the imports cannot be read")
        deps = {m: [x for x in j["imports"] if x in files] for m, j in zip(mods, imports)}
        results = ce.schedule(mods, deps, job, jobs)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    failed = [r for m, r in sorted(results.items()) if isinstance(r, Failed)]
    if failed:
        raise Failed("%s%s" % (failed[0], " (and %d more)" % (len(failed) - 1) if len(failed) > 1 else ""))
    if len(results) != len(mods):
        raise Failed("the files import each other in a circle")
    return {"lines": sum(r["score"][k] for r in results.values() for k in ce.PARTS), "own": sum(r["own"] for r in results.values()), "files": len(mods)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir"); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--file-seconds", type=int, default=300)
    ap.add_argument("--processes", type=int)
    a = ap.parse_args(argv)
    if a.processes:
        resource.setrlimit(resource.RLIMIT_NPROC, (a.processes, a.processes))
    try:
        answer = count(os.path.abspath(a.dir), a.jobs, a.file_seconds)
    except (Failed, ce.Bad, KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as e:
        print("count: %s" % " ".join(str(e if isinstance(e, Failed) else "%s: %s" % (type(e).__name__, e)).split()), file=sys.stderr)
        return 3
    print(json.dumps(answer))
    return 0


if __name__ == "__main__":
    sys.exit(main())
