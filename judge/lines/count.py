#!/usr/bin/env python3
"""
count.py -- the command that judge/lines/measure.py runs in the sandbox: the counter in the form that the judge reads.

  count.py DIR [--jobs N] [--file-seconds S]

count_entry.py and counter/ are the counter as its author made it: count_entry.py runs FltLines.lean, compiled by setup.sh, once
for each file of DIR and adds up the results.  This program runs count_entry.py, and translates its answer into the JSON object
that measure.py describes; so the files of the counter can be replaced without a change of the judge.
Exit status 0: the object says everything, also if there are violations.  3: the counter failed or a
file reached the time limit; the last line on standard error says why, and there is no object.

Environment: LEAN_PATH has the compiled base (the library of the toolchain and the packages).  setup.sh puts
count_entry.py and the directory counter/ next to this program.  Files are written to a new directory
in TMPDIR (/tmp) only.  Standard library only.
"""
import argparse, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
# The first words of a violation -> a short name for its rule.  Every violation is refused, whatever its name.
RULES = (("syntax", "syntax"), ("name literal", "quotation"), ("raw text", "raw-text"), ("name", "name"), ("command", "command"), ("attribute", "attribute"),
         ("set_option", "option"), ("deriving", "deriving"), ("open", "open"), ("comment", "comment"), ("doc comment", "comment"), ("string", "string"),
         ("character", "string"), ("cannot be counted", "layout"), ("import", "import"))


class Failed(Exception):
    """There is no count."""


def natural(x):
    return type(x) is int and x >= 0


def violation(text):
    """"MODULE:LINE: WHAT", as count_entry.py words it, in the agreed form."""
    m = re.match(r"([^\s:]+):(?:(\d{1,9}):)? *(.*)\Z", text, re.S)
    module, line, what = (m[1], int(m[2] or 0), m[3]) if m else ("", 0, text)
    rule = next((name for start, name in RULES if what.startswith(start)), "other")
    return {"rule": rule, "file": module.replace(".", "/") + ".lean" if module else "", "line": line, "word": "", "message": " ".join(what.split())[:300]}


def names_of(top):
    """The names that the files declare, as FltLines.lean leaves them next to the measured text."""
    files, unnamed = {}, 0
    for d, _, names in os.walk(top):
        for f in names:
            if f.endswith(".names"):
                path = os.path.join(d, f)
                with open(path, encoding="utf-8") as h:
                    j = json.load(h)
                if not (isinstance(j, dict) and natural(j.get("unnamed")) and isinstance(j.get("declared"), list) and all(isinstance(n, str) for n in j["declared"])):
                    raise Failed("the list of the names of %s is not of the expected form" % f)
                files[os.path.relpath(path, top)[:-6] + ".lean"] = j["declared"]
                unnamed += j["unnamed"]
    return {"unnamed": unnamed, "files": dict(sorted(files.items()))}


def count(top, jobs, seconds):
    tmp = tempfile.mkdtemp(prefix="count-")
    try:
        text = os.path.join(tmp, "text")
        p = subprocess.run([sys.executable, "-I", os.path.join(HERE, "count_entry.py"), top, "-j", str(jobs), "--timeout", str(seconds), "--tmp", tmp, "--text", text],
                           stdin=subprocess.DEVNULL, capture_output=True, env=dict(os.environ, FLTLINES=os.path.join(HERE, "counter", "fltlines")))
        try:
            j = json.loads(p.stdout.decode("utf-8"))
            if not (isinstance(j, dict) and isinstance(j["errors"], list) and isinstance(j["violations"], list) and natural(j["numViolations"])):
                raise ValueError
        except (ValueError, KeyError, RecursionError):
            raise Failed("count_entry.py gave no answer (exit status %s): %s" % (p.returncode, p.stderr.decode("utf-8", "replace")[-300:])) from None
        if j["errors"]:
            raise Failed("%s%s" % (j["errors"][0], " (and %d more)" % (len(j["errors"]) - 1) if len(j["errors"]) > 1 else ""))
        if p.returncode == 1 and j["violations"]:
            bad = [violation(str(v)) for v in j["violations"]]
            if j["numViolations"] > len(bad):
                bad.append(violation("and %d more" % (j["numViolations"] - len(bad))))
            return {"score": None, "tokens": None, "violations": bad, "names": {"unnamed": 0, "files": {}}}
        if p.returncode != 0 or j["violations"] or not (natural(j["score"]) and natural(j["tokens"]) and j["files"] == j["filesCounted"] > 0):
            raise Failed("count_entry.py gave neither a score nor a reason (exit status %s)" % p.returncode)
        names = names_of(text)
        if len(names["files"]) != j["files"]:
            raise Failed("the names of %d files are missing" % (j["files"] - len(names["files"])))
        return {"score": j["score"], "tokens": j["tokens"], "violations": [], "names": names}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir"); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--file-seconds", type=int, default=120)
    a = ap.parse_args(argv)
    try:
        answer = count(os.path.abspath(a.dir), a.jobs, a.file_seconds)
    except (Failed, KeyError, TypeError, ValueError, OSError) as e:
        print("count: %s" % " ".join(str(e if isinstance(e, Failed) else "%s: %s" % (type(e).__name__, e)).split()), file=sys.stderr)
        return 3
    print(json.dumps(answer))
    return 0


if __name__ == "__main__":
    sys.exit(main())
