#!/usr/bin/env python3
"""Count the user-space instructions that Lean's kernel executes to check an exported proof.

    python3 -I count.py --tools DEST --lean LEAN_TOOLCHAIN_DIR --challenge DIR \
                        --export FILE.ndjson --out RESULT.json

DEST is what setup.sh made. DIR contains comparator.json and challenge.ndjson. The command that
is counted is "lake comparator", with all the processes that it starts; the counter is the
DynamoRIO client icount_client.c, so no hardware counter is needed. RESULT.json gets
{"instructions": N, "accepted": true}. If the kernel does not accept the proof, or if the count
cannot be trusted, there is an error message, exit status 1 and no RESULT.json.

lake runs the kernel in a sandbox (bubblewrap) where /home, /root, /run, /tmp and /var are
empty, apart from the Lean toolchain and the export. So DEST must be in another place, such as
/opt, or inside the directory of the toolchain.

The export is written by strangers. What lake and the kernel print goes to one file, and is used
only to see whether the last line is OK_LINE. The counts come from another file, which has no
name (memfd_create), so that only processes that inherit its descriptor could write to it; Lean
does not know the descriptor, and every line that is not as the client writes it is an error.
To forge a count the export would have to take over the machine code of Lean's kernel.
"""

import argparse
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

OK_LINE = "Your solution is okay!"
HIDDEN = ("/home", "/root", "/run", "/tmp", "/var")         # empty in the sandbox of lake
RE_LINE = re.compile(r"(start|exec|wait|end) ([0-9]+)(?: ([0-9]+))?", re.ASCII)


class Refused(Exception):
    """There is no count for this export."""


def printable(text: str) -> str:
    """Text of the kernel, made harmless for a terminal and for the log of GitHub Actions."""
    return "".join(c if " " <= c <= "~" else "?" for c in text)


def total(lines: list, first: int) -> int:
    """The sum of the counts, if every process was counted from its start to its end.

    See icount_client.c for the lines. first is the process that we started. Only process 1 of
    the sandbox may lack its "end": bubblewrap kills it when the kernel has ended. It has nothing
    left to do by then (some 2500 instructions) but to wait for children that do not exist.
    """
    last, count = {}, 0
    for line in lines:
        match = RE_LINE.fullmatch(line)
        if not match or (match[1] == "start") != (match[3] is None):
            raise Refused("the counter reports a problem: %s" % printable(line[:80]))
        what, pid, before = match[1], int(match[2]), last.get(int(match[2]))
        if before not in ((None, "exec", "end") if what == "start" else ("start", "exec", "wait")):
            raise Refused("process %d: '%s' after '%s'" % (pid, what, before))
        last[pid] = what
        count += int(match[3] or 0)
    if first not in last:
        raise Refused("the counter did not start")
    for pid, what in last.items():
        if what != "end" and (pid, what) != (1, "wait"):
            raise Refused("the count of process %d was lost (its last line is '%s')" % (pid, what))
    return count


def run(tools: Path, lean: Path, challenge: Path, export: Path, work: Path) -> int:
    """Run lake comparator below the counter, in the empty directory work."""
    shutil.copyfile(challenge / "comparator.json", work / "comparator.json")
    (work / "lake-manifest.json").write_text(json.dumps(
        {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "judge",
         "lakeDir": ".lake"}))
    counts = os.memfd_create("counts", 0)
    command = [tools / "bin64/drrun", "-quiet", "-disable_traces",
               "-c", tools / "icount_client.so", str(counts), "--",
               lean / "bin/lake", "comparator", "--config", "comparator.json",
               "--challenge-from-export", challenge / "challenge.ndjson",
               "--solution-from-export", export]
    env = {"PATH": "%s/bin:/usr/bin:/bin" % lean, "HOME": str(work), "LANG": "C.UTF-8"}
    with open(work / "log", "w+b") as log:
        process = subprocess.Popen(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                   stdout=log, stderr=subprocess.STDOUT, pass_fds=(counts,))
        status = process.wait()
        log.seek(max(0, log.seek(0, os.SEEK_END) - 65536))
        said = [s for s in log.read().decode("utf-8", "replace").split("\n") if s.strip()]
    if status != 0 or not said or said[-1] != OK_LINE:
        for line in said[-10:]:
            print("| " + printable(line[:300]), file=sys.stderr)
        raise Refused("not accepted (exit status %d)" % status)
    data = os.pread(counts, 1 << 24, 0)
    os.close(counts)
    return total(data.decode("ascii", "replace").splitlines(), process.pid)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    for name in ("tools", "lean", "challenge", "export", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    args.out.unlink(missing_ok=True)                        # never leave an older result
    tools, lean, challenge, export = (
        p.resolve(strict=True) for p in (args.tools, args.lean, args.challenge, args.export))
    if lean not in tools.parents and any(Path(d) in tools.parents for d in HIDDEN):
        raise Refused("lake's sandbox hides %s; put it in /opt or in %s" % (tools, lean))
    if not shutil.which("bwrap", path="/usr/bin:/bin"):
        raise Refused("lake comparator needs bubblewrap (bwrap)")

    # Lean's kernel recurses deeply on some proofs: no limit for the stack, as in the judge.
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    with tempfile.TemporaryDirectory(prefix="count-") as work:
        count = run(tools, lean, challenge, export, Path(work))
    new = args.out.with_name(args.out.name + ".new")
    new.write_text(json.dumps({"instructions": count, "accepted": True}) + "\n")
    os.replace(new, args.out)
    print("%s instructions" % format(count, ","))


if __name__ == "__main__":
    try:
        main()
    except (Refused, OSError) as err:
        sys.exit("count.py: no count: %s" % err)
