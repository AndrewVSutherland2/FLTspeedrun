#!/usr/bin/env python3
"""Count the instructions that Lean's kernel executes to check the published exports.

    python3 site/measure.py --lean DIR [--records URL|FILE] [--file FILE] [--jobs N]
                            [--scratch DIR] [--only SHA256]

For a maintainer, after new records are published. It fills the gaps of site/instructions.json,
from which build.py makes the column "Checking cost" (site/README.md): for every export of
records.json without a count it downloads the export from its release, checks its SHA-256, runs
the command of the judge's Lean kernel check (run_lean in judge/run_kernels.py) on it, and
writes the file. It runs nothing that comes from a submission.

DIR is the directory of the Lean toolchain (the one with bin/lake). The version of Lean and the
processor must be those of the file, so that all counts are comparable; to change either, delete
the file and measure every export again. Several jobs at a time hardly change the counts, but
each needs up to 10 GB of memory and 1.5 GB of disk space.

Linux only. It needs zstd, bubblewrap (for lake comparator), a processor whose instruction
counter is available, and kernel.perf_event_paranoid at most 2.
"""

import argparse
import concurrent.futures
import ctypes
import hashlib
import http.client
import json
import os
import platform
import re
import resource
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import urllib.request
from pathlib import Path

SITE = Path(__file__).resolve().parent
sys.path.insert(0, str(SITE))
import build  # noqa: E402

CHALLENGE = SITE.parent / "judge" / "challenge"
RECORDS = "https://andrewvsutherland2.github.io/FLTspeedrun/records.json"
RELEASES = "https://github.com/AndrewVSutherland2/FLTspeedrun/releases/download/"
RE_ASSET = re.compile(re.escape(RELEASES) + r"[a-z0-9-]{1,40}/[A-Za-z0-9_-][A-Za-z0-9._-]{0,99}")
OK_LINE = "Your solution is okay!"


class Attr(ctypes.Structure):
    """The first version (64 bytes) of struct perf_event_attr of linux/perf_event.h."""
    _fields_ = [("type", ctypes.c_uint32), ("size", ctypes.c_uint32),
                ("config", ctypes.c_uint64), ("sample_period", ctypes.c_uint64),
                ("sample_type", ctypes.c_uint64), ("read_format", ctypes.c_uint64),
                ("flags", ctypes.c_uint64), ("wakeup_events", ctypes.c_uint32),
                ("bp_type", ctypes.c_uint32), ("config1", ctypes.c_uint64)]


def open_counter() -> int:
    """A counter of the user-space instructions of the programs that this thread starts, and of
    their children. It starts when such a program is executed (enable_on_exec)."""
    disabled, inherit, exclude_kernel, exclude_hv, enable_on_exec = 1, 2, 32, 64, 4096
    attr = Attr(type=0, config=1, size=ctypes.sizeof(Attr),      # hardware, instructions
                read_format=1 | 2,                               # the times enabled and running
                flags=disabled | inherit | exclude_kernel | exclude_hv | enable_on_exec)
    number = {"x86_64": 298, "aarch64": 241}[platform.machine()]
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.syscall(ctypes.c_long(number), ctypes.byref(attr), ctypes.c_long(0),
                      ctypes.c_long(-1), ctypes.c_long(-1), ctypes.c_long(0))
    if fd < 0:
        raise RuntimeError("perf_event_open: %s (is kernel.perf_event_paranoid at most 2?)"
                           % os.strerror(ctypes.get_errno()))
    return fd


def checked_count(status: int, log: str, count: int, enabled: int, running: int) -> int:
    """The count, if the kernel accepted the export and the counter ran all the time."""
    lines = [line for line in log.splitlines() if line.strip()]
    if status != 0 or not lines or lines[-1] != OK_LINE:
        raise RuntimeError("not accepted (exit status %d): %s"
                           % (status, lines[-1][:200] if lines else "no output"))
    if not count or running != enabled:
        raise RuntimeError("the counter ran for %d of %d ns" % (running, enabled))
    return count


def measure(export: Path, lean: Path, work: Path) -> int:
    """Run Lean's kernel on an export as the judge does, and count its instructions."""
    shutil.copyfile(CHALLENGE / "comparator.json", work / "comparator.json")
    config = json.loads((CHALLENGE.parent / "config.json").read_text(encoding="utf-8"))
    (work / "lean-toolchain").write_text(config["judging"]["toolchain"] + "\n")
    (work / "lake-manifest.json").write_text(json.dumps(
        {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "judge",
         "lakeDir": ".lake"}))
    command = [lean / "bin" / "lake", "comparator", "--config", "comparator.json",
               "--challenge-from-export", CHALLENGE / "challenge.ndjson",
               "--solution-from-export", export]
    env = {"PATH": "%s/bin:/usr/bin:/bin" % lean, "HOME": str(work), "LANG": "C.UTF-8"}
    counter = open_counter()
    try:
        done = subprocess.run(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        values = struct.unpack("QQQ", os.read(counter, 24))
    finally:
        os.close(counter)
    return checked_count(done.returncode, done.stdout.decode("utf-8", "replace"), *values)


def download(url: str, sha: str, work: Path) -> Path:
    packed, export = work / "export.ndjson.zst", work / "export.ndjson"
    with urllib.request.urlopen(url, timeout=60) as reply, open(packed, "wb") as f:
        shutil.copyfileobj(reply, f)
    subprocess.run(["zstd", "-d", "-q", "--rm", packed, "-o", export], check=True)
    with open(export, "rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != sha:
            raise RuntimeError("the SHA-256 of the export is not that of the record")
    return export


def exports_of(records: dict) -> dict:
    """{SHA-256: URL} of every export of records.json that is in a release of the contest."""
    out = {}
    for board in records["boards"].values():
        for r in board:
            sha, url = r["export"]["sha256"], r["export"]["url"]
            if not build.RE_SHA256.fullmatch(sha):
                raise build.BuildError("records: %s is not a SHA-256" % build.short(sha))
            if url is None or not RE_ASSET.fullmatch(url):
                print("%s: no export in a release (%s)" % (sha[:12], build.short(url)),
                      file=sys.stderr)
            else:
                out.setdefault(sha, url)
    return out


def write_file(path: Path, data: build.Instructions) -> None:
    text = json.dumps({"lean": data.lean, "machine": data.machine, "unit": build.INSTRUCTIONS_UNIT,
                       "exports": dict(sorted(data.exports.items()))}, indent=1) + "\n"
    new = path.with_name(path.name + ".new")
    new.write_text(text, encoding="utf-8")
    build.read_instructions(new)         # what build.py would refuse is never put in place
    os.replace(new, path)


def this_machine(lean: Path) -> tuple:
    """The version of Lean and the name of the processor."""
    says = subprocess.run([lean / "bin" / "lean", "--version"], check=True, capture_output=True,
                          text=True).stdout
    version = re.search(r"version ([^\s,]+)", says).group(1)
    cpu = re.search(r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.M)
    return version, cpu.group(1).strip() if cpu else "unknown"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--lean", type=Path, required=True, help="directory of the Lean toolchain")
    parser.add_argument("--records", default=RECORDS, help="records.json, a file or a URL "
                        "(default: that of the public page)")
    parser.add_argument("--file", type=Path, default=SITE / "instructions.json",
                        help="the counts to complete (default: site/instructions.json)")
    parser.add_argument("--jobs", type=int, default=1, help="exports measured at a time")
    parser.add_argument("--scratch", type=Path, help="where to put the exports for the time being")
    parser.add_argument("--only", metavar="SHA256",
                        help="measure this export alone, also if it has a count")
    args = parser.parse_args(argv)

    lean = args.lean.resolve()
    version, cpu = this_machine(lean)
    if args.file.exists():
        data = build.read_instructions(args.file)
        if version != data.lean or data.machine.lower() not in cpu.lower():
            raise build.BuildError("%s was measured with Lean %s on %s, but this is Lean %s on %s"
                                   % (args.file, data.lean, data.machine, version, cpu))
    else:
        data = build.Instructions(version, cpu, {})
    if args.records.startswith("https://"):
        with urllib.request.urlopen(args.records, timeout=60) as reply:
            records = json.load(reply)
    else:
        records = json.loads(Path(args.records).read_text(encoding="utf-8"))
    todo = {sha: url for sha, url in exports_of(records).items()
            if (sha == args.only if args.only else sha not in data.exports)}
    print("%d export(s) to measure" % len(todo), flush=True)

    # Lean's kernel recurses deeply on some proofs; the judge runs it without a stack limit too.
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    lock = threading.Lock()

    def one(sha: str, url: str) -> bool:
        try:
            with tempfile.TemporaryDirectory(dir=args.scratch, prefix="flt-measure-") as tmp:
                count = measure(download(url, sha, Path(tmp)), lean, Path(tmp))
        except (OSError, RuntimeError, http.client.HTTPException,
                subprocess.SubprocessError) as err:
            print("%s: %s" % (sha[:12], err), file=sys.stderr, flush=True)
            return False
        with lock:
            data.exports[sha] = count
            write_file(args.file, data)
            print("%s: %s instructions" % (sha[:12], format(count, ",")), flush=True)
        return True

    with concurrent.futures.ThreadPoolExecutor(max(1, args.jobs)) as pool:
        results = list(pool.map(one, todo, todo.values()))
    return 0 if all(results) else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except build.BuildError as err:
        sys.exit("error: %s" % err)
