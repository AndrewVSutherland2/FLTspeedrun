#!/usr/bin/env python3
"""Count the instructions that Lean's kernel executes to check one export.

    python3 -I site/cost/count.py --tools DEST --lean LEAN_TOOLCHAIN_DIR --challenge DIR
                                  --export FILE.ndjson --out RESULT.json

PLACEHOLDER: the counter is not written yet, so this fails.  DEST is the directory that setup.sh
filled; DIR has comparator.json and challenge.ndjson (judge/challenge/).  If the kernel accepts
the export, RESULT.json is {"instructions": N, "accepted": true} and nothing else.  Otherwise the
exit status is not 0, and there is no RESULT.json.

The export was written by a stranger.  The kernel has to get an environment of its own, as in
run_lean of judge/run_kernels.py, and not that of the workflow, which names the files through
which a step sets variables and paths for the next ones.
"""
import argparse
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    for option in ("--tools", "--lean", "--challenge", "--export", "--out"):
        parser.add_argument(option, required=True)
    parser.parse_args()
    return "site/cost/count.py: the counter of the checking cost is not in the repository yet"


if __name__ == "__main__":
    sys.exit(main())
