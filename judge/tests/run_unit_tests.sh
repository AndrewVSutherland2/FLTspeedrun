#!/bin/sh
# Runs the unit tests of the judge.  They need Python 3.11 or later, git and zstd, and no Lean.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
for t in test_fltscore test_check_source test_judge test_count test_flttokens; do
  echo "== $t"
  python3 -I "$HERE/$t.py" | tail -1
done
