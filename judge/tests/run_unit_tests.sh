#!/bin/sh
# Runs the unit tests of the judge.  They need Python 3.11 or later, git and zstd, and no Lean.
# Shows the last line of each test, or everything if it fails.  Exit status 1 if one of them failed.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
failed=
for t in test_fltscore test_check_source test_bases test_judge test_lines test_open_lines test_count test_flttokens; do
  echo "== $t"
  if out=$(python3 -I "$HERE/$t.py"); then
    printf '%s\n' "$out" | tail -n 1
  else
    printf '%s\n' "$out"
    failed="$failed $t"
  fi
done
[ -z "$failed" ] || { echo "FAILED:$failed" >&2; exit 1; }
