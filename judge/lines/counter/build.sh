#!/bin/bash
# build the counter with the formatter of Lean v4.38.0-rc2, in the directory of this script
set -e; cd "$(dirname "$(realpath "$0")")"; rm -f fltlines
elan run leanprover/lean4:v4.38.0-rc2 lean -c FltLines.c FltLines.lean
elan run leanprover/lean4:v4.38.0-rc2 leanc -O2 -rdynamic -o fltlines FltLines.c
ls -la fltlines
