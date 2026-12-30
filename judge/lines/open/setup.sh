#!/bin/sh
# setup.sh DIR
#
# Builds the counter "fltlines-open 1" and installs it in DIR, which judge/lines/open/measure.py --counter takes.  It counts
# the lines of proofs that define syntax, for information; the judge does not use it.  It is the judge's counter with the
# changes of open.patch, so nothing of the judge's counter is changed or copied here:
#   DIR/count              judge/lines/open/count.py: the command that measure.py runs in the sandbox
#   DIR/count_entry.py     judge/lines/count_entry.py, as it is
#   DIR/counter/fltlines   judge/lines/counter/FltLines.lean with open.patch, compiled by the build toolchain of the board "lines"
#   DIR/counter/*.txt      the lists of the judge, which the program reads; here nothing depends on them
# Nothing is downloaded except the toolchain, if it is missing.
set -eu
[ $# -eq 1 ] || { echo "usage: setup.sh DIR" >&2; exit 2; }
export FLT_JUDGE_BOARD=lines
HERE=$(cd "$(dirname "$0")/../.." && pwd)
# shellcheck source=/dev/null
. "$HERE/lib.sh"
src=$HERE/lines/counter
tc=$(toolchain_dir build)
mkdir -p "$1"
dest=$(cd "$1" && pwd)
tmp=$(mktemp -d "$dest/build.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
rm -rf "$dest/count" "$dest/count_entry.py" "$dest/counter"
mkdir "$dest/counter"
cp "$src/FltLines.lean" "$tmp/FltLines.lean"
cd "$tmp"                # lean -c takes only a file below the working directory
# --fuzz=0: the lines around each change must be exactly those of the patch
patch --quiet --fuzz=0 FltLines.lean < "$HERE/lines/open/open.patch"
"$tc/bin/lean" -c FltLines.c FltLines.lean
"$tc/bin/leanc" -O2 -rdynamic -o fltlines FltLines.c
cd "$dest"
cp "$src/rules.txt" "$src/kinds.txt" "$dest/counter/"
cp "$HERE/lines/count_entry.py" "$dest/count_entry.py"
mv "$tmp/fltlines" "$dest/counter/fltlines"
cp "$HERE/lines/open/count.py" "$dest/count"        # last: without it there is no counter
chmod 755 "$dest/count"
echo "setup.sh: the counter fltlines-open 1 is in $dest"
