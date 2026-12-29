#!/bin/sh
# setup.sh DIR
#
# Builds the counter of the leaderboard "lines" from the source in judge/lines/counter/ and installs it in DIR,
# which judge/lines/measure.py --counter takes:
#   DIR/count              judge/lines/count.py: the command in judge/config.json ("line_counter")
#   DIR/count_entry.py     judge/lines/count_entry.py: runs the counter on each file and adds up
#   DIR/counter/fltlines   counter/FltLines.lean, compiled by the pinned build toolchain of the base of the board
#   DIR/counter/*.txt      what is permitted: commands, attributes and options (rules.txt), kinds of syntax (kinds.txt)
# Nothing is downloaded except the toolchain, if it is missing.  FLT_JUDGE_BOARD: the board (default: lines).
set -eu
[ $# -eq 1 ] || { echo "usage: setup.sh DIR" >&2; exit 2; }
: "${FLT_JUDGE_BOARD:=lines}"
HERE=$(cd "$(dirname "$0")/.." && pwd)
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
"$tc/bin/lean" -c "$tmp/FltLines.c" "$src/FltLines.lean"
"$tc/bin/leanc" -O2 -rdynamic -o "$tmp/fltlines" "$tmp/FltLines.c"
cp "$src/rules.txt" "$src/kinds.txt" "$dest/counter/"
cp "$HERE/lines/count_entry.py" "$dest/count_entry.py"
mv "$tmp/fltlines" "$dest/counter/fltlines"
cp "$HERE/lines/count.py" "$dest/count"             # last: without it there is no counter
chmod 755 "$dest/count"
echo "setup.sh: the counter of the lines is in $dest"
