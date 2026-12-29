#!/bin/sh
# [FLT_JUDGE_BOARD=NAME] make_base_table.sh BASE_DIR OUT_DIR
#
# Regenerates the base table from scratch:
#   1. exports every constant of the base modules (modules.txt) with the exportall
#      driver (ExportAll.lean on top of the pinned lean4export library), or with the exporter
#      of the build toolchain, for a base that has one (it exports all that the modules given to
#      it declare, if no constants are named);
#   2. hashes every declaration of that export (fltscore.py table).
# BASE_DIR is a directory prepared by judge/setup_base.sh.  Writes OUT_DIR/base.ndjson
# (about 6.5 GB), base.table, base.table.json (counts and digests) and base.table.zst.
# Needs about 15 GB of memory for step 1 and 10 GB for step 2, and takes about ten minutes.
# Only trusted code and data are involved (the toolchain, the pinned packages, the judge).
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
. "$HERE/lib.sh"
[ $# -eq 2 ] || die "usage: make_base_table.sh BASE_DIR OUT_DIR"
BASE=$(cd "$1" && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
TC=$(toolchain_dir build)
if [ -n "$(bundled_exporter)" ]; then
  EXPORTALL=$(exporter_path "$TC")
else
  EXPORTALL="$FLT_JUDGE_HOME/lean4export/.lake/build/bin/exportall"
  [ -x "$EXPORTALL" ] || die "run judge/build_lean4export.sh first"
fi
base_modules check --base "$BASE" --toolchain "$TC"
MODULES="$HERE/$(cfg modules)"

LP="$TC/lib/lean"
for name in $(cfg 'build.packages.*.name'); do
  d="$BASE/.lake/packages/$name/.lake/build/lib/lean"
  [ -d "$d" ] && LP="$LP:$d"
done
ulimit -s unlimited 2>/dev/null || true
echo "make_base_table: exporting the base"
# exportall takes the file with the names of the modules, the exporter of the toolchain the names.
# shellcheck disable=SC2046
if [ -n "$(bundled_exporter)" ]; then set -- $(cat "$MODULES"); else set -- "$MODULES"; fi
env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP" LEAN_ABORT_ON_PANIC=1 \
  "$EXPORTALL" "$@" > "$OUT/base.ndjson"
echo "make_base_table: hashing"
python3 -I "$HERE/fltscore.py" --config "$FLT_JUDGE_CONFIG" ${FLT_JUDGE_BOARD:+--board "$FLT_JUDGE_BOARD"} \
  table "$OUT/base.ndjson" -o "$OUT/base.table" > "$OUT/base.table.json"
cat "$OUT/base.table.json"
zstd -q -f -19 --long=27 -T0 "$OUT/base.table" -o "$OUT/base.table.zst"
echo "base.table      sha256 $(sha256_of "$OUT/base.table")"
echo "base.table.zst  sha256 $(sha256_of "$OUT/base.table.zst")"
