#!/bin/bash
# lean_reading.sh BUILD SRC OUT [JOBS]
#
# Runs LeanReading.lean (Lean's own parser, with every command elaborated as in a build) over
# every .lean file below SRC and writes OUT/<module>.ljson, OUT/<module>.err and OUT/files.txt.
# BUILD is a Lake project in which these modules were built (its .lake/build/lib/lean and the
# packages in .lake/packages supply the imports), or the frozen base prepared by setup_base.sh
# for files that import only the base.  compare_reading.py then compares the result with
# judge/flttokens.py.  For the organizers; not used by the judge and not run in CI.
set -u
[ $# -ge 3 ] || { echo "usage: lean_reading.sh BUILD SRC OUT [JOBS]" >&2; exit 2; }
HERE=$(cd "$(dirname "$0")/.." && pwd)
. "$HERE/lib.sh"
BUILD=$(cd "$1" && pwd); SRC=$(cd "$2" && pwd); OUT=$3; JOBS=${4:-16}
TC=$(toolchain_dir build)
LP="$TC/lib/lean"
[ -d "$BUILD/.lake/build/lib/lean" ] && LP="$LP:$BUILD/.lake/build/lib/lean"
for d in "$BUILD"/.lake/packages/*/.lake/build/lib/lean; do
  [ -d "$d" ] && LP="$LP:$d"
done
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
(cd "$SRC" && find . -name '*.lean' -not -path './.lake/*' | sed 's|^\./||' | sort) > "$OUT/files.txt"
export TC LP SRC OUT HERE
one() {
  f=$1; m=${f%.lean}; m=${m//\//.}
  env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP" "$TC/bin/lean" --run "$HERE/tokens/LeanReading.lean" \
    "$m" "$SRC/$f" "$OUT/$m.ljson" 2> "$OUT/$m.err"
  echo "$m $?" >> "$OUT/status.txt"
}
export -f one
rm -f "$OUT/status.txt"
xargs -P "$JOBS" -I{} bash -c 'one "$@"' _ {} < "$OUT/files.txt"
echo "lean_reading: $(wc -l < "$OUT/status.txt") files, $(grep -cv ' 0$' "$OUT/status.txt") with a nonzero exit"
