#!/bin/sh
# [FLT_JUDGE_BOARD=NAME] make_challenge_export.sh BASE_DIR [OUT_FILE]
#
# Produces the frozen challenge export: Challenge.lean (the statement, proved by sorry)
# compiled against the pristine base and exported with the pinned lean4export and the
# same list of targets as every submission.  lake comparator compares a submission's
# statement, and everything the statement depends on, with this file.
# OUT_FILE defaults to challenge.ndjson next to this script, or for a board with a base of its
# own to the file that this base names; its SHA-256 is recorded in judge/config.json
# ("challenge.sha256").  Only trusted input is involved, so no sandbox.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
. "$HERE/lib.sh"
[ $# -ge 1 ] || die "usage: make_challenge_export.sh BASE_DIR [OUT_FILE]"
BASE=$(cd "$1" && pwd)
OUT=${2:-$HERE/$(cfg challenge.export)}
TC=$(toolchain_dir build)
EXPORTER="$FLT_JUDGE_HOME/lean4export/.lake/build/bin/lean4export"
[ -x "$EXPORTER" ] || die "run judge/build_lean4export.sh first"
[ -f "$BASE/.flt-base-ok" ] || die "$BASE is not a base directory (run judge/setup_base.sh)"

LP="$TC/lib/lean"
for name in $(cfg 'build.packages.*.name'); do
  d="$BASE/.lake/packages/$name/.lake/build/lib/lean"
  [ -d "$d" ] && LP="$LP:$d"
done
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
MODULE=$(cfg challenge.module)
# The same option as in judge/project/lakefile.toml.  (lean wants the file below its
# working directory.)
cp "$HERE/challenge/$MODULE.lean" "$WORK/$MODULE.lean"
(cd "$WORK" && env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP" \
  lean -DautoImplicit=false -o "$MODULE.olean" "$MODULE.lean")
ulimit -s unlimited 2>/dev/null || true
# shellcheck disable=SC2046
env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP:$WORK" LEAN_ABORT_ON_PANIC=1 \
  "$EXPORTER" "$MODULE" -- $(cfg export.targets_before) "$(cfg theorem)" $(cfg export.targets_after) > "$WORK/out.ndjson"
mv "$WORK/out.ndjson" "$OUT"
echo "challenge export: $(wc -c < "$OUT") bytes, sha256 $(sha256_of "$OUT")"
