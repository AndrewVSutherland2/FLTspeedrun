#!/bin/sh
# make_lists.sh BASE_DIR REPO BUILD8
#
# Regenerates the generated rule data of the token board (judge/tokens/):
#   1. DumpSyntax.lean imports every module of judge/base/modules.txt with the frozen toolchain
#      and the base packages of BASE_DIR (prepared by judge/setup_base.sh) and dumps the parser
#      tables (about 10 seconds and 9 GB of memory); then it dumps, each imported on its own, the
#      other importable modules of the base (judge/base/modules.py others: the main modules of
#      the toolchain's executables and Mathlib's cache tool, which cannot be imported together
#      with the rest);
#   2. make_lists.py base writes base_tokens.txt, base_atoms.txt (every atom with the namespaces
#      whose scoped syntax declares it) and base_words.txt (the vocabulary: every word-like atom
#      of every syntax category and every registered attribute) from the dumps;
#   3. make_vocabulary.py writes allowed_words.txt: the words of the vocabulary that record 8
#      (tag main-0008 of the git repository REPO, directory proof/) uses outside the frozen files;
#   4. lean_reading.sh reads record 8 with Lean (BUILD8 is a Lake project in which record 8 is
#      built, about 90 seconds on 30 processes) and make_restricted.py writes restricted_words.txt:
#      the words of the vocabulary that record 8 uses only as names, with their limits;
#   5. make_atoms.py writes allowed_atoms.txt: the atoms of the notation commands of record 8, and
#      audit_atoms.py checks the facts about all atoms that the rules on reading rest on.
# The hand-made files (banned_words.txt, banned_names.txt, frozen_files.txt, options.txt) are not
# touched.  Only trusted code and data are involved.  The result is deterministic.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
. "$HERE/lib.sh"
[ $# -eq 3 ] || die "usage: make_lists.sh BASE_DIR REPO BUILD8"
BASE=$(cd "$1" && pwd); REPO=$(cd "$2" && pwd); BUILD8=$(cd "$3" && pwd)
TC=$(toolchain_dir build)
LP="$TC/lib/lean"
for name in $(cfg 'build.packages.*.name'); do
  d="$BASE/.lake/packages/$name/.lake/build/lib/lean"
  [ -d "$d" ] && LP="$LP:$d"
done
TMPD=$(mktemp -d)
trap 'rm -rf "$TMPD"' EXIT
dump() {
  env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP" LEAN_ABORT_ON_PANIC=1 \
    "$TC/bin/lean" --run "$HERE/tokens/DumpSyntax.lean" "$1" "$2"
}
dump "$HERE/base/modules.txt" "$TMPD/syntax.json"
DUMPS="$TMPD/syntax.json"
python3 -I "$HERE/base/modules.py" others --base "$BASE" --toolchain "$TC" > "$TMPD/others.txt"
n=0
while read -r m; do
  n=$((n + 1))
  echo "$m" > "$TMPD/other$n.txt"
  dump "$TMPD/other$n.txt" "$TMPD/other$n.json"
  DUMPS="$DUMPS $TMPD/other$n.json"
done < "$TMPD/others.txt"
# shellcheck disable=SC2086 # DUMPS is a list of paths without spaces (mktemp)
python3 -I "$HERE/tokens/make_lists.py" base $DUMPS
python3 -I "$HERE/tokens/make_vocabulary.py" --repo "$REPO" --rev main-0008 --path proof
mkdir "$TMPD/record8"
git -C "$REPO" archive main-0008 proof | tar -x -C "$TMPD/record8"
"$HERE/tokens/lean_reading.sh" "$BUILD8" "$TMPD/record8/proof" "$TMPD/reading8" 30 > /dev/null
python3 -I "$HERE/tokens/make_restricted.py" "$TMPD/reading8" --repo "$REPO" --rev main-0008 --path proof
python3 -I "$HERE/tokens/make_atoms.py" --repo "$REPO" --rev main-0008 --path proof
python3 -I "$HERE/tokens/audit_atoms.py" > /dev/null
