#!/bin/sh
# make_lists.sh BASE_DIR REPO
#
# Regenerates the generated rule data of the token board (judge/tokens/):
#   1. DumpSyntax.lean imports every module of judge/base/modules.txt with the frozen toolchain
#      and the base packages of BASE_DIR (prepared by judge/setup_base.sh) and dumps the parser
#      tables (about 15 seconds and 9 GB of memory);
#   2. make_lists.py base writes base_tokens.txt, base_atoms.txt (every atom with the namespaces
#      whose scoped syntax declares it) and base_tactics.txt from the dump;
#   3. flttokens.py words lists the keywords of base_tactics.txt that occur in record 0 (tag
#      main-0000 of the git repository REPO, directory proof/), and make_lists.py allowed writes
#      allowed_tactics.txt from that list;
#   4. make_restricted.py writes restricted_words.txt: the limits of the restricted words, from
#      record 8 (tag main-0008 of REPO, directory proof/);
#   5. make_atoms.py writes allowed_atoms.txt: the atoms of the notation commands of record 8, and
#      audit_atoms.py checks the facts about all atoms that the rules on reading rest on.
# The hand-made files (banned_words.txt, banned_names.txt, frozen_files.txt, options.txt) are not
# touched.  Only trusted code and data are involved.  The result is deterministic.
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
. "$HERE/lib.sh"
[ $# -eq 2 ] || die "usage: make_lists.sh BASE_DIR REPO"
BASE=$(cd "$1" && pwd); REPO=$(cd "$2" && pwd)
TC=$(toolchain_dir build)
LP="$TC/lib/lean"
for name in $(cfg 'build.packages.*.name'); do
  d="$BASE/.lake/packages/$name/.lake/build/lib/lean"
  [ -d "$d" ] && LP="$LP:$d"
done
TMPD=$(mktemp -d)
trap 'rm -rf "$TMPD"' EXIT
env -i PATH="$TC/bin:/usr/bin:/bin" LEAN_PATH="$LP" LEAN_ABORT_ON_PANIC=1 \
  "$TC/bin/lean" --run "$HERE/tokens/DumpSyntax.lean" "$HERE/base/modules.txt" "$TMPD/syntax.json"
python3 -I "$HERE/tokens/make_lists.py" base "$TMPD/syntax.json"
python3 -I "$HERE/flttokens.py" words --repo "$REPO" --rev main-0000 --path proof \
  --list "$HERE/tokens/base_tactics.txt" --json "$TMPD/words.json" > /dev/null
python3 -I "$HERE/tokens/make_lists.py" allowed "$TMPD/words.json"
python3 -I "$HERE/tokens/make_restricted.py" "$REPO"
python3 -I "$HERE/tokens/make_atoms.py" --repo "$REPO" --rev main-0008 --path proof
python3 -I "$HERE/tokens/audit_atoms.py" > /dev/null
