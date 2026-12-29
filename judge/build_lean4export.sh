#!/bin/sh
# [FLT_JUDGE_BOARD=NAME] build_lean4export.sh [DIR]
#
# Builds the pinned exporter: leanprover/lean4export at the commit named in config.json
# (tag v4.34.0), compiled with the build toolchain (Lean v4.34.1; the tag itself pins
# v4.34.0, which differs only in runtime fixes).  Two executables result in
# DIR/.lake/build/bin/:
#   lean4export   the unmodified upstream exporter, used for every submission
#   exportall     upstream's library with judge/base/ExportAll.lean as driver,
#                 used only to regenerate the base table
# DIR defaults to $FLT_JUDGE_HOME/lean4export.  Needs git and network access to github.com.
# For a board whose base has the exporter in its toolchain (config.json, "export": "exporter")
# nothing is built: the script then only makes sure that the program is there.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
DIR=${1:-$FLT_JUDGE_HOME/lean4export}
TC=$(toolchain_dir build)
if [ -n "$(bundled_exporter)" ]; then
  EXPORTER=$(exporter_path "$TC")
  echo "$(bundled_exporter)  sha256 $(sha256_of "$EXPORTER")  $EXPORTER (of the toolchain; nothing to build)"
  exit 0
fi
REPO=$(cfg export.repository); COMMIT=$(cfg export.commit)

if [ ! -d "$DIR/.git" ]; then
  mkdir -p "$DIR"
  git -c advice.detachedHead=false clone --quiet "$REPO" "$DIR"
fi
cd "$DIR"
git -c advice.detachedHead=false checkout --quiet --force "$COMMIT"
[ "$(git rev-parse HEAD)" = "$COMMIT" ] || die "lean4export is not at $COMMIT"
git clean -qfdx -e .lake

cfg build.toolchain > lean-toolchain
cp "$HERE/base/ExportAll.lean" ExportAll.lean
cat >> lakefile.toml <<'EOF'

[[lean_exe]]
name = "exportall"
root = "ExportAll"
supportInterpreter = true
EOF
# The only differences from the pinned commit must be the three made above.
[ "$(git status --porcelain | LC_ALL=C sort | tr '\n' ',')" = " M lakefile.toml, M lean-toolchain,?? ExportAll.lean," ] \
  || die "unexpected changes in $DIR: $(git status --porcelain | tr '\n' ',')"

PATH="$TC/bin:$PATH" lake build lean4export exportall
for exe in lean4export exportall; do
  [ -x ".lake/build/bin/$exe" ] || die "$exe was not built"
  echo "$exe  sha256 $(sha256_of ".lake/build/bin/$exe")  $DIR/.lake/build/bin/$exe"
done
