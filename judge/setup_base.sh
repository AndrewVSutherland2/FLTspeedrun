#!/bin/sh
# [FLT_JUDGE_BOARD=NAME] setup_base.sh DIR
#
# Prepares DIR as a pristine copy of the frozen base: the judge-owned Lake project
# (judge/project/), its packages at the revisions of the manifest, and Mathlib's
# compiled files from the official build cache.  build_export.sh mounts
# DIR/.lake/packages read-only into every build.  Idempotent: a second run only verifies.
# For a board with a base of its own (config.json, "bases"), name the board; each base
# needs a DIR of its own.
#
# Needs: elan (or FLT_TOOLCHAIN_BUILD), git, network access to github.com and to the
# Mathlib cache.  Uses about 8 GB of disk.  Only trusted code runs here: Lake, the
# packages of the manifest and Mathlib's cache tool.  No contestant file is involved.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
[ $# -eq 1 ] || die "usage: setup_base.sh DIR"
mkdir -p "$1"
BASE=$(cd "$1" && pwd)
TC=$(toolchain_dir build)
PKGS="$BASE/.lake/packages"
PROJECT=$(cfg project_dir)

verify() {
  # 1. Lake left the manifest alone, and every package is at its pinned revision
  #    with unmodified tracked files.
  for f in $(cfg build.project_files); do
    cmp -s "$HERE/$PROJECT/$f" "$BASE/$f" || { echo "setup_base: $f differs from judge/$PROJECT/$f"; return 1; }
  done
  i=0
  for name in $(cfg 'build.packages.*.name'); do
    rev=$(cfg "build.packages.$i.rev"); i=$((i + 1))
    [ -d "$PKGS/$name/.git" ] || { echo "setup_base: package $name is missing"; return 1; }
    [ "$(git -C "$PKGS/$name" rev-parse HEAD)" = "$rev" ] || { echo "setup_base: package $name is not at $rev"; return 1; }
    git -C "$PKGS/$name" diff --quiet HEAD -- || { echo "setup_base: package $name has modified files"; return 1; }
  done
  # 2. Exactly the modules of judge/base/modules.txt (or of the list of the other base) are compiled.
  base_modules check --base "$BASE" --toolchain "$TC" || return 1
}

if [ -f "$BASE/.flt-base-ok" ] && verify >/dev/null 2>&1; then
  echo "setup_base: $BASE is ready"
  exit 0
fi
rm -f "$BASE/.flt-base-ok"

for f in $(cfg build.project_files); do cp "$HERE/$PROJECT/$f" "$BASE/$f"; done
# A one-line module, so that the project can be built once below.
printf 'import Mathlib\n' > "$BASE/FLT.lean"

cd "$BASE"
export PATH="$TC/bin:$PATH"
ulimit -n 65536 2>/dev/null || true
echo "setup_base: fetching packages and the Mathlib cache"
lake exe cache get
# Build the one-line module once.  Nothing of Mathlib is recompiled; the point is that
# Lake, on its first build, rewrites a few auxiliary *.hash files inside the packages.
# After this run it has no reason to write there, so builds can mount them read-only.
echo "setup_base: first build"
lake build +FLT

verify || die "verification failed"
date -u +%Y-%m-%dT%H:%M:%SZ > "$BASE/.flt-base-ok"
echo "setup_base: $BASE is ready"
