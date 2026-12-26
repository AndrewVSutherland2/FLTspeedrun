#!/bin/bash
# setup.sh DEST : install the instruction counter into the directory DEST (Ubuntu 24.04).
#
# It downloads DynamoRIO (official release, 430 MB, BSD licence, pinned by SHA-256), keeps the few
# files that are needed, and compiles the client icount_client.c that lies next to this script.
# DEST must not exist yet, or be empty. It is made after the download, and removed again if
# something fails later, so the script can simply be repeated.
# Needs curl, tar and gcc (packages: curl, tar, gcc, libc6-dev; all are on GitHub's
# ubuntu-24.04 image). count.py needs bubblewrap too, because lake comparator does. No root,
# but see count.py for the places where the sandbox of lake can see DEST: /opt is one.
set -euo pipefail

version=11.3.0
url=https://github.com/DynamoRIO/dynamorio/releases/download/release_$version-1
sha=ae02049df5c4daeb82d4087aaa0d38bf58cdd26b38fb6042dccf27cbc32ceed9

[ $# = 1 ] || { echo "usage: setup.sh DEST" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
if [ -e "$1" ] && { [ ! -d "$1" ] || [ -n "$(ls -A "$1")" ]; }; then
    echo "setup.sh: $1 is there already, and is not an empty directory" >&2
    exit 2
fi
tmp=$(mktemp -d)
made=                                       # DEST, as long as it is not complete
trap 'rm -rf "$tmp" ${made:+"$made"}' EXIT

# Less than 100 kB/s for 30 seconds is an error, so a download that hangs is tried again.
curl -sSfL --proto '=https' --connect-timeout 20 --speed-limit 100000 --speed-time 30 \
    --max-time 1200 --retry 2 -o "$tmp/dr.tar.gz" "$url/DynamoRIO-Linux-$version.tar.gz"
echo "$sha  $tmp/dr.tar.gz" | sha256sum --check --quiet
mkdir "$tmp/dr"
top=DynamoRIO-Linux-$version-1                # the directory in the archive (2 GB, we need 30 MB)
tar -xzf "$tmp/dr.tar.gz" -C "$tmp/dr" --strip-components=1 --no-same-owner \
    $top/License.txt $top/include $top/bin64/drrun $top/lib64/release $top/ext/include \
    $top/ext/lib64/release

mkdir -p "$1"
dest=$(cd "$1" && pwd)
made=$dest
mkdir -p "$dest/bin64" "$dest/lib64/release"
cp "$tmp/dr/License.txt" "$dest/"
cp "$tmp/dr/bin64/drrun" "$dest/bin64/"
cp "$tmp/dr/lib64/release/libdynamorio.so" "$tmp/dr/lib64/release/libdrpreload.so" \
   "$dest/lib64/release/"

ext=$tmp/dr/ext
gcc -O2 -Wall -Werror -shared -fPIC -fno-stack-protector -DLINUX -DX86_64 \
    -I"$tmp/dr/include" -I"$ext/include" -o "$dest/icount_client.so" "$here/icount_client.c" \
    "$ext/lib64/release/libdrreg_static.a" "$ext/lib64/release/libdrmgr_static.a" \
    "$ext/lib64/release/libdrcontainers.a" -L"$dest/lib64/release" -ldynamorio

# A test: a shell that starts another program; both must be counted from start to end.
"$dest/bin64/drrun" -quiet -disable_traces -c "$dest/icount_client.so" 9 -- \
    /bin/bash -c '/bin/true; exit 0' 9> "$tmp/counts"
# shellcheck disable=SC2015
[ "$(grep -c '^start ' "$tmp/counts")" = 3 ] && [ "$(grep -c '^end ' "$tmp/counts")" = 2 ] &&
    ! grep -q '^lost ' "$tmp/counts" ||
    { echo "setup.sh: the counter does not work here:" >&2; cat "$tmp/counts" >&2; exit 1; }
made=
echo "setup.sh: DynamoRIO $version and the client are in $dest"
