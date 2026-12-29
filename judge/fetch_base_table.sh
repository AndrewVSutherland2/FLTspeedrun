#!/bin/sh
# [FLT_JUDGE_BOARD=NAME] fetch_base_table.sh DEST [--from FILE.zst]
#
# Puts the published base table at DEST (uncompressed, about 94 MB): downloads the
# release asset named in config.json (or takes a local copy with --from), checks the
# SHA-256 of the compressed file, decompresses it and checks the SHA-256 of the table.
# The scorer checks the table's SHA-256 again every time it runs.
# A board with a base of its own (config.json, "bases") has a table of its own: name the board.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/lib.sh"
[ $# -eq 1 ] || { [ $# -eq 3 ] && [ "$2" = "--from" ]; } || die "usage: fetch_base_table.sh DEST [--from FILE.zst]"
DEST=$1
WANT=$(cfg base_table.sha256); WANT_ZST=$(cfg base_table.zst_sha256)
if [ -f "$DEST" ] && [ "$(sha256_of "$DEST")" = "$WANT" ]; then
  echo "fetch_base_table: $DEST is the published table"; exit 0
fi
TMP="$DEST.tmp.zst"
if [ $# -eq 3 ]; then
  cp "$3" "$TMP"
else
  curl --fail --silent --show-error --location --max-filesize 200000000 -o "$TMP" "$(cfg base_table.url)"
fi
[ "$(sha256_of "$TMP")" = "$WANT_ZST" ] || { rm -f "$TMP"; die "the compressed table does not have the pinned SHA-256"; }
zstd -q -d -f "$TMP" -o "$DEST.tmp"
rm -f "$TMP"
[ "$(sha256_of "$DEST.tmp")" = "$WANT" ] || { rm -f "$DEST.tmp"; die "the table does not have the pinned SHA-256"; }
mv "$DEST.tmp" "$DEST"
echo "fetch_base_table: wrote $DEST ($(wc -c < "$DEST") bytes)"
