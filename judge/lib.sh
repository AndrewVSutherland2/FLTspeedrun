# Shared helpers for the judge's shell scripts (POSIX sh; source this file).
# HERE must be set to the judge/ directory before sourcing.

die() { echo "$0: $*" >&2; exit 2; }

# Optional alternative configuration (tests use one with shorter limits).
: "${FLT_JUDGE_CONFIG:=$HERE/config.json}"
# FLT_JUDGE_BOARD=NAME: work for this board, which matters only if it has a base of its own
# (judge/cfg.py).  Without it the scripts work with the frozen base of the season.
cfg() { python3 -I "$HERE/cfg.py" --config "$FLT_JUDGE_CONFIG" ${FLT_JUDGE_BOARD:+--board "$FLT_JUDGE_BOARD"} "$@"; }

# judge/base/modules.py for the base in use
base_modules() {
  python3 -I "$HERE/base/modules.py" "$@" --config "$FLT_JUDGE_CONFIG" ${FLT_JUDGE_BOARD:+--board "$FLT_JUDGE_BOARD"}
}

# Where built tools live (the pinned lean4export).  Override with FLT_JUDGE_HOME.
: "${FLT_JUDGE_HOME:=${XDG_CACHE_HOME:-$HOME/.cache}/fltspeedrun}"

# toolchain_dir build|judging
# Prints the directory of the pinned Lean toolchain, installing it with elan if it is
# missing, and checks that its lean binary reports the pinned commit.
# FLT_TOOLCHAIN_BUILD / FLT_TOOLCHAIN_JUDGING override the location (not the check).
toolchain_dir() {
  _name=$(cfg "$1.toolchain") || exit 2
  _hash=$(cfg "$1.lean_githash") || exit 2
  case $1 in
    build) _dir=${FLT_TOOLCHAIN_BUILD:-} ;;
    judging) _dir=${FLT_TOOLCHAIN_JUDGING:-} ;;
    *) die "toolchain_dir: unknown toolchain $1" ;;
  esac
  if [ -z "$_dir" ]; then
    command -v elan >/dev/null 2>&1 || die "elan not found; install it or set FLT_TOOLCHAIN_BUILD / FLT_TOOLCHAIN_JUDGING"
    _dir=$(elan run --install "$_name" lean --print-prefix) || die "cannot install toolchain $_name"
  fi
  "$_dir/bin/lean" --version | grep -q "commit $_hash" \
    || die "toolchain in $_dir is not $_name (commit $_hash)"
  echo "$_dir"
}

# bundled_exporter: the name of the exporter in the build toolchain, for a base whose toolchain has
# one (config.json, "export": "exporter"); nothing for a base with the pinned lean4export.
bundled_exporter() { cfg export.exporter 2>/dev/null || true; }

# exporter_path TC
# Prints the path of the exporter of the base in use: the one of the build toolchain in TC, or the
# lean4export that judge/build_lean4export.sh built.
exporter_path() {
  _x=$(bundled_exporter)
  if [ -n "$_x" ]; then _x="$1/bin/$_x"; else _x="$FLT_JUDGE_HOME/lean4export/.lake/build/bin/lean4export"; fi
  [ -x "$_x" ] || die "no exporter at $_x (run judge/build_lean4export.sh)"
  echo "$_x"
}

sha256_of() { sha256sum "$1" | cut -d' ' -f1; }
