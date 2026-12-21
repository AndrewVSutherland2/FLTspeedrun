#!/usr/bin/env bash
# Prepare a GitHub-hosted Ubuntu runner for the judge.  Trusted code: it reads no
# contestant input.  Every download is retried; elan is pinned by hash, and the judge
# scripts check the commit of each Lean toolchain before they use it.
#
#   prepare_host.sh [--free-disk GB] [--sandbox] [--toolchain NAME]...
#
#   --free-disk GB    fail unless GB gigabytes are free on the work disk, after deleting
#                     preinstalled SDKs that the judge never uses if that is needed
#   --sandbox         install bubblewrap if it is missing and let it create user
#                     namespaces (Ubuntu 24.04 denies that to unprivileged programs)
#   --toolchain NAME  install elan and this Lean toolchain, and put elan on PATH for
#                     the following steps
set -euo pipefail

ELAN_VERSION=v4.5.0
ELAN_SHA256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
ELAN_URL=https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz

retry() { # retry N COMMAND...
  local n=$1 i
  shift
  for ((i = 1; i <= n; i++)); do
    if "$@"; then return 0; fi
    if ((i < n)); then
      echo "prepare_host: attempt $i of $n failed: $1; retrying" >&2
      sleep $((15 * i))
    fi
  done
  return 1
}

free_gb() { df --output=avail -BG "${RUNNER_TEMP:-$PWD}" | tail -n 1 | tr -dc '0-9'; }

free_disk() {
  local need=$1 dir
  if (($(free_gb) < need)); then
    for dir in /usr/local/lib/android /usr/share/dotnet /opt/hostedtoolcache/CodeQL /opt/ghc \
      /usr/local/.ghcup /usr/share/swift /usr/local/share/powershell /opt/microsoft /opt/google; do
      (($(free_gb) >= need + 4)) && break
      sudo rm -rf "$dir"
    done
  fi
  echo "prepare_host: $(free_gb) GB free, $need GB needed"
  if (($(free_gb) < need)); then
    echo "::error::only $(free_gb) GB of disk are free; the job needs $need GB"
    exit 1
  fi
}

# apt-get update exits with an error if any one source fails, and the runner image lists
# sources that the judge never uses (on 2026-12-21 packages.microsoft.com answered 403 and
# stopped a record job).  Its status is therefore not used: Ubuntu's own indexes are
# refreshed whatever the other sources do, and what counts is that the package installs.
apt_install() {
  sudo apt-get update --quiet \
    || echo "prepare_host: apt-get update reported errors; installing anyway" >&2
  sudo apt-get install --yes --quiet --no-install-recommends "$@"
}

enable_sandbox() {
  if ! command -v bwrap > /dev/null 2>&1; then
    retry 3 apt_install bubblewrap
  fi
  if [ -e /proc/sys/kernel/apparmor_restrict_unprivileged_userns ]; then
    sudo sysctl --quiet --write kernel.apparmor_restrict_unprivileged_userns=0
  fi
  echo "prepare_host: $(bwrap --version)"
}

install_elan() {
  export PATH="$HOME/.elan/bin:$PATH"
  if ! command -v elan > /dev/null 2>&1; then
    local tmp
    tmp=$(mktemp -d)
    retry 4 curl --silent --show-error --fail --location --proto '=https' --max-time 300 \
      --output "$tmp/elan.tar.gz" "$ELAN_URL"
    echo "$ELAN_SHA256  $tmp/elan.tar.gz" | sha256sum --check --quiet -
    tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
    "$tmp/elan-init" -y --no-modify-path --default-toolchain none
    rm -rf "$tmp"
  fi
  if [ -n "${GITHUB_PATH:-}" ]; then echo "$HOME/.elan/bin" >> "$GITHUB_PATH"; fi
  echo "prepare_host: $(elan --version)"
}

install_toolchain() {
  [[ $1 =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]] || {
    echo "prepare_host: unexpected toolchain name: $1" >&2
    exit 2
  }
  # Installs the toolchain if it is missing and succeeds if it is already there.
  retry 4 elan run --install "$1" lean --version
}

disk=0
sandbox=0
toolchains=()
while (($#)); do
  case $1 in
    --free-disk) disk=${2:?} && shift 2 ;;
    --sandbox) sandbox=1 && shift ;;
    --toolchain) toolchains+=("${2:?}") && shift 2 ;;
    *) echo "usage: prepare_host.sh [--free-disk GB] [--sandbox] [--toolchain NAME]..." >&2 && exit 2 ;;
  esac
done

if ((disk > 0)); then free_disk "$disk"; fi
if ((sandbox)); then enable_sandbox; fi
if ((${#toolchains[@]})); then
  install_elan
  for t in "${toolchains[@]}"; do install_toolchain "$t"; done
fi
