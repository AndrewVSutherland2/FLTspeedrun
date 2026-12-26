#!/usr/bin/env bash
# setup.sh DEST: installs on the runner what count.py needs, in the directory DEST.
#
# PLACEHOLDER: the counter is not written yet, so this fails.  cost.yml calls it once in each job
# that counts, after .github/scripts/prepare_host.sh (bubblewrap, elan, the judge's Lean).  It has
# to pin what it downloads by hash and to repeat a download that fails.
set -euo pipefail

echo "site/cost/setup.sh: the counter of the checking cost is not in the repository yet" >&2
exit 1
