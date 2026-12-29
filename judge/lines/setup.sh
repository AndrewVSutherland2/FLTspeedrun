#!/bin/sh
# setup.sh DIR
#
# Installs the counter of the leaderboard "lines" in DIR, which judge/lines/measure.py --counter takes.
# What the counter is given and what it must print: see measure.py.  The command that is run is
# in judge/config.json ("line_counter"): DIR/count, on the proof directory.
#
# THE COUNTER IS NOT CHOSEN YET.  Until this script installs one it fails, so that the judge reaches no
# verdict on the board.  The rules of the counting belong in the counter; those that need no Lean are
# in source_rules.py.
set -eu
[ $# -eq 1 ] || { echo "usage: setup.sh DIR" >&2; exit 2; }
echo "setup.sh: there is no counter of the lines yet, so nothing on this leaderboard can be judged" >&2
exit 2
