#!/bin/bash
# usage: python3 judge/lines/local.py --env bash judge/lines/test/run_ex.sh [EXAMPLE ...]   compile each example as the build does (meta.restrict), then count it
T=$(dirname "$(realpath "$0")"); cd $T/ex; M=/tmp/flt-lines-code-ran; rm -f $M
for e in ${@:-*}; do
  b=$(cd $e && timeout 600 elan run leanprover/lean4:v4.38.0-rc2 lean -Dmeta.restrict=true -DautoImplicit=false FLT.lean 2>&1); s=$?
  w=$(grep -c ambiguousOpen <<< "$b"); m=$(grep -m1 'error' <<< "$b" | cut -c1-110)
  echo "$e | build exit $s, ambiguousOpen $w $m"
  python3 $T/../count_entry.py $e -j 1 --tmp $T --build-log <(echo "$b") > $T/out.json; s=$?
  python3 -c "import json,sys; j=json.load(open('$T/out.json')); print('    counter exit $s, score', j['score'], 'tokens', j['tokens'], j['errors'], j['numViolations'], [v[:110] for v in j['violations'][:3]])"
  test -e $M && echo "    CODE RAN"; rm -f $M $T/out.json
done
