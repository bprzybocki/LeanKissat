#!/bin/bash
# Regression: the assertion backtrack.c:172 (no conflict in
# kissat_backtrack_propagate_and_flush_trail) is false in Kissat 4.0.4.
# Both CNFs are unsatisfiable. With the options below, release C Kissat 4.0.4
# prints `s SATISFIABLE` when `--walkeffort=0` is given and crashes in the
# walker otherwise. The port stops on the bpft conflict, so it must print
# `s UNKNOWN`, without panics, within the time limit.
# Usage: run.sh [LKISSAT]
set -u
D=$(cd "$(dirname "$0")" && pwd)
LK=${1:-$D/../../../.lake/build/bin/lkissat}
LIMIT=${LIMIT:-60}
fail=0
check () {
  local name=$1 cnf=$2; shift 2
  local out rc st
  out=$(perl -e 'alarm shift; exec @ARGV' "$LIMIT" "$LK" "$@" "$D/$cnf" 2>&1); rc=$?
  st=$(grep '^s ' <<<"$out")
  if [ $rc -ne 0 ] || [ "$st" != "s UNKNOWN" ] || grep -qi 'panic\|index out of bounds' <<<"$out"; then
    echo "FAIL $name: rc=$rc ${st:-no status line}"; fail=1
  else
    echo "ok   $name: $st"
  fi
}
SMALL="--stable=2 --chronolevels=0 --preprocess=0 --rephaseinit=10 --rephaseint=10 --reduceinit=21"
NEAR="--stable=2 --preprocess=0 --simplify=0"
check small_walk0 small.cnf $SMALL --walkeffort=0
check small_walk  small.cnf $SMALL
check near_walk0  near_default.cnf $NEAR --walkeffort=0
check near_walk   near_default.cnf $NEAR
exit $fail
