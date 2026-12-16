#!/bin/bash
# Regression: in Kissat 4.0.4, the assertion in
# kissat_backtrack_propagate_and_flush_trail (backtrack.c) that propagation
# after backtracking to the root level finds no conflict was false on these
# CNFs. Rewatching clauses during reduce at a decision level above 0 could
# watch a true literal together with a false literal that was not the latest
# one on the trail (with chronological backtracking the trail is not sorted by
# level), so a propagation was missed. With the options below, release C
# Kissat 4.0.4 printed `s SATISFIABLE` when `--walkeffort=0` was given and
# crashed in the walker otherwise. Kissat 4.0.5 watches the false literal
# latest on the trail (kissat_sort_literals, sort.c). Both CNFs are
# unsatisfiable: the port must print `s UNSATISFIABLE`, without panics, within
# the time limit.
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
  if [ $rc -ne 20 ] || [ "$st" != "s UNSATISFIABLE" ] || grep -qi 'panic\|index out of bounds' <<<"$out"; then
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
