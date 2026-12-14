#!/bin/sh
# Differential test of the kitten port: random scripts of kitten API calls
# (gen.py) are run by a C driver linked against Kissat (driver.c) and by the
# Lean driver (test/KittenDriver.lean); the outputs must be identical.
#
# usage: KISSAT_DIR=<Kissat 4.0.4 checkout with build/libkissat.a> \
#          run.sh [<seed> [<sequences> [<pick checks>]]]
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
KDIR=${KISSAT_DIR:?set KISSAT_DIR to a Kissat 4.0.4 checkout with a release build}
SEED=${1:-1}
COUNT=${2:-1000}
PICKS=${3:-10000}
BUILD="$ROOT/.lake/build/kittentest-c"
mkdir -p "$BUILD"
# Same configuration as the release library (NDEBUG changes the layout of
# the solver structure).
${CC:-cc} -O2 -std=c99 -Wall -DNDEBUG -I"$KDIR/src" -o "$BUILD/driver" \
  "$HERE/driver.c" "$KDIR/build/libkissat.a" -lm
(cd "$ROOT" && lake build kittentest >/dev/null)
python3 "$HERE/gen.py" "$SEED" "$COUNT" "$PICKS" > "$BUILD/script.txt"
"$BUILD/driver" "$BUILD/script.txt" > "$BUILD/c.out"
"$ROOT/.lake/build/bin/kittentest" "$BUILD/script.txt" > "$BUILD/lean.out"
python3 "$HERE/stats.py" "$BUILD/script.txt" "$BUILD/c.out"
if cmp -s "$BUILD/c.out" "$BUILD/lean.out"; then
  echo "kitten test PASSED (seed $SEED, $COUNT sequences," \
    "$(wc -l < "$BUILD/c.out" | tr -d ' ') output lines identical)"
else
  diff "$BUILD/c.out" "$BUILD/lean.out" | head -20
  echo "kitten test FAILED (seed $SEED)"
  exit 1
fi
