#!/bin/sh
# Compiles the modules for Paper 6 (general intervals) in order and prints the axioms of the theorems.
# Usage, from a Lake project that provides Mathlib:
#   sh /path/to/lean/general-intervals/build.sh /path/to/lean/general-intervals /path/to/empty/output/dir
set -e
SRC=$1; OUT=$2
mkdir -p "$OUT"
for m in GenDefs GenProd GenCov GenLC GenSame GenNat GenGlue GenSep; do
  cp "$SRC/$m.lean" "$OUT/"
  echo "== $m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT lean -R $OUT -o $OUT/$m.olean $OUT/$m.lean" > "$OUT/$m.log" 2>&1 || { cat "$OUT/$m.log"; exit 1; }
  if grep -E "sorryAx|error" "$OUT/$m.log"; then exit 1; fi
  grep "depends on axioms" "$OUT/$m.log" || true
done
echo OK
