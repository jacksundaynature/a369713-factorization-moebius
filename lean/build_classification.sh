#!/bin/sh
# Compiles the modules of the classification theorem (paper 5, Theorem 1.1) in order.
# Usage, from a Lake project that provides Mathlib:
#   sh /path/to/lean/build_classification.sh /path/to/lean /path/to/empty/output/dir
# Needs about 6 GB of memory and about 12 minutes; prints the axioms of the main theorem.
set -e
SRC=$1; OUT=$2
mkdir -p "$OUT"
for m in Base Normal C A B S Local2 Local3 ThmB Cconv Cor Decomp LocalIso K Main Theorem Strong Strong2 Upper Upper2 UpperR Upper3 Upper4 UpperD Distinct Aut Aut2 Aut3 Upper5 MultiA1 MultiA2 MultiA3 MultiA4 MultiA MultiS5 MultiA5 MultiS4 MultiMain MultiB Multi MultiCov MultiB3 MultiS1 MultiS2 MultiS3 MultiT3 MultiT3b MultiT3c MultiT3d MultiT3e Multi3 MultiTwo MultiSmall MultiTwoA Multi6 MultiExc MultiLow UpperAll UpperAut UpperAut6 UpperNat; do
  cp "$SRC/Classification$m.lean" "$OUT/"
  echo "== Classification$m"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$OUT lean -R $OUT -o $OUT/Classification$m.olean $OUT/Classification$m.lean" > "$OUT/$m.log" 2>&1 || { cat "$OUT/$m.log"; exit 1; }
  grep -E "sorryAx|error" "$OUT/$m.log" && exit 1
done
grep "depends on axioms" "$OUT/Theorem.log"
echo OK
