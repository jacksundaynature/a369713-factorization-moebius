#!/bin/bash
# Ranks five and six: the types found by enumD are exactly the types of the complete lists that have an unprotected element of type Delta by the definition
# (c^2xe is not a group; the interval of every cover is one of C1, ..., C5).  Then numerical searches (brute7).   usage: ./check56.sh [LIST5 [LIST6]]
# LIST5, LIST6: output folders of ../rank6/run.sh 5 and ../rank6/run.sh 6 (default ../rank6/out5, ../rank6/out6; the second takes hours to make; missing lists are skipped)
cd "$(dirname "$0")"; export LC_ALL=C; C="${CXX:-c++} -O3 -march=native -std=c++20 -pthread"; bad=0; mkdir -p chk
$C -o marks marks.cpp && $C -o brute7 brute7.cpp || exit 1
for R in 5 6; do L=${1:-../rank6/out$R}; [ $# -gt 0 ] && shift; [ $R = 5 ] && V=9 || V=11
  ./run.sh $R chk/out$R > chk/run$R.log 2>&1 || { echo "FAIL run.sh $R"; exit 1; }; cut -d'|' -f2 chk/out$R/types.txt | sort -u > chk/$R.found
  if [ -f $L/types.txt ]; then python3 states.py $L | ./marks $R 2> chk/marks$R.log > chk/marks$R.tsv; awk -F'\t' '$16==0&&$17==0{print $1}' chk/marks$R.tsv | sort -u > chk/$R.known
    cmp -s chk/$R.found chk/$R.known && echo "ok   rank $R: $(($(wc -l < chk/$R.found))) types, equal to the complete list" || { echo "FAIL rank $R"; bad=1; }
  else echo "skip rank $R: no list $L"; fi
  ./brute7 $R $V 0 1 2> chk/brute$R.log | cut -d'|' -f2 | sort -u > chk/$R.brute; m=$(comm -23 chk/$R.brute chk/$R.found | wc -l)
  [ $m -eq 0 ] && [ -s chk/$R.brute ] && echo "ok   rank $R: $(($(wc -l < chk/$R.brute))) types of the numerical search, none missing" || { echo "FAIL rank $R: numerical search"; bad=1; }
done; exit $bad
