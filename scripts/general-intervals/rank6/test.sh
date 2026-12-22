#!/bin/bash
# Regression tests (about a minute, 3 threads; files in test_tmp).  1: lookup hashes shortened to 6 bits, so that collisions occur in almost every state, must not change any
# record.  2: address and undefined-behaviour checks.  3: thread checks.  4: a run stopped and resumed gives the same types.
cd "$(dirname "$0")"; T=$PWD/test_tmp; mkdir -p $T; C="${CXX:-c++} -std=c++20 -pthread"; ok=0
for f in enum6 tdiag; do $C -O3 -march=native -o $T/$f $f.cpp || exit 1; done
$C -O3 -march=native -DTEST_HASH_BITS=6 -o $T/short tdiag.cpp; $C -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -DTEST_HASH_BITS=6 -o $T/san tdiag.cpp
$C -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -o $T/esan enum6.cpp; $C -O1 -fsanitize=thread -o $T/etsan enum6.cpp
types(){ $T/tdiag s $1 2>/dev/null < $2 | cut -d'|' -f2 | sort -u; }
check(){ if "${@:2}"; then echo "ok   $1"; else echo "FAIL $1"; ok=1; fi; }
for a in "5 8 1 8" "6 9 1 5" "6 12 1 6"; do set -- $a; s=$T/s; $T/enum6 $1 $2 $s 3 $3 $4 > /dev/null 2>&1
  $T/tdiag s $1 < $s > $T/a 2>/dev/null; $T/short s $1 < $s > $T/b 2> $T/e; check "short hashes, r n dmin dmax = $a: $(cat $T/e)" cmp -s $T/a $T/b
  head -400 $s | $T/san s $1 > $T/c 2>/dev/null; head -400 $T/a > $T/d; check "sanitizers in tdiag" cmp -s $T/c $T/d
  types $1 $s > $T/t; for x in esan etsan; do $T/$x $1 $2 $T/u 3 $3 $4 > /dev/null 2> $T/e; check "$x: no report" test ! -s $T/e; types $1 $T/u > $T/v; check "$x: same types ($(($(wc -l < $T/t))))" cmp -s $T/t $T/v; done
done
$T/enum6 6 10 $T/s 3 1 5 > /dev/null 2>&1; types 6 $T/s > $T/t; k=0; $T/enum6 6 10 $T/w 3 1 5 0.3 > $T/o 2>/dev/null
while grep -q STOPPED $T/o && [ $k -lt 200 ]; do k=$((k+1)); $T/enum6 6 10 $T/w 3 1 5 0.3 r > $T/o 2>/dev/null; done
types 6 $T/w > $T/v; check "resumed $k times, states $(($(wc -l < $T/s))) and $(($(wc -l < $T/w))), types $(($(wc -l < $T/t)))" cmp -s $T/t $T/v
rm -f $T/*; rmdir $T; exit $ok
