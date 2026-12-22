#!/bin/bash
# Types with a free element of type Delta in rank R (5, 6 or 7; default 7): enumeration, types, comparison.  WORKERS = threads/processes (default 3).
# Uses core.h, tdiag.cpp and check.py of ../rank6 (or RANK6=folder).  Finished parts are kept, so it can be started again.   usage: ./run.sh [R [outdir]]
set -u; export R=${1:-7}; export O=${2:-out$R}; J=${WORKERS:-3}; cd "$(dirname "$0")"; S=${RANK6:-../rank6}; export LC_ALL=C; mkdir -p $O/states $O/types $O/cmp
CXX="${CXX:-c++} -O3 -march=native -std=c++20 -pthread"; [ enumD -nt enumD.cpp ] || $CXX -I$S -o enumD enumD.cpp || exit 1; [ -x tdiag ] || $CXX -o tdiag $S/tdiag.cpp || exit 1
log(){ echo "$(date +%H:%M:%S) $*" | tee -a $O/log.txt; }
# 1. enumeration for every |W| = n and number d of different values
for n in $(seq $((R+3)) $((2*R-1))); do for d in $(seq 3 $((n-2))); do s=$O/states/s$n-$d.txt; [ -f $s ] && continue
  ./enumD $R $n $s.tmp $J $d $d 1000000 > $s.log 2>/dev/null && grep -q "DONE.*left=0" $s.log && mv $s.tmp $s && log "$(grep DONE $s.log)" || { log "FAIL $s"; exit 1; }
done; done; rm -f $O/states/*.stack
# 2. one record per state, in pieces of 20,000 states
[ -f $O/types/jobs ] || { for s in $O/states/s*.txt; do b=$(basename $s .txt); L=$(($(wc -l < $s))); a=1; while [ $a -le $L ]; do e=$((a+19999)); [ $e -gt $L ] && e=$L; echo "$b $a $e"; a=$((e+1)); done; done > $O/types/jobs.tmp && mv $O/types/jobs.tmp $O/types/jobs; }
piece(){ o=$O/types/$1-$2.rec; [ -f $o ] && return 0; sed -n "$2,$3p" $O/states/$1.txt | ./tdiag s $R 2> $o.err | awk -F'|' -v OFS='|' -v b=$1 -v a=$2 '{$8=b ":" ($8+a-1); print}' > $o.tmp
  [ $(($(wc -l < $o.tmp))) -eq $(($3-$2+1)) ] && mv $o.tmp $o || { echo "FAIL $o" | tee -a $O/log.txt; return 255; }; }
export -f piece; xargs -P $J -L 1 bash -c 'piece "$@"' _ < $O/types/jobs || exit 1; log "types of all states: done"
# 3. states of equal type hash: compare the full canonical forms; 4. groups of equal hI with at least two types, at most 500 groups per file
[ -f $O/types.txt ] || { cat $O/types/*.rec | sort -t'|' -k2,2 -k8,8 -S 4G > $O/records.txt && python3 $S/check.py types $O $R > $O/types.log && mv $O/types.tmp $O/types.txt || { log "FAIL step 3"; exit 1; }; log "$(cat $O/types.log)"; }
[ -f $O/cmp/ready ] || { rm -f $O/cmp/g*; python3 $S/check.py buckets $O || exit 1; for g in $O/cmp/g*.txt; do split -l 500 -a 3 $g ${g%.txt}_ && rm $g || exit 1; done; for g in $O/cmp/g*_*; do mv $g $g.txt; done; touch $O/cmp/ready; }
# 5. in every group: diagrams up to isomorphism, then intervals of representatives of different diagram classes
group(){ o=${1%.txt}.out; [ -f $o ] && return 0; ./tdiag c $R < $1 > $o.tmp && tail -1 $o.tmp | grep -q "^groups" && mv $o.tmp $o || { echo "FAIL $1" | tee -a $O/log.txt; return 255; }; }
export -f group; ls $O/cmp/g*.txt | xargs -P $J -n 1 bash -c 'group "$@"' _ || exit 1; log "comparison: done"
python3 $S/check.py summary $O | tee $O/summary.md
