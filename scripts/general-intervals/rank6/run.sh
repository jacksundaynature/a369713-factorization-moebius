#!/bin/bash
# Conjecture 9.39 in rank R (default 6): enumeration, types, comparison.  WORKERS = threads/processes (default 3).
# Every step skips finished parts, so the script can be started again after an interruption.   usage: ./run.sh [R [outdir]]
set -u; R=${1:-6}; O=${2:-out$R}; J=${WORKERS:-3}; cd "$(dirname "$0")"; export R O; export LC_ALL=C; mkdir -p $O/states $O/types $O/cmp
CXX=${CXX:-c++}; for f in enum6 tdiag; do [ $f -nt $f.cpp ] || $CXX -O3 -march=native -std=c++20 -pthread -o $f $f.cpp || exit 1; done
log(){ echo "$(date +%H:%M:%S) $*" | tee -a $O/log.txt; }
# 1. enumeration, one run for every |W| = n and number d of different values
for n in $(seq $((R+1)) $((2*R))); do for d in $(seq 1 $n); do s=$O/states/s$n-$d.txt; [ -f $s ] && continue
  ./enum6 $R $n $s.tmp $J $d $d 1000000 > $s.log 2>/dev/null && grep -q "DONE.*left=0" $s.log && mv $s.tmp $s && log "$(grep DONE $s.log)" || { log "FAIL $s"; exit 1; }
done; done; rm -f $O/states/*.stack
# 2. one record per state, in pieces of 200,000 states
[ -f $O/types/jobs ] || { for s in $O/states/s*.txt; do b=$(basename $s .txt); L=$(($(wc -l < $s))); a=1; while [ $a -le $L ]; do e=$((a+199999)); [ $e -gt $L ] && e=$L; echo "$b $a $e"; a=$((e+1)); done; done > $O/types/jobs.tmp && mv $O/types/jobs.tmp $O/types/jobs; }
piece(){ o=$O/types/$1-$2.rec; [ -f $o ] && return 0; sed -n "$2,$3p" $O/states/$1.txt | ./tdiag s $R 2> $o.err | awk -F'|' -v OFS='|' -v b=$1 -v a=$2 '{$8=b ":" ($8+a-1); print}' > $o.tmp
  [ $(($(wc -l < $o.tmp))) -eq $(($3-$2+1)) ] && mv $o.tmp $o || { echo "FAIL $o" | tee -a $O/log.txt; return 255; }; }
export -f piece; xargs -P $J -L 1 bash -c 'piece "$@"' _ < $O/types/jobs || exit 1; log "types of all states: done"
# 3. states of equal type hash: compare the full canonical forms; 4. buckets of equal hI with at least two types
[ -f $O/types.txt ] || { cat $O/types/*.rec | sort -t'|' -k2,2 -k8,8 -S 4G > $O/records.txt && python3 check.py types $O $R > $O/types.log && mv $O/types.tmp $O/types.txt || { log "FAIL step 3"; exit 1; }; log "$(cat $O/types.log)"; }
[ -f $O/cmp/ready ] || { python3 check.py buckets $O && touch $O/cmp/ready || exit 1; }
# 5. in every bucket: diagrams up to isomorphism, then intervals of representatives of different diagram classes
group(){ o=${1%.txt}.out; [ -f $o ] && return 0; ./tdiag c $R < $1 > $o.tmp && tail -1 $o.tmp | grep -q "^groups" && mv $o.tmp $o || { echo "FAIL $1" | tee -a $O/log.txt; return 255; }; }
export -f group; ls $O/cmp/g*.txt 2>/dev/null | xargs -P $J -n 1 bash -c 'group "$@"' _ || exit 1; log "comparison: done"
python3 check.py summary $O | tee $O/summary.md
