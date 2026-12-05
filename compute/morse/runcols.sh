#!/bin/bash
# ones-free column k=18..30 and one-one column k=18..28, 4 parallel workers
jobs_list=""
for k in 18 20 22 24 26 28 30; do jobs_list="$jobs_list o0_$k"; done
for k in 18 20 22 24 26 28; do jobs_list="$jobs_list o1_$k"; done
run(){ j=$1; o=${j:1:1}; k=${j#*_}; nice -n 15 ./bhc3 $k 1 0 $o > col_$j.txt 2>&1; }
export -f run
printf "%s\n" $jobs_list | xargs -P 4 -I{} bash -c 'run {}'
