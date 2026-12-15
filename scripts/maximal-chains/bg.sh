cd ./
for n in 11 12; do
  shapes=$(python3 -c "from core import partitions; print(' '.join(','.join(map(str,p)) for p in partitions($n)))")
  timeout 1800 python3 run_sym.py Z data_Z_sym$n.jsonl $shapes > log_$n.txt 2>&1
done
