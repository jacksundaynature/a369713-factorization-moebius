#!/bin/sh
# Runs the searches reported in Section 7 one after the other (about 25 minutes in all); output: results.txt
export PYTHONDONTWRITEBYTECODE=1
O=results.txt; : > $O
run() { echo "### python3 $*" >> $O; python3 "$@" >> $O 2>&1; echo "exit status $?" >> $O; }
run test87.py
run libtest.py
run family.py 4 R2_u3v
run kernel.py 3 2
run kernel2.py 2 2
run kernel_gen.py 2
run search2.py 2 6 7 3 1 4 3600 "" 14
run search2.py 3 3 8 1 1 4 3600
run mutate.py 3
