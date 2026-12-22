# Theorem 9.45: every reduced sum-free pair of rank five

```
clang++ -O2 -std=c++17 -o enum enum.cpp && mkdir -p out && export PYTHONHASHSEED=0
for n in 6 7 8 9 10; do ./enum 5 $n out/s5-$n.txt 4 && python3 make_types.py 5 $n; done
python3 diag.py 5 6 7 8 9 10
```
(`python3 diag.py 4 5 6 7 8` and `3 4 5 6` after the same steps for ranks four and three.) C++17 and the Python standard library; a
few minutes in all. Method and completeness: `PROOF.md`. `WORKERS` sets the number of processes.

| \|W\| | 6 | 7 | 8 | 9 | 10 | all |
|---|---|---|---|---|---|---|
| types up to renaming the values | 1,216 | 2,499 | 3,968 | 5,913 | 2,330 | 15,926 |
| isomorphism classes of intervals | 1,216 | 2,395 | 2,650 | 1,786 | 231 | 8,231 |

Classes of diagrams: 8,231. A first version of `enum.cpp` missed 17 types (2 with |W| = 7, 15 with |W| = 8) because a shared vector was
overwritten; this was found by comparison with the older catalogue of rank five and corrected before the results were used.
`referee322/`, `referee323/`: programs of the referee (OpenAI Codex) for ANS-322 (example in its Section 4) and ANS-323.
