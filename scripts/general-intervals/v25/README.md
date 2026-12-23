# Programs for version 25 (Theorems 9.76–9.89)

Paper: [`../../../papers/general-intervals/paper.md`](../../../papers/general-intervals/paper.md), Theorems 9.76–9.89, with the appendix `tw.md`.
AI-written research programs, kept as they were run (paths made relative). Python 3, no other packages. No human has checked them.
**None of these computations is used in a proof**; they are checks and examples. In the output, "Lemma 4.1", "5.1" and "9.2" are the numbers of the reports ANS-347 and ANS-345: "Lemma 4.1 form" is the conclusion of Lemma 9.81 of the paper.

Run the programs from this folder. `chk345.py`, `mixswap.py` (with a rank) and `ex700.py` use the folder [`../v24/`](../v24/README.md):
first `cd ../v24; mkdir -p out; python3 side.py 5`. For rank six also `gunzip -k delta6.tsv.gz covers6.tsv.gz; python3 side.py 6`.

| file | purpose | usage | time |
|---|---|---|---|
| `chk345.py` | Observation 9.88 (a): Lemma 9.78, Theorems 9.79, 9.82, 9.83 and Proposition 9.86 (1) on the complete lists of ranks five and six; Example 9.87 (a) | `python3 chk345.py 5 0 1` (rank, part, number of parts), `python3 chk345.py ex` | seconds in rank five |
| `ex700.py` | Example 9.87 (a): number of elements, orbit of the mark | `python3 ex700.py` | 2 minutes |
| `lem41.py` | Example 9.87 (b); Lemma 9.81 for automorphisms (at most 50 per family) | `python3 lem41.py` | seconds |
| `lem41b.py` | Lemma 9.81 for isomorphisms to other families; the excluded case J = aa, in which the conclusion fails | `python3 lem41b.py` | seconds |
| `mixswap.py` | the exchange in the proof of Theorem 9.77, for every mixed fibre; library of the other programs | `python3 mixswap.py ex`, `python3 mixswap.py 5 0 1` | seconds |
| `mixsyn.py`, `mixsyn2.py` | random intervals of higher rank with mixed fibres, tested by `mixswap.py`; the number found depends on the seed and on the time | `python3 mixsyn2.py 1 15` (seed, seconds) | as chosen |

## `rank7sample/`: Observation 9.88 (b)

A biased sample of 32,227 types of rank seven, **not a census**. The programs are independent of those above. Run them from the folder `rank7sample/`.

| file | purpose |
|---|---|
| `recount.py` (Codex) | recounts the numbers of Observation 9.88 (b) from `logs/`: 47,492 elements, 94,984 pairs. It does not repeat the tests |
| `logs/` | the output of the tests: `f7_*` (first part), `u7_old` (second part), `u7_1`–`u7_3` (third part). In each line, `cx:010` means: the outer atom cx is not in the orbit of the mark, (M) holds, (N) does not |
| `indep.py`, `core.py`, `tw.py`, `sobs.py`, `fast.py` | library: intervals and realizations from the definitions, orbits, twists, conditions (M) and (N) |
| `cat34.txt` | the reduced sum-free types of ranks three and four, used to recognize lower intervals |
| `delta7s.tsv.gz`, `order7.py`, `runf.py` | first part: `gunzip -k delta7s.tsv.gz; python3 order7.py; python3 runf.py delta7s.tsv 0 6 40 full ord7_0.txt` (first row, last row, seconds) |
| `runt.py`, `sums.py` | second and third part: `python3 runt.py list.txt 40` (seconds) for a list with lines `type\|W\|y`; summary of an output |
| `samp7.py`, `samp7b.py` | the selection of the second and third part. They need the complete output of the enumeration of rank seven ([`../rank7/`](../rank7/README.md)) as a folder `out7/`, which is not included |

A list for `runt.py` can be taken from a log: `gzip -dc logs/u7_1.txt.gz | awk '/ S /{print $2"|"$3"|"$4}' | uniq | head -20 > list.txt`.
