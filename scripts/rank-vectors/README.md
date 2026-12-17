# Is a type determined by the rank vector of its poset?

Open problem 1 of `../../papers/automorphisms/paper.md`.

* `rankvec.py`: the numbers of partitions with at most k blocks (Burnside), and which k are needed to separate all types of a given mass. Separation is decided modulo two primes, so "separated" is rigorous.
* `check_formula.py`: the formula against direct generation, all 66 types of mass at most 8.
* `three.py`: exact; for masses 3 to 62 the numbers for at most 2 and at most 3 blocks separate all types.
* `hunt3.py`, `check71.py`: at mass 71 they do not: (26,23,9,7,6) and (31,14,13,8,5). Four blocks separate this pair.

AI-written; not checked by a human.
