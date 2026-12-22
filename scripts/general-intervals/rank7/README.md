# Rank seven: the interval determines the diagram (Conjecture 9.39)

Conjecture 9.39 of paper 6 (`papers/general-intervals/paper.md`) holds in rank seven: reduced sum-free pairs with isomorphic intervals [W,y] have
isomorphic diagrams D -> [W,y]. Computer-assisted; there is no bound on the values. Proof and completeness: `PROOF.md`.

Unlike in ranks five and six (`../rank5_diagram`, `../rank6`), not all types are listed. By Theorems 9.49 and 9.51 a counterexample would consist of two pairs that both have an *unprotected* element of type
Delta (no group c^2xe, and the lower interval of every cover is one of C1, ..., C5). The programs list all types with such an element and compare them.
So the result depends on these two theorems and on the finite classification in rank four behind Lemma B of `PROOF.md` (unprotected elements satisfy three arithmetic conditions). Lemma B was derived twice independently, by
OpenAI Codex (`../../../reviews/ANS-332-codex-unprotected-marks.md`) and in a note by Anthropic Claude; both derivations depend on rank four.

```
WORKERS=3 ./run.sh 7                        # everything; can be interrupted and started again (finished parts are kept)
(cd ../rank6 && ./run.sh 5) && ./check56.sh # tests in rank five; rank six is compared as well if ../rank6/out6 exists
```
Needs the folder `../rank6` (`core.h`, `tdiag.cpp`, `check.py`), a C++20 compiler with 128-bit integers (tested with Apple clang), bash and Python 3 (standard library). `run.sh 7`
writes `out7/`; the numbers below are its `summary.md`. They count only types with an unprotected element of type Delta.

| \|W\| | states | types |
|---|---|---|
| 10 | 26,114 | 26,114 |
| 11 | 755,295 | 755,133 |
| 12 | 2,945,206 | 2,913,347 |
| 13 | 3,259,597 | 3,053,174 |
| all | 6,986,212 | **6,747,768** |

Other |W| do not occur (Lemma C). The number of states can depend slightly on the order in which the threads work; the other numbers do not.

Types by |W| (rows) and number of different values of W (columns; at least 3 and at most |W| - 2):

| \|W\| | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|
| 10 | 4 | 64 | 467 | 2,140 | 7,131 | 16,308 |  |  |  |
| 11 | 33 | 727 | 6,729 | 34,441 | 113,709 | 250,809 | 348,685 |  |  |
| 12 | 49 | 1,230 | 12,953 | 78,945 | 302,054 | 737,584 | 1,056,894 | 723,638 |  |
| 13 | 38 | 659 | 5,613 | 33,084 | 139,008 | 416,679 | 843,830 | 1,026,902 | 587,361 |

* 4,013,276 isomorphism classes of intervals and as many of diagrams, and **no two types with isomorphic intervals and non-isomorphic diagrams**.
* 4,013,265 values of the interval invariant; 821,612 of them belong to at least two types (3,556,115 types together). In these groups explicit isomorphism
  tests give 821,623 classes of diagrams: 11 groups contain two, and there the intervals are not isomorphic either. No group was skipped and no search was cut off.
* 194,710 types were reached by several states (433,154 states); their full canonical forms agree.

SHA-256, to compare another run with this one:

| list, sorted, one per line | SHA-256 |
|---|---|
| 6,747,768 type hashes (second field of `types.txt`) | `7912ef6e3f5d81cd4b1710355512882f459da4b954be59c6fec7c76e7d26532d` |
| 4,013,265 values of the interval invariant (third field) | `76fdf3fd06941fb7058911b082406b46e524abec6c9cadf08be0a5fc414cdc6e` |

The lists themselves are not included (4.4 GB with all intermediate files).

**Time** (Apple silicon, 3 threads or processes): enumeration 104 minutes, types 43 minutes, comparison of canonical forms 5 minutes, comparison of diagrams 75 minutes; `check56.sh` with both lists 4 minutes.

**Tests.** In ranks five and six the same program gives exactly the 224 and 16,663 types that have an unprotected element by the definition in the complete lists of these ranks. Numerical searches that do not use the
enumeration found 48,265 types in rank seven, all in the list. More in Section 5 of `PROOF.md`.

| file | content |
|---|---|
| `PROOF.md` | reduction, completeness of the enumeration, checks |
| `enumD.cpp` | enumeration (`../rank6/enum6.cpp` with other start states and one more test) |
| `run.sh` | all steps |
| `check56.sh`, `states.py` | comparison with the complete lists of ranks five and six, numerical search |
| `marks.cpp`, `brute7.cpp`, `base.h` | elements of type Delta and their protection by the definition; numerical search; common part, from `../rank6/tdiag.cpp` |

Output of `marks`, tab-separated, one line per element of type Delta: type, h_I, name, |W|, d, |[W,y]|, |D|, number of realizations, W, y (integers of this type), number of the element, c, x, e, W0, group c^2xe exists (1/0), some
cover is none of C1, ..., C5 (1/0), kinds of the covers (- for none of them), size of the orbit of the mark under the automorphisms that fix the element, the other atoms of this orbit.

`run.sh` joins the two scripts of the original run; the comments in `enumD.cpp` were changed after it, the code was not.

Found by Anthropic Claude, after the reduction had been found by OpenAI Codex and by Claude separately. OpenAI Codex refereed the proof and the programs and accepted them (`../../../reviews/ANS-333-codex-rank-seven.md`); its one required correction, the range of ranks
for which the program is claimed to work, has been made. It repeated ranks five and six, recomputed 149 states of rank seven from the definition, found all 1,830 types of its own complete search with values at most 6 in the list, and recounted the tables. It did
not repeat the complete enumeration in rank seven. No human has checked this.
