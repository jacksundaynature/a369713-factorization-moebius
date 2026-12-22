# Rank six: the interval determines the diagram (Conjecture 9.39)

Conjecture 9.39 of paper 6 (`papers/general-intervals/paper.md`) holds in rank six: reduced sum-free pairs with isomorphic intervals
[W,y] have isomorphic diagrams D -> [W,y]. Computer-assisted; there is no bound on the values. Method and completeness: `PROOF.md`.

```
WORKERS=3 ./run.sh 6      # everything; can be interrupted and started again (finished parts are kept)
./run.sh 5                # the same for rank five (also 4, 3); under a minute
./test.sh                 # regression tests
```
Needs a C++20 compiler with 128-bit integers (tested with Apple clang), bash and Python 3 (standard library). `run.sh 6` writes
`out6/`; the tables below are its `summary.md`.

| \|W\| | states | types | isomorphism classes of intervals |
|---|---|---|---|
| 7 | 2,395,702 | 2,395,702 | 2,395,702 |
| 8 | 7,209,171 | 7,209,171 | 7,195,983 |
| 9 | 2,925,644 | 2,921,606 | 2,841,284 |
| 10 | 1,050,634 | 1,032,655 | 746,531 |
| 11 | 1,185,325 | 1,079,318 | 385,998 |
| 12 | 340,791 | 253,780 | 37,977 |
| all | 15,107,267 | **14,892,232** | **13,602,917** |

The last column counts the classes that occur for this |W|; some classes occur for several |W|, so the column sums to 558 more than
the total (it was computed from an earlier run with the same types, not by `check.py`). Isomorphism classes of diagrams: 13,602,917. The number of states depends slightly on the order in which the threads work; the
other numbers do not.

Types by |W| (rows) and number of different values of W (columns):

| \|W\| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 7 | 1 | 6 | 62 | 691 | 9,626 | 153,378 | 2,231,938 |  |  |  |  |  |
| 8 | 3 | 47 | 370 | 2,426 | 16,366 | 121,029 | 908,682 | 6,160,248 |  |  |  |  |
| 9 | 3 | 77 | 780 | 4,711 | 20,467 | 73,237 | 243,200 | 741,202 | 1,837,929 |  |  |  |
| 10 | 2 | 68 | 717 | 4,757 | 21,867 | 71,511 | 167,143 | 276,520 | 305,719 | 184,351 |  |  |
| 11 | 1 | 29 | 303 | 1,952 | 9,580 | 36,079 | 101,959 | 211,664 | 306,554 | 282,075 | 129,122 |  |
| 12 | 1 | 15 | 77 | 309 | 1,191 | 4,331 | 12,870 | 30,674 | 55,025 | 70,030 | 56,633 | 22,624 |

* 13,602,615 values of the interval invariant; 322,303 of them belong to at least two types (1,611,920 types together). In these groups explicit
  isomorphism tests give 322,605 classes of diagrams: 295 groups contain more than one (289 with two, 5 with three, 1 with four). The
  intervals of different diagram classes are non-isomorphic in every case. No group was skipped and no search was cut off.
* 6,501 types have an injective map D -> [W,y].
* 142,148 types were reached by several states (357,183 states); their full canonical forms agree.

SHA-256, to compare another run with this one (`check.py summary` prints them):

| list, sorted, one per line | SHA-256 |
|---|---|
| 14,892,232 type hashes (second field of `types.txt`) | `d360a0938dbbfd4c81711cec0fe523d2f35cfedab6200293329876e990dd6226` |
| 13,602,615 values of the interval invariant (third field) | `f178887f08664e60c867c334830c0d77cb5c4d1f195e5699b8fc474bb49da505` |

The lists themselves are not included (7 GB with all intermediate files).

**Time and space** (Apple silicon, 3 threads or processes): enumeration 85 minutes, types 61 minutes, comparison 15 minutes. Disk 7 GB. The
step `check.py buckets` used 4.9 GB of memory; the memory of the enumeration was not measured.

| file | content |
|---|---|
| `PROOF.md` | definitions, completeness of the enumeration, role of every hash, arithmetic, comparison |
| `core.h`, `enum6.cpp` | enumeration of all types |
| `tdiag.cpp` | types, intervals, diagrams, explicit isomorphism tests, brute force; independent of `core.h` |
| `check.py` | exact comparison of types with equal hash, groups, tables |
| `run.sh`, `test.sh` | all steps; regression tests |

Found by Anthropic Claude; a first version was refereed by OpenAI Codex, which found no counterexample and no wrong count, but a missing
hypothesis in the proof, a possible out-of-bounds access in case of a hash collision and an unprotected read of a counter. These were
corrected, comparisons by hash were replaced by comparisons of contents, and everything was computed again with the programs given here. No human
has checked this. The referee then checked the corrected version and accepted it
(`../../../reviews/ANS-327-codex-rank-six.md`, `../../../reviews/ANS-331-codex-confirm-rank-six.md`); it did not repeat the complete
enumeration in rank six.
