# Programs for "General intervals of the factorization posets"

Paper: [`../../papers/general-intervals/paper.md`](../../papers/general-intervals/paper.md). Python 3, standard library only. AI-written; no human has checked them.

| file | purpose | time |
|---|---|---|
| `posets.py` | intervals [W,y], realizations, families, exact isomorphism test | |
| `reltypes.py` | all relation types of a multiset of values (exact rational arithmetic) | |
| `one_vs_many.py` | finite part (n = 4, 5, 6) of Theorem 4.1, with a manifest of all counts | about 6 minutes |
| `r2_local.py` | step 4 of the proof of Theorem 5.2 | seconds |
| `examples.py` | Examples 6.1, 6.2, the example of Remark 2.7 and the one at the end of Section 7 | seconds |
| `conjecture/` | tests of Conjecture 7.1: `sh run_all.sh` (about 25 minutes) writes `results.txt`, the output reported in the paper; `results_1d.txt` is the output of `python3 search2.py 1 3 7 7 1 4 3600` | |

In `conjecture/`, "S" is an earlier form of the conjecture without the replacement of separated groups (it fails for Example 6.1), "S'" is Conjecture 7.1, "weak SF" is sum-freeness, and `P3MODE=INJ` (the default) is condition (P2) of Proposition 2.6. The programs also use the rule "replace an isolated group uuv by uu and uv", which is a special case of splitting off a factor and normalizing it.

- `v32/`: a pair that the moves (R) and (R+) do not reach, and the move (L) (Section 38 of `moves.md`; see its README).
- `v31/`: one-sided moves with shapes T4a and T3b, and a pair that needs a move (R) (Sections 36 and 37 of `moves.md`; see its README, which also describes a defect of `v27/rplus/repl2.py` and its repair).
- `v30/`: criteria for single moves (B′) and (R), and all comparisons in rank seven (Section 35 of `moves.md`; see its README).
- `v29/`: expansions on both sides, and flips (Section 34 of `moves.md`; see its README).
- `v28/`: moves (R) that expand on one side (Section 33 of `moves.md`; see its README).
- `v27/`: the move (R+) and the comparison of the rank-seven list (Section 32 of `moves.md`; see its README).
- `v26/`: checks for version 26 (rank at most four, property L, the moves (N\*) and (R); see its README). Unlike the programs at the top of this folder, some of them need numpy, scipy or sympy.
- `v25/`: Theorems 9.76–9.89 of version 25 (checks and examples; a sample in rank seven; see its README).
- `v24/`: Theorems 9.63–9.75 of version 24 (lifting one branch, twists, Observations 9.70 and 9.72; see its README).
- `rank7/`: Theorem 9.61 (all reduced sum-free pairs of rank seven with an unprotected element of type Delta; completeness proof, programs, checks; uses `rank6/`).
- `rank6/`: Theorem 9.54 (all reduced sum-free pairs of rank six; completeness proof, programs, regression tests; see its README).
- `rank5_diagram/`: Theorem 9.45 (all reduced sum-free pairs of rank five; see its README) and the programs of the referees of Theorems 9.45 and 9.46.
- `lifting/`: Theorem 9.49 (finite statements) and the programs for Theorems 9.51 and 9.52; see its README.
