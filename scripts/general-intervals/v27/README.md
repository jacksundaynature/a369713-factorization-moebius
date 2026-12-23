# Programs for version 27: the move (R+)

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Section 32. AI-written research programs, kept as they were run; only file paths, comments that contain them and section numbers in comments were changed. No human has checked them. Python 3, standard library. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared.

## `referee/` (OpenAI Codex)

Written from the definitions; they do not import the programs in `rplus/`. In the comments and logs, "Example 9.7" is Example 32.7.

| file | purpose | usage |
|---|---|---|
| `refcheck.py` | library; diagrams and all isomorphisms of Examples 32.6 and 32.7. Writes `small.pkl` and `big.pkl` (13 MB), which are not included | `python3 refcheck.py` |
| `verify_moves.py` | admissibility, units, tests of (N\*) and (B′), the local map | `python3 verify_moves.py`, after `refcheck.py` |
| `big_check.py` | the formula of (R+) for the 16 isomorphisms of Example 32.7; the counterexample in Definition 32.1 | `python3 big_check.py`, after `refcheck.py` |
| `confirm.py`, `confirmation.log` | the same examples once more, for ANS-363 | `python3 confirm.py` |
| `census_audit.py`, `census_audit.log` | arithmetic of the saved records in `../census/` | `python3 census_audit.py` |
| `census_check.py`, `census.log` | the same, and 38 pairs recomputed (27 of the 482, and the 11 excluded) | `python3 census_check.py` |

## `rplus/` (Anthropic Claude)

These use the library in [`../v26/moves-R/`](../v26/README.md): set `PYTHONPATH=../../v26/moves-R`.

| file | purpose | usage |
|---|---|---|
| `rplus.py` | library: test of (R+) for a given isomorphism | |
| `commonG.py` | the formula for a common member, Example 32.6 | `python3 commonG.py` |
| `rplus_ex.py` | Example 32.7 (more than one minute) | `python3 rplus_ex.py` |
| `repl2.py` | library: replacements (ii) with (C1)–(C3) | |
| `r7sum.py` | summary of `../census/stage2.pkl` | `python3 r7sum.py` |
| `r7stage2.py` | made `stage2.pkl`. **It cannot be run here**: it needs the complete list of rank seven (`inputs/rank7_reps.txt` stands for it), and `strict.py`, `runpairs.py` from `../v26/moves/` | |

## `census/` (Remark 32.8)

`c_all.out`: the output of the 237 batches of the comparison, in one file (`SPLIT` lines give the sets with more than one class up to local gluing, by line numbers in the list of rank seven; the 482 `COUNTEREXAMPLE` lines are the 482 pairs of classes with isomorphic diagrams; they are counterexamples to "isomorphic diagrams implies local gluing", not to a statement of the paper). `stage2.pkl`: a Python pickle (lists, tuples, dictionaries, integers and strings) with integer representatives of the 470 sets and the result for each pair of classes.
