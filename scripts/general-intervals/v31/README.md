# Programs for version 31: one-sided moves with shapes T4a and T3b, and a pair that needs a move (R)

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Sections 36 and 37. AI-written research programs, kept as they were run; only file paths and references in comments were changed. No human has checked them. Python 3; `exBD.py`, `exBG.py`, `exBL.py`, `exBM.py` and `exBN.py` also need numpy, scipy and sympy. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The searches and tests of 36.15 are not used in the proofs. The proof of Theorem 37.4 uses the finite data of Example 37.3 (`exBN.py`, and independently `referee/ans381/`).

## A defect of `../v27/rplus/repl2.py`

The library `repl2.py` of version 27 stops with a `TypeError` for a class $G=u^3$ or $G=u^4$ as soon as (C1) holds, because its function `typeG` sorts a missing value $v$. It gives no wrong answer, and no result of the paper is affected. The published file is not changed. Repair in `typeG`: replace `g!=T((u,v))` by `(v is None or g!=T((u,v)))`. `referee/ans379/check_repl.py` shows the error and tests the repaired function (ANS-379, Section 7). The programs below use `repl2.py` only for classes $u^3v$, or, in `exQ3ii.py`, for a presentation where the error does not occur.

## `author/` (Anthropic Claude)

These use libraries of earlier versions: set `PYTHONPATH=../../v26/moves-R:../../v27/rplus:../../v29/author:../../v30/author` (`lib.py`, `combo.py`, `moveN.py`; `repl2.py`; `testP.py`; `crit.py`). The programs marked (c) can read, or read, the pairs of rank seven in [`../../v27/census/stage2.pkl`](../v27/README.md). `SECONDS` is a time limit, so the counts of these runs depend on the speed of the computer.

| file | purpose | usage |
|---|---|---|
| `testAH.py` | Lemma 36.2 and Theorem 36.3 (36.15, items 1 and 2) (c) | `python3 testAH.py SEED SECONDS`, `python3 testAH.py SEED SECONDS C` |
| `testAD.py` | Proposition 36.8 (item 3) | `python3 testAD.py SEED SECONDS` |
| `testAC.py` | all comparisons of rank seven, shape T3b without units (item 4) (c) | without arguments |
| `testAK.py`, `testAL.py` | shape T3b with units (item 5) (c) | as `testAH.py` |
| `testAM.py` | Theorem 36.6 (item 6) (c) | as `testAH.py` |
| `testAN.py` | (C3) for groups with (C1) and (C2) (item 7) (c) | as `testAH.py` |
| `testAP0.py`, `testAP.py` | search for failures of (C3) (item 8); about two minutes each. They have no time limit, and the alarm of 58 seconds in `referee/ans382/replay_search.py` does not stop them | without arguments |
| `exAO.py`, `exQ3ii.py`, `exAD.py`, `exT2.py`, `exAE.py` | Example 36.9; 36.10; Examples 36.11, 36.12, 36.13 | without arguments |
| `exAP.py`, `exAQ.py` | the first example of 36.14 | without arguments |
| `exAR.py`, `exAS.py` | the second example of 36.14; `exAS.py` reads the text of `exAR.py` | without arguments |
| `exBD.py` | library: search for values for given shapes of classes | |
| `exBG.py`, `exBH.py` | Example 37.2: search for values (writes `exBG.pkl`); check of the pair in `exBG.pkl` | `python3 exBG.py SEED SECONDS`; without arguments |
| `exBL.py` | Example 37.3: search for values, writes `exBL_A.pkl` or `exBL_B.pkl` | `python3 exBL.py SEED SECONDS A BOX`, or with `B` |
| `exBM.py` | choice of the values from `exBL_*.pkl`, writes `exBM_A.pkl` or `exBM_B.pkl` | `python3 exBM.py A`, `python3 exBM.py B` |
| `exBN.py` | Example 37.3: check of the pair in `exBM_*.pkl` (about 50 seconds) | without arguments |

The `.log` files are saved outputs; `C` in the name means pairs of rank seven. The searches `exBG.py`, `exBL.py` and the choice `exBM.py` overwrite the `.pkl` files, so copy these first; `exBH.py` and `exBN.py` check the pairs that are printed in the paper only if the `.pkl` files are the supplied ones.

## `referee/` (OpenAI Codex)

One folder for each report. The checks do not import the programs in `author/`, except `ans382/replay_search.py`.

| file | purpose |
|---|---|
| `ans378/verify.py`, `ans378/shared_checks.py` | Example 35.14 and 36.13, tests of Lemma 36.2 |
| `ans379/check_examples.py` | Examples 36.9 and 36.12 and other checks; uses `packing.py`, a copy of `../ans378/verify.py` |
| `ans379/check_repl.py` | the defect of `repl2.py` and its repair |
| `ans380/independent.py` | the two examples of 36.14: `python3 independent.py t7`, and with `t7_more`, `t8`, `t8_map`; the outputs are in the logs of the same names. The program that wrote `q3_comparison.log` was not saved |
| `ans381/independent.py` | Examples 37.2 and 37.3: realizations, families, equivalence; `python3 independent.py U1A`, and with `U1B`, `U2A`, `U2B`; writes `.pickle` files |
| `ans381/check_maps.py` | the maps, admissibility, units and all cover relations: `python3 check_maps.py map U1`, `python3 check_maps.py covers U1 0 11873`, and for `U2`; needs the `.pickle` files. The outputs of the map check are `U1_core.log` and `U2_core.log`; `U1_map.log` and `U2_map.log` are from an earlier run, without the line on the core groups |
| `ans381/structure.py` | small facts used in Step 1 of the proof of Theorem 37.4, and the sums of `U2_covers_*.log` |
| `ans382/audit_logs.py` | the totals of 36.15 from the logs in `author/` |
| `ans382/replay_search.py` | repeats `testAP.py` or `testAP0.py`: `python3 replay_search.py testAP.py`, with the `PYTHONPATH` above and `../` put before each entry; its alarm of 58 seconds has no effect: the saved runs took 124 and 126 seconds |
| `ans384/audit_draft.py` | reads the presentations and tables of Section 37 from `moves.md` and compares them with new computations and with `../ans381/`; uses copies of `independent.py` and `check_maps.py` |

In these files `U1` is Example 37.2 and `U2` is Example 37.3, `U4` and `t7` are the first and `U5` and `t8` the second example of 36.14.

Not included, because they are large or copies: the four `.pickle` files of `ans381` (28 MB; `ans381/independent.py` writes them, and `ans384/audit_draft.py` needs them there); `section3.py` of ANS-381, a copy of `ans380/independent.py`, which wrote `U4*.log` and `U5*.log`; and the repeated example checks of ANS-382, which are copies of programs in `ans378`, `ans379` and `ans380`, with their outputs.
