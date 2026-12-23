# Programs for version 29: expansions on both sides, and flips

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Section 34. AI-written research programs, kept as they were run; only file paths and references in comments were changed. No human has checked them. Python 3, standard library. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The computations support the text and are not used in the proofs.

## `author/` (Anthropic Claude)

These use the library in `../../v26/moves-R/`: set `PYTHONPATH=../../v26/moves-R`. The programs marked (c) read the pairs of rank seven in [`../../v27/census/stage2.pkl`](../v27/README.md). Most programs stop after 50 to 55 seconds, so their counts depend on the speed of the computer.

| file | purpose | usage |
|---|---|---|
| `testL.py` | sources correspond (34.3) (c) | `python3 testL.py C`, `python3 testL.py L SEED` |
| `testM.py` | two-sided moves (N\*): cancellation test, sources, (\*), (Q), single (B′) (34.9–34.12) (c) | `python3 testM.py C SEED`, `python3 testM.py L SEED` |
| `testN.py` | Construction 34.15; balance (c) | `python3 testN.py SEED 1` (one-sided), `python3 testN.py SEED 2` (two-sided) |
| `testO.py` | search for isomorphisms that are no single move (c) | `python3 testO.py SEED PART NPARTS CAP [OFFSET]` |
| `testP.py`, `testP2.py` | the nine maps of 34.22; the automorphisms of the same presentations | `python3 testP.py`, `python3 testP2.py` |
| `testT.py` | flips: (T1)–(T3) (34.18, 34.20) (c) | `python3 testT.py C SEED`, `python3 testT.py L SEED` |
| `testF4.py` | the exchange below $u^4$ (c) | `python3 testF4.py C SEED`, `python3 testF4.py L SEED` |
| `testR.py`, `testR2.py` | automorphisms of random pairs that the procedure does not recognize | `python3 testR.py SEED`, `python3 testR2.py SEED` |
| `exV.py` | the example in Open, item 1 | `python3 exV.py` |
| `testU.py`, `testV.py` | explorations for Open, item 1 (moves with units); **not quoted in Section 34 and not refereed** (`testU.py`: (c)) | `python3 testU.py SEED`, `python3 testV.py SEED` |

What the counts cover, and what they do not, is stated in 34.23. Three limits found by the referee:

- `testO.py`: the optional offset counts entries of `stage2.pkl`, but the program reports the number of finished comparisons, and one entry can contain several. The four logs do not identify the pairs.
- `testM.py`: the cancellation test removes only the largest common part of two families.
- `testR.py`, `testR2.py`: "UNEXPLAINED" means "not recognized by this procedure". It is not a proof that the map is of no known kind.

The `.log` files are saved outputs; the number or letter at the end is the seed, the mode or the part. `testM_C.log` and `testM_L.log` were made before the condition (Q) was added to `testM.py`; `testMQ_C.log` and `testMQ_L.log` were made after it. No log was kept for `testP2.py`.

## `referee/` (OpenAI Codex)

One folder for each report. The programs do not import the programs in `author/`; the two audits read its logs. The `.json` files are saved results, and running a program overwrites them.

| file | purpose | usage |
|---|---|---|
| `ans370/check.py` | sources, crossings and Example 34.11 | `python3 check.py` |
| `ans371/check.py`, `check_run.log` | Examples 34.10 and 34.16, the counterexample to an earlier inference | `python3 check.py` |
| `ans371/audit.py` | the logs of `testO.py`, and the isomorphisms of the pairs of 34.22 | `python3 audit.py` |
| `ans372/check.py` | Theorem 34.12 on examples, 34.18–34.20 (`examples`); the pairs of 34.22 (`census`) | `python3 check.py examples`, `python3 check.py census` |
| `ans373/check.py` | the two local posets of 34.21, the example in Open, item 1, and the exception below $u^4$. Its result file (0.5 MB) is not included | `python3 check.py` |
| `ans373/audit_logs.py` | the logs of `testR.py`, `testR2.py` and `testF4.py` | `python3 audit_logs.py` |
