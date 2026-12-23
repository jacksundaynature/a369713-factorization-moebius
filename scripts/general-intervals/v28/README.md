# Programs for version 28: moves (R) that expand on one side

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Section 33. AI-written research programs, kept as they were run; only file paths and references in comments were changed. No human has checked them. Python 3; everything uses the standard library except `referee/ans364/check_balance.py`, which needs sympy. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The computations support the text and are not used in the proofs.

## `author/` (Anthropic Claude)

These use the library in `../../v26/moves-R/`: set `PYTHONPATH=../../v26/moves-R`. The programs marked (c) read the pairs of rank seven in [`../../v27/census/stage2.pkl`](../v27/README.md). Most programs stop after 50 to 55 seconds, so their counts depend on the speed of the computer.

| file | purpose | usage |
|---|---|---|
| `ex33.py` | the fixed examples 33.4, 33.10, 33.16, 33.19 | `python3 ex33.py` |
| `testI.py` | the automorphisms of Example 33.10 | `python3 testI.py` |
| `testI2.py` | crossings (33.6, 33.9) on random pairs | `python3 testI2.py SEED` |
| `testU2.py`, `testU2lib.py` | sets of two pairs, single classes (mode L); one-sided moves are (B′) (mode C) (c) | `python3 testU2.py L SEED`, `python3 testU2.py C` |
| `testJ1.py` | overlaps with expanded classes on random pairs; an exploration cited in ANS-367, not used in Section 33 | `python3 testJ1.py SEED` |
| `testJ2.py` | unique sources (33.12) and a restricted form of (\*) (c) | `python3 testJ2.py` |
| `testK.py` | unions of blocks (mode L); units that violate (K) (mode C) (c) | `python3 testK.py L SEED`, `python3 testK.py C` |
| `testK3.py` | unions of two blocks in rank seven (c) | `python3 testK3.py` |
| `testK4.py` | moves with an exchange of two pairs (c) | `python3 testK4.py` |

The `.log` files are saved outputs. For `testI2.py` no log was kept; `testK_L.log` is not quoted in Section 33. What the counts cover, and what they do not, is stated in 33.22. The 951 pairs reached by `testK3.py` are all the representatives in `stage2.pkl`; in a later run the program finished in 17 seconds with the same counts.

## `referee/` (OpenAI Codex)

One folder for each report, `ans364` to `ans369`. The programs were written from the definitions and do not import the programs in `author/`; the `.json` files are their saved results. Most programs overwrite them; `ans365/check.py` prints its result.

| file | purpose |
|---|---|
| `ans364/verify_fixed.py`, `ans364/check_balance.py` | `verify_fixed.py`: Example 33.4 and the facts (O) and (S) of 33.1. `check_balance.py`: the random search for an example like 33.4 |
| `ans365/check.py` | Examples 33.4, 33.10, 33.19 |
| `ans366/check.py` | the local calculation in Theorem 33.13 |
| `ans367/check.py` | Examples 33.16 and small cases |
| `ans368/check_core.py` (library), `check_small.py`, `check_examples.py` | exhaustive check of Lemma 33.17 for values at most 4; examples |
| `ans369/check.py` | all fixed examples of Section 33 once more |

## `review366/` (Anthropic Claude, separate instance)

`check366.py`: the arithmetic of ANS-366. It needs `core.py` from `../../v26/rank4-lifting/`: `PYTHONPATH=../../v26/rank4-lifting python3 check366.py int 8`, and `vec 2` in place of `int 8`. It starts 15 processes.
