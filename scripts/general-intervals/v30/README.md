# Programs for version 30: criteria for single moves (B′) and (R)

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Section 35. AI-written research programs, kept as they were run; only file paths and references in comments were changed. No human has checked them. Python 3, standard library. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The computations are not used in the proofs, except the computation of the diagrams in Example 35.14 (`exZ.py`, and independently `referee/ans376/check_q3.py`).

## `author/` (Anthropic Claude)

These use the library in `../../v26/moves-R/` and `testP.py` in `../../v29/author/`: set `PYTHONPATH=../../v26/moves-R:../../v29/author`. The programs marked (c) read the pairs of rank seven in [`../../v27/census/stage2.pkl`](../v27/README.md). Programs with a seed stop after about 50 seconds, so their counts depend on the speed of the computer.

| file | purpose | usage |
|---|---|---|
| `crit.py` | library: the criterion of Theorems 35.4 and 35.5 | |
| `testX.py` | Theorem 35.7 (35.16, item 1) (c) | `python3 testX.py SEED`, `python3 testX.py SEED C` |
| `testW.py` | Theorem 35.11 (item 2) (c) | `python3 testW.py SEED`, `python3 testW.py SEED C` |
| `testY.py` | `crit.py` against the older program `bprime` (item 4) (c) | `python3 testY.py SEED`, `python3 testY.py SEED C` |
| `testZ.py` | one-sided moves with shape T3b or T4a (item 5) (c) | `python3 testZ.py SEED`, `python3 testZ.py SEED C` |
| `testAA.py` | all 482 comparisons of rank seven (item 6) (c) | `python3 testAA.py PART NPARTS SECONDS` |
| `testAB.py` | the formula of (N\*) for the maps found by `testAA.py` (c) | `python3 testAB.py PART NPARTS SECONDS` |
| `sumAA.py` | summary of `AA_0.jsonl` and `AA_1.jsonl` | `python3 sumAA.py` |
| `ex35.py`, `exX2.py` | the example in 35.6, Example 35.9 (2); Example 35.9 (1) | without arguments |
| `exX.py`, `ex80.py`, `exZ.py` | Examples 35.12, 35.13, 35.14 | without arguments |

`testV.py` and its logs (item 3) are in [`../v29/author/`](../v29/README.md). The `.log` files are saved outputs; `C` in the name means pairs of rank seven, and `testW_C2b.log` is a repeated run with more detailed output. `AA_*.jsonl` and `AB_*.jsonl` are the records of `testAA.py` and `testAB.py`, one line for each comparison. Both programs append to these files and skip comparisons that are already recorded, so move the files away before a new run.

## `referee/` (OpenAI Codex)

One folder for each report. The checks do not import the programs in `author/`, except `ans377/replay_census.py`. Several of them use the referee's earlier program `../v29/referee/ans372/check.py`. The `.json` files are saved results, and running a program overwrites them.

| file | purpose |
|---|---|
| `ans374/check.py` | Examples 35.12 (another choice of values) and 35.13; local automorphisms |
| `ans374/audit.py` | the logs of `testW.py`, and of programs in `../v29/author/` |
| `ans375/check.py` | Theorem 35.7 against an exhaustive search for unit systems, 58 automorphisms of five presentations |
| `ans375/audit.py` | the logs of `testX.py` |
| `ans376/check_q3.py` | Example 35.14; prints its result |
| `ans377/check35_6.py`, `ans377/check80.py` | the example in 35.6; Example 35.13 and its smallest units |
| `ans377/audit_logs.py` | the records of `testAA.py` and `testAB.py`: completeness, input data, sums |
| `ans377/check_outliers.py` | the ten maps that are no move (R), recomputed; reads `log_audit_results.json` |
| `ans377/replay_census.py`, `replay_progress.jsonl` | 36 comparisons repeated with the programs in `author/` (needs the `PYTHONPATH` above); a new run continues the saved record |
