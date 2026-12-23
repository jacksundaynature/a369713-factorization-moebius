# Programs for version 32: a pair that the moves (R) and (R+) do not reach, and the move (L)

Paper: [`moves.md`](../../../papers/general-intervals/moves.md), Section 38. AI-written research programs, kept as they were run; only file paths and references in comments were changed. No human has checked them. Python 3; `exDA.py`, `exDB.py`, `exDC.py`, `exCA.py` and `exCB.py` also need numpy, scipy and sympy. Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The proof of Theorem 38.5 and Corollary 38.12 use the finite data of Example 38.4 (`exDC.py`, and independently `referee/ans386/` and `referee/ans387/check_example.py`). The random tests are not used in the proofs.

## `author/` (Anthropic Claude)

The programs `ex*.py` use libraries of earlier versions: set `PYTHONPATH=../../v26/moves-R:../../v30/author:../../v31/author` (`lib.py`; `crit.py`; `exBD.py`, `exBL.py`, `exBM.py`). `SECONDS` is a time limit, so the counts of these runs depend on the speed of the computer.

| file | purpose | usage |
|---|---|---|
| `exDA.py` | Example 38.4: random search for values for given shapes of classes, writes `exDA_A.pkl` or `exDA_B.pkl` | `python3 exDA.py SEED SECONDS A BOX`, or with `B` |
| `exDB.py` | choice of the values from `exDA_*.pkl`, writes `exDB_A.pkl` or `exDB_B.pkl` | `python3 exDB.py A`, `python3 exDB.py B` |
| `exDC.py` | check of the pair in `exDB_*.pkl` and of the map, with all cover relations (about 50 seconds) | without arguments |
| `chkW.py` | Proposition 38.7 (38.14, item 2) | without arguments |
| `chk38.py` | reads Example 38.4 from the text of `moves.md` and checks contents, sums and the renaming table; finds all realizations of Example 38.8 | without arguments |
| `testY.py` | Theorem 38.10, order only (38.14, item 3); not the program of the same name in `../v30/` | `python3 testY.py SEED SECONDS` |
| `exCA.py`, `exCB.py` | two searches that are not used in the paper, see below | `python3 exCA.py SEED SECONDS A BOX`, or with `B`; `python3 exCB.py SEED SECONDS BOX` |

The `.log` files are saved outputs. The searches overwrite the `.pkl` files, so copy these first; `exDC.py` checks the pair that is printed in the paper only if the `.pkl` files are the supplied ones. The pair of Example 37.3 is checked by `../v31/author/exBN.py`.

### Limits of `testY.py` (ANS-387, Section 7.2)

- The bijection is checked completely. The order is checked on all pairs only if there are at most 70 families, and on a random sample of pairs otherwise.
- The systems are abstract. Their "realizations" need not have the same content or rank, may repeat or be comparable, and need not come from a pair $(W,y)$.
- The condition on the other side in Definition 38.9 is not tested, and the systems may violate it.
- In the controls, where (L1) or (L2) fails, the program compares only the unions of the lower sets. It does not check that each realization is mapped to the intended one. So "iso" in the lines `L2a` and `L2b` of `testY.log` does not show that (L2) is unnecessary.
- Units, expansions, other bijections $\psi$, several classes $G_i$, values and the equivalence are not tested.
- The counts are of sampled systems, which need not be distinct, and a run with a time limit is not determined by its seed.

### `exCA.py` and `exCB.py` (ANS-383, Section 6)

- `exCA.py` looks for a smaller pair with a design of 6 and 7 classes. In the saved run for side `B` all 9,803,134 random matchings were rejected at the first test (`exCA_B.log`). These are repeated draws from the 5,040 matchings; the referee checked all of them and gave a short proof that none is possible.
- `exCB.py` looks for a pair with one realization of each type that is not sum-free, which Proposition 38.3 excludes. No output was saved. The program stops counting after four realizations, so `realizations 4` means at least four. The referee showed that such a candidate has at least seven.

## `referee/` (OpenAI Codex)

One folder for each report. The checks do not import the programs in `author/`, except that `ans385/checks.py` runs `chkW.py`.

| file | purpose |
|---|---|
| `ans383/referee_checks.py` | Example 38.8, all matchings of the design of `exCA.py`, small facts for Proposition 38.3; output in `referee_checks.json` |
| `ans385/checks.py` | Example 37.3, also with a common class added, and Example 38.8; the exchange in step (d) of 38.7 on 72,789 cases; writes `checks.json` |
| `ans386/independent.py` | Example 38.4: `python3 independent.py prepare A`, `python3 independent.py equivalence A`, and with `B`; outputs in `prepare_*.log`, `equivalence_*.log` |
| `ans386/check_map.py` | the map of Example 38.4 and its cover relations: `python3 check_map.py build`, then `python3 check_map.py 0 100000` and so on up to 515623; outputs in `map_build.log`, `covers_*.log` |
| `ans386/audit.py` | reads these logs and checks that they are complete |
| `ans387/check_example.py` | Corollary 38.12: conditions of the move (L), and comparison of its map with that of Example 38.4 on all families; needs the `.pkl` files of `ans386` |
| `ans387/check_models.py` | Theorem 38.10, order only, on 666 abstract systems (38.14, item 4) |
| `ans391/audit391.py` | Examples 38.4 and 38.8 and small cases of the move (L) computed again, and an audit of the saved outputs of `ans386` and `ans387`; writes `audit391.json` |

In the programs and outputs of `ans383` and `ans385`, `U2` or `U.2` is Example 37.3, and the letters $X,Y$ stand for $z,t$. The saved `checks.json` and `audit391.json` contain hashes of the submitted notes. The hash of `chkW.py` in `checks.json` is that of the submitted program; it differs now, because its first comment line was changed.

Not included, because they are large: the files `A.pkl`, `B.pkl` and `alpha.pkl` of `ans386` (37 MB). `ans386/independent.py prepare` and `ans386/check_map.py build` write them.
