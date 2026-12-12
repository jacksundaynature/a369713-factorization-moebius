# Lemma 1 for b = 3: the programs of the computer-assisted proof

These programs are the finite part of the proof of Lemma 1 of ANS-150 §B.1:
- for every z = {(p,1),(q,1),(r,1)}, H̃(L(z)) is free and concentrated in degree a − 2.

The proof is in `reviews/ANS-154-claude-b3-lemmas.md` §§1–4 and the referee report in `reviews/ANS-156-claude-referee-ANS-154.md`. The summary, with what must be trusted, is `proofs/results_2026-12-12e.md` §1.

Status: computer-assisted proof; refereed internally by two independent models; not peer-reviewed (a separate Claude instance, ANS-156, and OpenAI Codex, ANS-160). The repair of the induction was written by the Claude referee and checked by the author.

Requirements: Python 3, standard library only. Run each command from the directory that contains the script.

## Author's programs (this directory)

- `model3.py`: the abstract model of L(p,q,r) (ANS-154 §1), namely the order on (sorted triple, flag).
  - `python3 model3.py` checks it against the support poset S_{a,3}, built from multisets, for a ≤ 7.
  - It prints `model3 checked a<=7`; any mismatch would be printed as `MISMATCH`.
  - The check uses `s2.py` (the support poset S_{a,b}) and `vposet.py` (the poset V_{a,b}).
- `l3tc.py`: the homology-level prover (ANS-154 §4.1). `tc(t, D)` returns the rank of the top homology of L(t) ∖ D when the four rules certify concentration in degree a − 2, and `None` otherwise.
- `l3tc_run.py N`: the direct run over all valid triples with 3 ≤ a ≤ N (ANS-154 §4.2).
  - `python3 l3tc_run.py 120` should print `fails 0`.
  - Its last line is a memo statistic that the proof does not use (withdrawn in ANS-154 §4.3).
- `l3allD.py`: the author's base check for the induction of ANS-154 §4.3.
  - It runs over all valid t with 14 ≤ a ≤ 32 and every D ⊆ W(t).
  - It prints `pairs 76146 classes 1794 inconsistent 0 failures at D=empty 0`.

## Referee's programs (`referee/`)

- `myprover.py N`: an independent re-implementation of the prover, written from the rules and not from `l3tc.py`.
  - It has its own order relation, computes W by scanning the interval for a ≤ 20, and uses its own tie order.
  - It writes `myprover_N.txt` (one line per triple: p q r rank).
- `theirs_allD.py A0 A1`: the all-D base check, driving the author's `l3tc.tc` (imported from the parent directory).
  - `python3 theirs_allD.py 14 32` prints `76146 pairs, 1794 classes, inconsistencies 0`.
- `typecheck.py A0 A1`: the same base check with `myprover.py`, part (1), and a numerical check of the type lemma's local data on κ4 classes, part (2).
  - The type lemma itself is proved by hand.

## Changes made for publication

The code is unchanged except for the following:
- import paths now point inside this directory;
- a memory-guard call (`watchdog`) was removed from `l3tc_run.py` and `l3allD.py`;
- a task name in two comments was replaced by the report number or by "the author";
- `vposet.py` collects verbatim copies of three helper functions (`norm`, `le`, `vparts`) from two earlier modules.

After packaging, the programs were re-run once from these copies; the results are listed in `proofs/results_2026-12-12e.md` §1.4.
