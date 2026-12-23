# Programs for version 24 (Theorems 9.63–9.75)

Paper: [`../../../papers/general-intervals/paper.md`](../../../papers/general-intervals/paper.md), Theorems 9.63–9.75, with the appendices `branch.md` and `squarefree.md`.
AI-written research programs, kept as they were run (paths made relative). Python 3, no other packages. Run every program from this folder;
programs that read `out/side{rk}.pkl` need `mkdir out` and `python3 side.py 5` (or `6`) first. For rank six, `gunzip -k delta6.tsv.gz covers6.tsv.gz`.

| file | purpose | used for |
|---|---|---|
| `delta5.tsv`, `delta6.tsv.gz` | all elements of type Delta in the complete lists of ranks five and six, with protection and orbit of the mark | input |
| `covers5.tsv`, `covers6.tsv.gz` | the covers of these elements and their lower intervals (Proposition 9.60) | input |
| `iv.py`, `ref325.py` | interval, realizations, families, from the definitions | library |
| `side.py` | realizations beside each unprotected element | input of the checks below |
| `base_cases.py` (Codex), `bl_base.py` (referee) | finite base cases of Theorem 9.63 | used in the proof |
| `bl.py` | Theorem 9.63 checked on every type with an element of type Delta | check |
| `coord.py` | Theorem 9.64 (coordinates) | check |
| `twist.py`, `twist_chk.py` | Observation 9.70 and Theorem 9.66, by two programs | computation |
| `side9.py`, `obsS.py` | Observation 9.72 ((M) and (N)), by two programs | computation |
| `l1chk.py` | Theorem 9.68: census of realizations beside t containing the marked pair | check |
| `ex339.py`, `ex_v24.py` | the examples (Corollary 9.69, Examples 9.74) | check |

Usage of the table programs: `python3 twist.py delta5.tsv`, `python3 side9.py delta5.tsv 0 1` (file, part, number of parts),
`python3 obsS.py 5 0 1`, `python3 bl.py 5 ...` (see the head of each file).
