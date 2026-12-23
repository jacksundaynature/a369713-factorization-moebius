# Programs for version 26

Paper: [`../../../papers/general-intervals/paper.md`](../../../papers/general-intervals/paper.md), with the appendices `handrank4.md`, `propertyL.md` and `moves.md` (Sections 24–31).
AI-written research programs, kept as they were run; only file paths (and comments that contain them) were changed. No human has checked them. Python 3. numpy and scipy are needed in `property-L/` (scipy for `rank4L.py`), sympy in `property-L-referee/`.

Run every program from its own folder, with `PYTHONHASHSEED=0` if the output is to be compared. The commands below are short runs that were tried on these copies, unless noted; the numbers in the paper come from longer runs. Some programs write files into their folder.

## `rank4/` and `rank4-lifting/`: corroborations for `handrank4.md`, Part 6

Not used in any proof. Two instances of Claude wrote them independently of each other.

| file | purpose | short run |
|---|---|---|
| `rank4/r4.py` | the six models: diagram, automorphisms, principal lifts | `python3 r4.py` |
| `rank4/enum4.py` | covers of an element of type Delta | `python3 enum4.py 0 1 4 12` (part, parts, largest c, largest value) |
| `rank4/att.py`, `s8.py` | attachments; the statement on C5 | `python3 att.py`, `python3 s8.py` |
| `rank4/r2chk.py`, `r2iso.py` | Part 3.1: selection rules and marks | `python3 r2chk.py 0 2 4 12; python3 r2chk.py 1 2 4 12; python3 r2iso.py 0 1` |
| `rank4/r3chk.py`, `r3iso.py`, `r3lc.py` | 3.2.7, the case n = 6 | `python3 r3chk.py` etc. |
| `rank4/graph_core.py`, `indep.py` | library | |
| `rank4-lifting/r1test.py` | an isomorphism lifts if and only if it preserves the marks | `python3 r1test.py 6` (largest value) |
| `rank4-lifting/boundary.py` | the boundary table of 4.3.1 | `python3 boundary.py` |
| `rank4-lifting/check31.py`, `obstruct.py`, `sanity.py` | Lemma 4.4; Lemma 4.7; the six classes | `python3 check31.py 5`, `python3 obstruct.py 5`, `python3 sanity.py` |

## `property-L/` (Claude) and `property-L-referee/` (Codex): `propertyL.md`

The computations of Theorem 3.2 and of Theorem 4.1 (case |y| = 3) are used in proofs; the rest are checks.

| file | purpose | short run |
|---|---|---|
| `property-L/range10.py` | Sections 1, 2: ranges of pairs | `python3 range10.py 5 6 0 1` (blocks, largest value, part, parts) |
| `property-L/allpartner2.cpp`, `allcompat.cpp`, `chk3s.py` | Theorem 3.2 | compile with `c++ -O2 -std=c++17`; `python3 chk3s.py out/allcompat.txt` |
| `property-L/rank4L.py`, `rank4cov.py`, `rank4ctl.py` | Section 4, second proof, with controls | `python3 rank4L.py 4`, `python3 rank4cov.py 0 200`, `python3 rank4ctl.py` |
| `property-L/ex33.py`, `ex33m.py`, `mark353.py`, `mark353s.py`, `pair353.py`, `mark353ctl.py` | 5.9: random tests; the numbers depend on seed and time | `python3 mark353ctl.py`, `python3 mark353.py 1 8 3000 0` (seed, seconds, size, form) |
| `property-L/chkprop6.py` | Proposition 6.1 | `python3 chkprop6.py` |
| other `.py` files, `out/` | library; example pairs and candidate lists read by the programs | |
| `property-L-referee/referee_*.py`, `referee_partners.cpp` | Section 3 again, from the definitions | in this order: `referee_core.py`, the compiled `referee_partners`, `referee_gluings.py`, `referee_equations.py`, `referee_certificate_audit.py` |
| `property-L-referee/lowrank_check.py` | Theorem 4.1, case \|y\| = 3 | `python3 lowrank_check.py` |
| `property-L-referee/check_appendix.py` | checks for ANS-358 | `python3 check_appendix.py` |

## `moves/` and `moves-R/`: `moves.md`, Sections 25–29

| file | purpose | short run |
|---|---|---|
| `moves/runpairs.py` | Results 27.1, 28.1, 28.2 | `python3 runpairs.py 18 0 9` (set 18, 20 or 13; part, parts) |
| `moves/sixpairs.py`, `units.py`, `nob.py`, `u4.py` | the change in rank six; units and (B′) | `python3 sixpairs.py`, `python3 units.py 13`, `python3 nob.py 13`, `python3 u4.py` |
| `moves/randtest.py`, `pairtest2.py` | random tests | `python3 randtest.py lemma 1 5`, `python3 pairtest2.py 1 5` (seed, seconds) |
| `moves/fix18.py`, `fix18_util.py`, `fix13.py`, `recls.py` | the selection of the representatives. **They cannot be run here**: they need the complete lists of ranks six and seven and intermediate files that are not included; `inputs/` in these programs stands for them | |
| `moves/L18.pkl`, `L13.pkl`, `r7pairs.txt` | the representatives (18 intervals of rank six, 13 and 20 pairs of rank seven) | |
| `moves-R/combo.py`, `cfull.py` | the move (R), Section 29 | `python3 cfull.py` |
| `lib.py`, `moveN.py`, `strict.py`, `tdiag_lg.cpp` | library. The two folders have different versions of `moveN.py` (the one in `moves-R/` also allows the shape T4a) | |

`strict.py` calls a program `./tdiag` in some functions: `c++ -O2 -std=c++17 -o tdiag ../../rank6/tdiag.cpp`. The two `.pkl` files are Python pickles with lists of integers and strings.
