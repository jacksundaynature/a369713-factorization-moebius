# REQ-176 independent local verification plan

**Goal:** Reimplement the mathematical local data without reading the prohibited source files, cover all supplied certificate entries, and distinguish finite evidence from universal proof.

**Architecture:** Pure integer concrete elements and relative slot partitions; exhaustive blue-preserving maps for order and candidates. Independently enumerate the Lemma B boxes, construct recession directions for large realizations, and compare only with data files. No author code is imported.

**Constraints:** Write only in this folder. No Lean, no outward writes, no questions, no novelty assessment. Each computation stays below 15 minutes and 6 GB.

## Tasks

- [x] Implement `local_math.py` with tests in `test_local_math.py`: support, moves, order, candidates, signatures, transitions. First test small examples and exhaustive small posets.
- [x] Implement `audit.py`: restricted data loading, independent box enumeration, small/large realizations, full signature/transition comparisons, and every entry's axiom (ii) and child closure.
- [x] Run bounded batches, recording full mismatches and coverage in JSON/log files. Verify all finite and unbounded type classes.
- [x] Review current Lemma T, Corollary U', Lemma B and lifting theorem with line references. Return the full English report in the final response, without writing the answer file.

## Review focus

Canonical slot order versus lexicographic element order; duplicate moves; flag absorption into every possible block; support repairs at target D and U; bounded types with no far realization.

## Process choices

The supplied request fixes the design and explicitly opts out of questions. This is research scratch code in the designated folder, not a repository branch change; no git commits, worktrees, or external writes are needed. Numerical checks cannot by themselves prove Lemma O for all realizations.

## Completion evidence

`summary.json` verifies complete disjoint coverage of 12,450 coarse types and 39,642 fine types, no mismatches, and unchanged hashes for all 14 specification/data inputs. All 142,664 table entries are checked. Exact rational classification explains every missing far realization. Seven final tests pass; a deliberate candidate omission is detected. A separate code review found no remaining implementation defect after data-integrity guards were added. The universal p3/p4 invariance step remains unproved by these finite computations.
