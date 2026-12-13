> **Editorial note (2026-12-13).** Third referee report (OpenAI Codex), published as written. Verdict: Theorem 7.1 of ANS-171 (S_{a,3} has a recursive atom ordering for every a) PROVED (computer-assisted) under the trust assumptions listed at the end of the report. No human has checked the author's work or this report; no novelty is claimed and no systematic literature search was made. File links inside the report point to the working folders of the session; the programs are in `scripts/rao-all-a/` (author) and `scripts/rao-all-a-referee/` (referee), the type table in `data/rao_types/`.

# REQ-181 — Universal invariance of \(p3,p4\)

**Result: the remaining universal gap is closed by independent exact computation.**

For all **6,354 non-near-top coarse types with unbounded families of realizations**, the symbolic computation finished, and the entire signature \((p1,p2,p3,p4)\) agreed with the stored signature.

| Outcome | Types |
|---|---:|
| Universality proved and stored signature matched | **6,354** |
| Undecided | **0** |
| Signature mismatch | **0** |
| Realization-dependent \(p3\) or \(p4\) | **0** |

**Verdict on Theorem 7.1: PROVED (computer-assisted), using the corrected Lemma T argument in ANS-176 §4 and the trust assumptions stated below.**

Verification completed at **2026-12-13 13:18:54 JST**, read using `TZ=Asia/Tokyo date`.

**Method and independence.** I used method **(A): universal symbolic execution**, extending the independent mathematical implementation from REQ-176. I did not read or import any of the prohibited author programs: `gen.py`, `sym.py`, `phaseA.py`, `phaseC.py`, `phaseV.py`, `indep.py`, or `indep_run.py`.

The computation uses exact rational Fourier–Motzkin elimination. Additionally, a separately written procedure generated nonnegative linear-combination certificates for every distinct comparison, and a small verifier checked those certificates against the original type constraints. This second verification does not use the first oracle’s elimination or substitution routines.

All new programs and artifacts are in `research/codex/REQ-181/`. No Lean was used.

| File | Purpose |
|---|---|
| `exact.py` | Affine arithmetic, type constraints, rational substitution, and comparison oracle |
| `universal.py` | Symbolic moves, order, candidates, and signatures |
| `run.py` | Exhaustive batches and comparison with stored signatures |
| `certify.py` | Separate certificate generator and replay driver |
| `proofcheck.py` | Small verifier of nonnegative linear-combination certificates |
| `inventory_check.py` | Type classification, input continuity, and hashes |
| `test_exact.py` | Numerical validation and rejection tests |
| `summarize.py` | Complete coverage and result aggregation |
| `concrete176.py` | Byte-for-byte copy of REQ-176’s `local_math.py`, used for numerical validation |

References to `NOTES.md` below use the version read during this audit. Its hash is recorded in `inventory_validation.json`.

**PROVED on paper: the parameter domain covers every realization.** For shape \(D\), use
\[
p=(r,g,h,s),\qquad
(r_0,r_1,r_2)=(r,r+g,r+g+h).
\]
For \(J\), use \((r_0,r_1,s)\), with the pair block first; for \(U\), use \((r_0,s)\). Every parameter is nonnegative, and
\[
a=\sum_i r_i+2f+s.
\]

The observed forms are exactly those in `NOTES.md:357–368`:

- \(D\): \(r,r+g,r+g+h,g,h,g+h\), truncated at \(4\), followed by \(s,g-s,h-s,g+h-s\), truncated at \(6\);
- \(J\): \(r_0,r_1\), truncated at \(4\), and \(s\), truncated at \(6\);
- \(U\): \(r_0\), truncated at \(4\), and \(s\), truncated at \(6\).

An observation \(v=\operatorname{trunc}_C(\phi(p))\) supplies the constraint
\[
\begin{cases}
\phi(p)=v,& |v|<C,\\
\phi(p)\ge C,& v=C,\\
\phi(p)\le-C,& v=-C.
\end{cases}
\]
Together with coordinate nonnegativity, these define a rational polyhedron \(P_\tau\).

Every integer realization of \(\tau\) belongs to \(P_\tau\). The oracle proves comparisons over its integer points. It does not restrict parameters to a box, a chosen ray, or a neighborhood of a representative.

The representative is used only to choose which truth value to attempt to prove. That value is accepted only after the appropriate counterconditions have been refuted.

**PROVED on paper: soundness of the comparison procedure.** Every realization-dependent numerical expression is an integer affine form \(L(p)\). Comparisons reduce to \(L\ge0\) or \(L=0\). The following systems must be infeasible before the indicated answer is accepted:

| Comparison | Proposed answer | Counterconditions added to \(P_\tau\) |
|---|---|---|
| \(L\ge0\) | True | \(-L-1\ge0\) |
| \(L\ge0\) | False | \(L\ge0\) |
| \(L=0\) | True | Separately, \(L-1\ge0\) and \(-L-1\ge0\) |
| \(L=0\) | False | Together, \(L\ge0\) and \(-L\ge0\) |

The shifts by \(1\) are justified because \(L(p)\) is integral at every realization.

Exact equalities are first eliminated using rational row reduction. The remaining systems are decided by Fourier–Motzkin elimination, using integer rows after clearing positive denominators. If two inequalities have opposite coefficients \(u_j>0\), \(v_j<0\) in the eliminated variable, their combination
\[
(-v_j)u+u_jv
\]
eliminates that variable and preserves validity. All positive/negative pairs are included. Rows independent of the variable are retained. Positive normalization preserves each inequality.

This is a complete procedure for feasibility of the rational linear systems submitted to it. It is **not claimed to be a complete general integer-arithmetic solver**: a rationally feasible countercondition could lack integer solutions. Such a case would produce `Undecided`, rather than an unsupported answer. The completed runs encountered no such case.

Thus every accepted comparison is correct at every integer realization of its type.

**PROVED on paper, with exact certificate verification: comparison answers also have independently checkable witnesses.** The second implementation starts from the original type inequalities, without using the first oracle’s reduced coordinates or row-reduction output.

Write a countercondition system as
\[
A_i p+b_i\ge0.
\]
A certificate consists of nonnegative integers \(\lambda_i\) satisfying
\[
\sum_i\lambda_iA_i=0,
\qquad
\sum_i\lambda_i b_i<0.
\]
Adding the inequalities with these weights would give a negative constant greater than or equal to zero. Therefore the system is impossible even over the reals.

The verifier checks precisely these identities and signs. Its essential checks are in `proofcheck.py:42–58`; its independent construction of the type constraints and counterconditions is at lines 9–39.

Certificates were generated and replayed for **every distinct logged comparison**, including comparisons answered by substitution to constants:

- **1,004,848 distinct \((\text{type},\text{comparison})\) records**;
- **1,018,730 verified infeasibility certificates**.

The certificate count is larger because proving an equality true requires two refutations.

After this replay, the arithmetic justification for these comparison answers does not require trusting either elimination implementation.

**PROVED on paper: the symbolic executor computes the specified signature.** The source-to-definition correspondence is as follows.

| Mathematical operation | Independent implementation |
|---|---|
| Relative moves, prescribed order, support and weight filtering, first-occurrence retention | `universal.py:25–67` |
| All blue-preserving surjections | `universal.py:70–74` |
| Order, including disappearance of a flag | `universal.py:93–108` |
| All permitted flag destinations | `universal.py:110–121` |
| Coordinatewise maxima, support repairs, candidate weight filtering | `universal.py:123–144` |
| Signature components and ordered-pair indexing | `universal.py:146–163` |

Three implementation choices require explanation.

First, concrete blocks are canonically ordered by decreasing blue count, then by red count among equal-blue blocks. This represents the same multisets and supplies the prescribed parent slots. Relative blocks still use the prescribed ordering by slot sets and offsets. Consequently, move descriptors and first-occurrence retention have the specified meaning.

Second, the order test uses
\[
\text{all spares}\ge0
\]
and, when a flag disappears,
\[
\text{some spare}\ge2.
\]
These are exactly the specified conditions. They avoid unnecessary comparisons between different spare values.

Third, candidate dictionaries remove only **syntactically identical affine expressions**. Distinct expressions that evaluate to the same candidate may remain. This is harmless: all mathematical candidates are still represented, and \(p4\) is a set of Boolean downset vectors. Repeating a candidate does not change that set. Move deduplication, where the retained descriptor matters, uses oracle-certified semantic equality.

Affine values reject Boolean conversion, integer conversion, floating-point conversion, indexing, and hashing. Explicit dictionary keys contain formal coefficient tuples; equality of such keys guarantees equality at every realization. Memoization therefore preserves results.

Now fix any integer realization \(p\) of a processed type. Induct through the symbolic computation. Affine addition and subtraction evaluate correctly at \(p\); every numerical branch takes its certified truth value; structural operations preserve the represented elements. Candidate evaluation has the same mathematical image despite possible repetitions. Therefore the returned descriptors and Boolean vectors equal the concrete signature at \(p\).

This establishes the required execution argument for this implementation, including the candidate-deduplication convention.

**EXACT COMPUTATION: exhaustive results.** The four production batches covered the sorted inventory of all 6,354 target types, without omissions or overlap.

| Type indices | Types proved | Distinct comparisons certified | Infeasibility certificates | Symbolic seconds |
|---|---:|---:|---:|---:|
| `[0,1600)` | 1,600 | 203,617 | 207,047 | 134.43 |
| `[1600,3200)` | 1,600 | 217,108 | 219,992 | 143.21 |
| `[3200,4800)` | 1,600 | 296,856 | 301,044 | 609.63 |
| `[4800,6354)` | 1,554 | 287,267 | 290,647 | 586.57 |
| **Total** | **6,354** | **1,004,848** | **1,018,730** | **1,473.85** |

The symbolic executions made **432,406,531 comparison calls**, including cached repetitions. Every completed signature matched the corresponding stored signature.

There were **zero undecided types, zero execution errors, and zero mismatches**. In particular, no type has realization-dependent \(p3\) or \(p4\): the completed universal proofs exclude that possibility.

The longest individual symbolic batch took **609.63 seconds**. Peak recorded process RSS was **1,097,334,784 bytes**. Every individual run stayed within the requested time and memory limits.

The aggregate assertions are in `summary.json`. Per-type results, comparison transcripts, certificates, and replay results are retained as:

- `result_unbounded_*.json`;
- `queries_unbounded_*.jsonl.gz`;
- `proofs_unbounded_*.jsonl.gz`;
- `certified_unbounded_*.json`;
- `verified_unbounded_*.json`.

`artifact_hashes.json` records hashes of the programs and result artifacts.

**Coverage of the remaining coarse types.** The inventory audit independently rechecked the classification used to select the symbolic runs. Exact equations have full rank for singleton types. For every type classified as unbounded, the recorded nonzero nonnegative integer direction preserves every type constraint.

| Coarse inventory class | Count | Universal justification |
|---|---:|---|
| Non-near-top, unbounded | 6,354 | This symbolic computation and certificate replay |
| Non-near-top, unique realization | 5,764 | Exact uniqueness plus REQ-176’s concrete signature check |
| Near top | 332 | The type determines \(s+f+k-1\le2\) |
| **Total** | **12,450** | |

The near-top inventory includes the two harmless \(a=0\)-only types already identified in ANS-176.

Consequently, the stored signature is correct for every realization of every relevant coarse type. This closes Lemma O, including the precise gap quoted in the request.

**NUMERICAL validation, separate from the universal proof.** All six tests in `tests_final.log` passed:

- Symbolic signatures agreed with REQ-176’s concrete implementation for all **187 non-near-top states across \(a=1,\ldots,7\)**, representing 183 types.
- Fourier–Motzkin feasibility agreed with independent exact vertex enumeration on **2,000 bounded two-variable systems**, using seed 181.
- Explicit unbounded and fractional feasibility cases passed.
- Saturated observations were not mistaken for equalities: genuinely varying comparisons raised `Undecided`.
- Prohibited numerical conversions of affine values raised errors.
- The certificate checker rejected zeroed weights, negative weights, and a flipped comparison answer.

These tests validate the implementation; they do not replace the universal argument and exhaustive certificate replay.

**Reproduction.** The runs used **Python 3.9.6 and the standard library**. From the working folder:

```sh
python3 inventory_check.py
python3 -m unittest -v test_exact

python3 run.py --start 0 --stop 1600
python3 run.py --start 1600 --stop 3200
python3 run.py --start 3200 --stop 4800
python3 run.py --start 4800 --stop 6354

for span in 00000_01600 01600_03200 03200_04800 04800_06354
do
    python3 certify.py "queries_unbounded_${span}.jsonl.gz"
    python3 certify.py "queries_unbounded_${span}.jsonl.gz" --verify-only
done

python3 summarize.py
```

The final summary requires complete disjoint coverage, matching type identities, successful results for every type, correspondence between comparison transcripts and counts, successful certificate replay, and unchanged recorded inputs.

**Assembly of Theorem 7.1.** The certificate, both type inventories, all signature shards, and all transition shards—**13 data files**—have exactly the hashes recorded by REQ-176. `NOTES.md` has changed since that review, so references here use its current line numbers. No recorded input changed during this audit.

I therefore use REQ-176’s retained exhaustive verification of all **142,664 certificate entries**, all fine refinements, child closure, and roots. Those finite checks were not rerun in this task; their data continuity was checked.

| Step | Verdict | Basis |
|---|---|---|
| Lemmas M and U; Corollary U′ | **CORRECT** | Previously reviewed paper arguments; current statements at `NOTES.md:258–334` |
| Lemma B | **CORRECT** | Finite-box reduction and REQ-176’s complete inventory enumeration; current statement at lines 374–401 |
| Comparison soundness and execution | **CORRECT** | Paper arguments above, with exhaustive exact certificate replay |
| Lemma O, line 458 | **CORRECT — computer-assisted** | Universal signature agreement for all coarse types, as established above |
| Lemma T, lines 495–532 | **CORRECT with the ANS-176 §4 repairs** | Repaired paper proof plus REQ-176’s checks of every fine type |
| Certificate conditions, lines 542–546 | **CORRECT by the retained exact finite checks** | All entries and all fine refinements checked in REQ-176; data unchanged |
| Lifting theorem, lines 548–560 | **CORRECT** | Induction on concrete interval length |

The Lemma T repairs remain part of the argument: when slot sets agree, the difference is \(e-e'\); sorting must handle arbitrary pairs, including a slot overtaking both others; merged red counts must still be truncated; and a child cover can have offset \(3\) in parent coordinates.

With Lemma O now established, the verified \(p3,p4\) data give axiom (ii) at every concrete realization. Corrected Lemma T transports each child state to its verified table entry. The lifting induction decreases
\[
\ell(x)=s+f+k-1,
\]
so cycles among abstract types cause no circularity. Root coverage then gives an RAO of \(S_{a,3}\) for every \(a\ge1\). The standard implication from recursive atom orderings to CL-shellability gives the stated CL-shellability conclusion, including intervals.

**Trust assumptions and remaining work.** The verdict depends on:

1. The paper arguments for the mathematical definitions, Lemmas M, U, B, corrected T, the execution argument above, and the lifting theorem; also the standard RAO-to-CL-shellability implication.
2. Correctness of the independent mathematical implementations, affine-expression arithmetic, comparison logging, inventory checks, and coverage checks.
3. Correct encoding and checking of the original inequalities and counterconditions by `proofcheck.py`.
4. Correctness and faithful recorded execution of REQ-176’s independent finite certificate and transition checks.
5. Faithful execution of Python’s exact integer/rational arithmetic, file handling, and the underlying computing system.

The author’s prohibited symbolic programs are not required as trusted implementations for this conclusion. The checked linear-combination certificates supply the arithmetic justification for the new universal comparisons.

**No unproved \(p3,p4\)-invariance hypothesis remains. Theorem 7.1 is PROVED (computer-assisted) under the stated trust assumptions.**

This review was produced by a **different AI model from the author**. **No human has checked either the author’s work or this review.**