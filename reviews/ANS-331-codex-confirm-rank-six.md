> Note added on publication (2026-12-22): this report refers to `frozen331/` (a frozen copy of the package; its `PROOF_v2.md` is published, after the three corrections listed below, as `scripts/general-intervals/rank6/PROOF.md`). The published text is `papers/general-intervals/moves.md` for Sections 18–23 and `scripts/general-intervals/rank6/` for rank six; the corrections asked for here are included there.

**Final verdict: ACCEPT WITH LISTED CORRECTIONS.** All seven required repairs are **DONE**. The remaining corrections are local wording and filename fixes; no further computation is required.

All references below concern `frozen331/`.

| ANS-327 correction | Status | Place |
|---|---|---|
| 1. Add and preserve base compatibility | **DONE** | `PROOF_v2.md:36–45,51–88,120–147,168–172` |
| 2. Separate raw transitions, stored data and orbit pruning | **DONE** | `PROOF_v2.md:101–154`; `enum6.cpp:31–43` |
| 3. Complete the hash discussion and remove dangerous collision assumptions | **DONE** | `PROOF_v2.md:194–209`; `enum6.cpp:9–18,31–43`; `check.py:18–36` |
| 4. Allocate fibres by exact classes; add regression test | **DONE** | `tdiag.cpp:107–115`; `test.sh:6,10–12` |
| 5. Protect the monitor’s stack-size read | **DONE** | `enum6.cpp:95` |
| 6. Describe checkpoints as preserving unfinished computation | **DONE** | `PROOF_v2.md:182–190`; `enum6.cpp:67–69,87–97` |
| 7. Supply the comparison argument | **DONE** | `PROOF_v2.md:226–250` |

**Proof review — proved statements.**

- **Lemma 4: CORRECT.** Equal exact keys transport the relation space and a realization; Lemma 1 then transfers compatibility to the retained base.
- **Lemma 5 and Section 4: CORRECT**, subject to the wording correction below. The stored path supplies a realization compatible with the target. Merging preserves the completion conditions; `mixed` prevents an unsafe discard. Orbit pruning transports the target while preserving the stored path.
- **Section 6: CORRECT.** A replacement child remains inside the target relation space and retains the compatible base.
- **Theorem 2 and Corollary 3: CORRECT.** Compatibility survives identification and renaming, while dimension strictly increases.
- **Section 9: CORRECT for successfully completed executions.** State keys and realization multisets are compared exactly. Equal type hashes trigger full canonical-form comparison or rejection. Lookup collisions are handled exactly; \(h_I\) collisions only enlarge buckets.
- **Section 11: CORRECT.** The invariant, global buckets, labelled graph encoding, exhaustive isomorphism search, representative argument and class-count formula suffice.

**Checks performed — numerical evidence.**

- `test.sh` exited successfully: all **19 checks passed**, including shortened lookup hashes, sanitizers and five checkpoint/resume cycles. The short thread tests do not exercise the 30-second diagnostic branch; its locking repair was inspected directly.
- The complete rank-five pipeline returned **15,926 types, 8,231 classes and zero counterexamples**.
- Reused the definition-based REQ-327 checker on **500 states across all 57 \((n,d)\) strata**, selected from file beginnings and ends. Realizations, proper fibres, \(D\), quotient fibres, source/interval covers and saved record fields all agreed.
- Independently audited record coverage, type representatives, bucket multiplicities and every entry of `summary.md`. The totals are **15,107,267 states**, **14,892,232 types**, and
  \[
  13,602,615-322,303+322,605=\boxed{13,602,917}
  \]
  classes, with **zero reported counterexamples**. Both listed SHA-256 digests agree. All **1,611,920** comparison representatives are used exactly once.

**Exact remaining corrections.**

1. At `PROOF_v2.md:152`, replace:

   > “because all relations have total content zero (the program checks this)”

   with:

   > “because the \(k\) relation vectors sum to zero: the stored groups together with the remainder and the classes of \(E\) both partition \(W\) (the program checks the resulting implication)”

   Individual relations need not have coefficient sum zero; \(3a=2b\) illustrates this.

2. In the effect-of-collision cells at `PROOF_v2.md:201,204`, use:

   > “May increase work or prevent termination; cannot cause a false result in a successfully completed search.”

   After the first sentence of line 206, add:

   > “The canonical-form and isomorphism assertions concern successfully completed searches.”

3. In this frozen package, replace `PROOF.md` with `PROOF_v2.md` at `README.md:4,59`. Alternatively, supply the proof under the advertised filename.

**Remaining assumptions.** Acceptance relies on the reviewed computational routines, compiler/runtime/hardware, arithmetic bounds, faithful files and successful completion of the supplied rank-six run. I did not independently rerun the entire rank-six enumeration, all duplicate canonical-form comparisons or all classification searches. Those executions remain supported by source review, supplied completion evidence and the audits above.

No value bound, hash-collision-freedom assumption or additional mathematical conjecture remains. Subject to the listed corrections and these execution assumptions, the package establishes **Conjecture 9.39 in rank six as a computer-assisted theorem**.