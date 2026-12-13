# B4/B5 independent computational referee notes

**COMPUTER-ASSISTED, exact over Z.** No disagreement with (19), the homology consequence of (21), (22), (24), or (29) was found in the explicitly listed range. These computations do not establish the asserted homotopy equivalences by themselves. The theoretical audit is separate.

I am an AI system. No human has checked these calculations or this report.

## Scope and independence

The implementation in `bcomp_count.py`, `bcomp_exact.py`, `bcomp_run.py`, `bcomp_validate.py`, and `bcomp_projection_check.py` was written from scratch in this request. No program in the REQ-185 or REQ-186 work folders was read or reused. The earlier answer text and the permitted background reports were read. All generated files have prefix `bcomp_` and are in the designated REQ-187 work directory. No Lean, pgrep, external publishing, or outward writes were used. `nice -n 15` reported `setpriority: Operation not permitted`; the validation command nevertheless executed and returned success, without priority adjustment.

The final authoritative outputs are `bcomp_verified_results.jsonl`, `bcomp_validation.json`, `bcomp_projection_validation.json`, and the 19 `bcomp_map_*.json` matrices. The earlier `bcomp_results_initial.jsonl` and `bcomp_results_large.jsonl` are development runs and are not the final verification record.

## Method and why the map was actually computed

Elements are enumerated as canonical multisets of nonzero integer vectors by every binary merge, with equal resulting multisets deduplicated. Transitive closure gives the order. Every proper-part chain is enumerated without beat-point reduction, a topology recurrence, or a Morse matching derived from the answer. The augmented boundary is the ordinary alternating vertex-deletion boundary, including the empty simplex in degree -1. Every generated raw boundary was checked to square to zero (1,483,714 nontrivial chain equations for the 19 main cases). The three additional pointed examples and standard-complex tests were also checked.

All reductions use only exact integer unit pivots until a small residual integer matrix remains; SymPy 1.14.0's Smith normal form over ZZ then determines the invariant factors. The reducer aborts rather than guesses if adjacent nonzero residual differentials require joint Smith transformations. This situation did not arise in any reported computation. The routine was independently sanity-checked on the tetrahedron boundary (H2=Z) and a six-vertex triangulation of RP2 (H1=Z/2).

For the connecting map, write the original chain complex as C(Z)=C(B) plus the relative generators. A relative generator is a chain beginning with exactly one removed mixed atom a_i. Its boundary term obtained by deleting that atom is the literal inclusion of its remaining chain into B; all other terms are the suspended link differential. First reduce C(B) by integral unit cancellations, retaining the projection p_B onto its free homology generators. Apply p_B to those literal inclusion terms. Then cancel unit pairs in the relative differential, applying each identical column operation to its B component. The remaining off-diagonal integer matrix is the connecting map on the computed integral homology bases. The implementation never supplies its rank or invariant factors from Z homology.

A unit cancellation with boundary coefficient u=±1 at row r, column c replaces another column v by v-(v_r/u)dc and deletes the paired generators. This is an integral chain contraction. Its lower-degree projection is x→x-(x_r/u)dc and its upper-degree projection drops c. Thus all these operations preserve the chain map, not merely its rank. The `project` routine explicitly composes these projections. `bcomp_projection_check.py` independently checks that p_B annihilates every raw B boundary and explicitly verifies f d_rel=0 for f([a_i,c])=p_B([c]) on every raw relative chain in the reported cases: 1,129,228 projected B-boundary equations and 356,527 explicit connecting-chain equations. The matrices are in homology bases of B itself; (22) identifies this with the sum of shifted c-links. Transport through that homology isomorphism can change bases but cannot change the Smith factors, kernel, or cokernel reported here.

Separately, the full original Z boundary matrices, every individual a-link, every individual c-link, and both deletion complexes D0 and D1 were reduced. The resulting homology agrees with the kernel and cokernel of the independently assembled connecting matrix in every degree. The exact Smith factors of all 19 saved connecting matrices were re-read and recomputed by `bcomp_validate.py`.

Double detachment was also checked directly on every element and every comparable pair: d2²=d2, d2(p)≤p, monotonicity, and the complete claimed exceptional fiber over the bottom. D0 had zero reduced integral homology in each case, and D1 had the integral homology specified by (21), including the M extra sphere classes.

## Ordinary shapes: 16 complete tests of (24)

Let d=|shape|-3. In each row every a-link has free reduced homology only in degree d-1, and every c-link only in degree d-2. U and C are their summed ranks. All unlisted homology is zero. The top group of Z is Z^b in degree d; the column T records H_(d-1)(Z). Thus the actual connecting map is Z^U→Z^C, with free kernel rank b and cokernel T.

| Shape | d | U | C | b | Nonzero Smith factors | T |
|---|---:|---:|---:|---:|---|---|
| (2,2) | 1 | 2 | 1 | 1 | 1 | 0 |
| (3,2) | 2 | 3 | 1 | 2 | 1 | 0 |
| (4,2) | 3 | 4 | 1 | 3 | 1 | 0 |
| (5,2) | 4 | 6 | 2 | 4 | 1^2 | 0 |
| (6,2) | 5 | 8 | 3 | 5 | 1^3 | 0 |
| (7,2) | 6 | 11 | 4 | 7 | 1^4 | 0 |
| (1,1,2) | 1 | 4 | 1 | 3 | 1 | 0 |
| (2,1,2) | 2 | 9 | 3 | 6 | 1^3 | 0 |
| (3,1,2) | 3 | 16 | 6 | 10 | 1^6 | 0 |
| (4,1,2) | 4 | 25 | 10 | 15 | 1^10 | 0 |
| (2,2,2) | 3 | 24 | 8 | 16 | 1^8 | 0 |
| (3,2,2) | 4 | 51 | 20 | 31 | 1^20 | 0 |
| (4,2,2) | 5 | 91 | 39 | 52 | 1^37,2^2 | (Z/2)^2 |
| (2,2,2,2) | 5 | 540 | 228 | 312 | 1^222,2^6 | (Z/2)^6 |
| (1,1,1,2) | 2 | 18 | 6 | 12 | 1^6 | 0 |
| (2,1,1,2) | 3 | 48 | 18 | 30 | 1^18 | 0 |

For (a,2), a=0 and a=1 were checked separately as endpoints outside the m≥2 assumption of §4: their only reduced integral homology is respectively H_-1=Z and H_0=Z. The b_a values for a=0,...,7 are 1,1,1,2,3,4,5,7. For a=2,...,7 the a-link ranks are exactly b_a+b_(a-2)=2,3,4,6,8,11, establishing finite compatibility with (29), without using the existing clean-family theorem to calculate them.

The largest original order complex, (2,2,2,2), had 968,299 nonempty cells, with f-vector (710,18895,126650,326708,356634,138702). Its full run, including direct homology, the deletion complexes, individual links, chain equations, and the actual connecting matrix, took 20.261 seconds. Peak resident memory for the main sequence was 1,497,284,608 bytes. All runs were far below the 15-minute limit and below the 2 GB budget allocated to this agent.

## Three generalized double-marked inputs with additive coincidences

Set a=(1,0,0), b=(0,1,0), c=(1,1,0)=a+b, and x=(0,0,1). Use two copies of x in each W. These are genuine coarsening posets U(W), not ordinary multiplicity shapes. The same detachment construction and actual chain map were calculated directly, giving:

| Unmarked multiset in W | d=|W|-3 | U | C | b | Smith factors | Other reduced homology of Z |
|---|---:|---:|---:|---:|---|---|
| {a,b,c} | 2 | 18 | 6 | 12 | 1^6 | 0 |
| {a,a,b,c} | 3 | 49 | 18 | 31 | 1^18 | 0 |
| {a,a,b,b,c} | 4 | 152 | 60 | 92 | 1^60 | 0 |

These rows test (24)'s construction on explicit additive-coincidence data. They are finite checks, not a claim here of a proved general extension of ANS-186 beyond its stated ordinary-family domain. In particular the second row has top rank 31, whereas the ordinary multiplicity shape (2,1,1,2) has rank 30; this confirms the implementation retained vector relations instead of replacing the interval by a multiplicity shape.

Additionally, replacing the two x's by one marked w=x gives three pointed inputs W={a,b,c,w}, {a,a,b,c,w}, {a,a,b,b,c,w}. Direct full integer boundary computations give respectively H1=Z^6, H2=Z^12, H3=Z^30 and no other reduced homology, with poset sizes 14,32,76. Thus there are explicit pointed tests as well as the generalized double-marked cases and the many additive-coincidence mixed links in the ordinary cases.

## Limitations

The computations certify only the cases shown. They do not prove the all-a specialization, the general homotopy type, or simple connectivity. No discrepancy or mathematical correction to B4/B5 was found computationally. In particular, the two nonprimitive attaching images claimed in ANS-186 equations (31)–(32) have now been verified as actual integer matrices; the earlier answer had explicitly deduced their Smith factors from its exact sequence and homology instead.
