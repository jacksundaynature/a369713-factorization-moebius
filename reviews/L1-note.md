# Lemma L1 (coordinating instance, 2026-12-23; found by rank6-enum's computation, proof written by the coordinator, NOT REFEREED)

Setting: β: P → P′ an isomorphism of reduced sum-free presentations, t unprotected with core c³xe, t′ = βt with core C³XE (X+E = 2C).
Suppose β moves the mark: β(m) ≠ m′, so β(m) = ⟨CX⟩ or ⟨CE⟩; by symmetry ⟨CX⟩.

**Lemma L1.** If some β-admissible side realization S of t has the pair xe as a literal member, then β does not move the mark of t.

**Proof.** (1) S − {xe} ≺ S in D (the cover merging the two singletons x, e). Put z = q(S − {xe}). Its content is W − {x,e} and its sums are
y − {2c}. The family {ccc} ⊎ R0, where B_t ⊎ R0 is a realization, has the same content and sums, so z = E(h, 1_{P0}) (Lemma 2.5).
(2) By Theorem 9.64 (equivariance of E) and since β_Δ fixes h = ⟨ccc⟩ (the unique coatom of Δ with one atom below it),
β(z) = E′(h′, 1_{P0′}), whose content is W′ − {X, E}.
(3) By BL (Theorem 9.63; S is admissible) there is γ: ↓S → ↓S′ with q′γ = βq. It maps the cover S − {xe} ≺ S to a cover
γ(S − {xe}) ≺ S′. A cover of families merges two blocks; the content grows by 2 exactly when both blocks are singletons. By (2) the
content grows from W′ − {X,E} to W′, so S′ has the literal member XE and γ(S − {xe}) = S′ − {XE}.
(4) [corrected after rank6-enum's review: {xe} may still pack into S − {xe} through another member, e.g. S = {cxe, xe, cU, cV}.]
Let k be the largest number of disjoint copies of xe packing into S. The number packing into a family is the sum over its members, so
{xe}^k ⪯ S and {xe}^k ⋠ S − {xe}. The family {xe}^k has the single lower cover {xe}^{k−1}; by induction on k, γ{xe}^k has the single
lower cover {CX}^{k−1} and is {CX}^k (γ{xe} = {CX}, the unique representative of β(m) = ⟨CX⟩ by Lemma 2.5; a family whose only lower
cover is {CX}^{k−1} is {CX}^k — to be written out). The member XE of S′ does not contain C, so S′ and S′ − {XE} admit the same number of
disjoint copies of CX. Hence {CX}^k ⪯ S′ − {XE} = γ(S − {xe}), and since γ is an order isomorphism {xe}^k ⪯ S − {xe}: a contradiction. ∎

Notes from the review: (3) uses content uniqueness in P′; (1) follows from comparing sums and contents directly (y − {2c}, W − {x,e}),
without the B-branch.
Computation (rank6-enum, rank 5): L1 covers 48 of the 268 pairs (t, b) with b outside the orbit. In the other 220, xe packs into no side
realization at all [corrected by diag-theory: a larger member G ⊋ xe does occur in rank 5 (21 elements, e.g. cxe in the 69-element example), but then another side realization with literal xe also exists]; there (9) fails at other coordinates (km, b, kb or z ≠ 0).

**Corollary.** If xe is a literal member of any side realization of t, no presentation isomorphism moves the mark of t.
(ANS-341 Lemmas 2.1–2.2: the moved foreign small cores can be removed from a side realization keeping it side and keeping xe literal.)

Remarks. The same argument works for any β-admissible family f with literal member xe for which β q(f − {xe}) has content
C′(βq(f)) − {X, E}; the difficulty in general is to know the content of β of a value, which Theorem 9.64 gives on im E.
Open: xe inside a larger member of a side realization (no literal xe).

## Side-pair rigidity (all ranks) = L1 + ANS-342 Lemma 1 + ANS-341 Lemmas 2.1–2.2 + duality (ANS-342)

**Theorem.** Let t be unprotected. (a) If xe packs into some side realization of P, then no presentation isomorphism moves the mark of t.
(b) If the pair of a nonmark outer atom b packs into some side realization, then no presentation isomorphism β has β(b) = m′(βt).
Proof. (a) ANS-342 Lemma 1 (exposure, before lifting) gives a side realization with literal member xe; ANS-341 Lemmas 2.1–2.2 remove
the foreign moved small cores keeping it side and xe literal; L1 applies. (b) is (a) for β⁻¹ in P′ (ANS-342, duality). ∎
This settles (9) at the coordinates E(m, 0_{P0}) and E(b, 0_{P0}). It does not need literalness of the lifted pair (the CXX problem of
ANS-342 does not arise). Remaining for (TW′): (9) at E(d, z) for d ∈ {km, kb} or z ≠ 0_{P0}, and (M) in evaluation rank ≥ 3.

**Review (diag-theory, review_L1.md): CORRECT**, including the corrected step (4) (written out with [P5, Lemma 3.2]) and the side-pair rigidity theorem (a)(b). Census: xe is a literal member of a side realization for 24 (rank 5) and 4,751 (rank 6) unprotected t; all have one-point mark orbits. The square-free-arm theorem (ANS-338/339, v24 Theorem 9.69) is a corollary of L1.
