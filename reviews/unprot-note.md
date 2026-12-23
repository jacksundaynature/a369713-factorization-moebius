# Unprotected Δ elements: an arithmetic characterisation

2026-12-22. Written by Anthropic Claude. **Not refereed, not checked by a human, not in Lean.** References "9.x", "2.5" are to the paper on general intervals.

## 1. Setting

(W, y) is reduced and sum-free, P = [W, y]. t is an element of rank three with lower interval Δ. So its content is c³xe with x ≠ e and x + e = 2c, its merged values are 2c and 3c, and its representatives are {ccc, xe} and {cc, cxe}. The mark is ⟨xe⟩; the outer atoms are ⟨xe⟩, ⟨cx⟩, ⟨ce⟩. Put W₀ = W − c³xe (as a multiset; W₀ may again contain c, x or e). As a multiset, t = W₀ ⊎ {2c, 3c}. By sum-freeness 2c, 3c ∉ W, so t has exactly one entry 2c and one entry 3c.

t is **protected** if c²xe ∈ M, or if some z > t of rank four has [W, z] not isomorphic to any of C₁, …, C₅ (Proposition 9.43). By Theorem 9.51, every isomorphism to a reduced sum-free interval preserves the mark of a protected t.

## 2. The theorem

**Theorem 1.** t is unprotected if and only if all of the following hold.
- **(U1)** c²xe ∉ M(W, y).
- **(U2)** In every partition of the multiset t = W₀ ⊎ {2c, 3c} into classes with sums y, the entries 2c and 3c are classes by themselves. (Then 2c, 3c ∈ y. Put y₀ = y − {2c, 3c}.)
- **(U3)** If {u, v} ∈ M(W₀, y₀) and u + v = 2c, then u = v = c.

No condition is imposed on pairs with any other sum, or on groups of W₀ with three or more members.

**Theorem 2 (the covers of t; computer-assisted).** Let z cover t.
1. If the merge t → z uses the entry 2c or 3c, then [W, z] is none of C₁, …, C₅.
2. Otherwise z merges a pair {u, v} of W₀. Put s = u + v. Then [W, z] is given by the table, where "new" means different from c, x, e.

| s | {u, v} | [W, z] | rank sizes |
|---|---|---|---|
| not 2c, c + x, c + e | any | C₁ | 1, 5, 9, 6, 1 |
| c + x or c + e | both new, u ≠ v | C₂ | 1, 7, 14, 9, 1 |
| c + x or c + e | both new, u = v | C₃ | 1, 6, 12, 8, 1 |
| c + x or c + e | one new, the other x or e | C₃ | 1, 6, 12, 8, 1 |
| c + x or c + e | {c, x} or {c, e} | C₄ | 1, 4, 8, 6, 1 |
| 2c | {c, c} | C₅ | 1, 4, 6, 5, 1 |
| 2c | {x, e} | none of C₁–C₅ | 1, 4, 8, 5, 1 |
| 2c | both new | none of C₁–C₅ | 1, 7, 14, 8, 1 |

*Proof.* By Proposition 9.40, removing the unmerged values gives a reduced sum-free pair (C(z), s(z)) of rank four with lower interval [W, z]. There are 473 types of such pairs up to renaming the values. The complete list was generated with the published enumeration programs, and each type was given an integer presentation. Exactly 20 of the types contain a Δ element. Each has one such element, and these 20 types were compared with C₁, …, C₅ by exhaustive isomorphism search.

It remains to see that the row of the table depends only on the type, so that one presentation of each type is enough.
- *The kind of merge.* If 2c and 3c are merged with each other, s(z) has one entry. If one of them takes a value of W₀, it has two entries. If a pair of W₀ is merged, it has three.
- *The pattern of {u, v}* relative to c, x, e is part of the type.
- *The value of s.* The equality s = 2c holds with {u, v} = {c, c} or {x, e} by the pattern alone, and likewise s = c + x or c + e for {c, x} or {c, e}. In all other cases with s ∈ {2c, c + x, c + e} there is a third realization of (C(z), s(z)), namely {cc, xe, cuv}, {cc, cx, euv} or {cc, ce, xuv}, and these realizations tell the three sums apart. If s is none of the three sums, there are only two realizations. (This is the list of realizations in rank four, proved by hand in the companion note.) ∎

*The first row by hand.* If s ∉ {2c, c + x, c + e}, the only realizations are {ccc, xe, uv} and {cc, cxe, uv}. Every pair contained in c³xe has sum 2c, c + x or c + e, so uv is not such a pair, and [f ⊎ uv] is never equal to [g] for families f, g below t. By Lemma 2.5, [W, z] ≅ Δ × (chain of two elements), whatever the values of u and v.

*Proof of Theorem 1.* Condition (U1) is the negation of the first clause of the definition. For the second clause, all covers of t must be of the types C₁, …, C₅.

- *No cover uses the entry 2c or 3c ⇔ (U2).* If a cover z ≤ y uses one of them, then y is obtained from z by merging, which gives a partition in which that entry is not alone. Conversely, let 2c or 3c lie in a class with another entry. Merging these two entries gives a cover of t that is below y.
- *Assume (U2).* The covers of t are then the merges of pairs {u, v} of W₀ that lie in a class of a partition of W₀ with sums y₀, that is, {u, v} ∈ M(W₀, y₀). By Theorem 2 all of them are of the types C₁, …, C₅ if and only if (U3) holds. ∎

**The three conditions are independent.** In each example only the named condition fails.

| fails | W | y | t = (c; x, e) | rank |
|---|---|---|---|---|
| (U1) | 1², 4, 6³, 9², 11² | 10, 12, 18, 24 | (6; 1, 11) | 6 |
| (U2) | 1, 3⁴, 5 | 9, 9 | (3; 1, 5) | 4 |
| (U3) | 18, 20, 21³, 22, 24 | 42, 42, 63 | (21; 20, 22) | 4 |

In the first example all four covers of t are of type C₁. In ranks four and five, (U1) follows from (U2) and (U3) (complete lists).

## 3. Consequences

From now on t is unprotected.

**Corollary 3.** The map Z ↦ Z ⊎ {2c, 3c} is an isomorphism [W₀, y₀] → [t, 1̂].

*Proof.* By (U2), 2c and 3c are never merged between t and y. So every element above t contains them as entries, and all merges take place among the other entries, from W₀ to y₀. ∎

**Corollary 4 (realizations).** Let R be a realization of y.
- (a) No class of R contains c²xe.
- (b) If one class contains ccc and a different class contains xe, then these classes are exactly ccc and xe. If one class contains cc and a different class contains cxe, then they are exactly cc and cxe.
- (c) Call R a *t-realization* if it contains {ccc, xe} or {cc, cxe}; the rest is then a realization of (W₀, y₀). If R is not a t-realization, choose copies of c, c, c, x, e in W. The partition of these five entries induced by the classes of R is, for every choice, one of the following 17 (up to exchanging the copies of c):
  - with ccc together: ccc|x|e, cccx|e, ccce|x;
  - with exactly two c's together: cc|c|x|e, cc|c|xe, cc|cx|e, cc|ce|x, ccx|c|e, cce|c|x, ccx|ce, cce|cx;
  - with the c's apart: c|c|c|x|e, c|c|c|xe, c|c|cx|e, c|c|ce|x, c|c|cxe, c|cx|ce.

*Proof.* (a) is (U1). (b) In both cases R is obtained from t by merging, so it induces a partition of the entries of t in which 3c and 2c are alone by (U2). (c) There are 21 partitions of the multiset c³xe. By (a), c³xe and c²xe|c do not occur; by (b), ccc|xe and cc|cxe occur only for t-realizations. ∎

**Corollary 5 (elements not above t).** Every element of P has a representative that packs into a realization R. If some such R is a t-realization, the element is [f ⊎ f₀] with f a family below t and f₀ a family of (W₀, y₀). Otherwise all its representatives pack only into realizations of the 17 kinds in Corollary 4(c).

This says little about these elements: *unprotected* restricts what lies above t strongly, and what lies beside t only through Corollary 4.

**Theorem 6 (atoms excluded as marks).** Let β: P → P′ be an isomorphism of reduced sum-free intervals and let n(t) be the outer atom of t that β sends to the mark of β(t). If some pair {u, v} ∈ M(W₀, y₀) has sum c + e, then n(t) ≠ ⟨ce⟩. If some pair has sum c + x, then n(t) ≠ ⟨cx⟩. In particular, if both sums occur, n(t) is the mark of t.

*Proof.* Let z = t with {u, v} merged, u + v = c + e. By Theorem 2, [W, z] is of type C₂, C₃ or C₄. In all types of these rows, the automorphisms of [W, z] that fix t fix exactly one outer atom, and it is the atom whose sum is u + v (same finite check). So this atom ⟨ce⟩ is determined by the poset [W, z] and t. The element β(t) is unprotected, because an isomorphism preserves both clauses of the definition (Theorem 9.51(a) for the first). The element β(z) covers β(t), and [W′, β(z)] has the same type C₂, C₃ or C₄. By Theorem 2 applied in P′, its fixed outer atom has sum c′ + x′ or c′ + e′, so it is not the mark of β(t). Hence β(⟨ce⟩) is not the mark. ∎

**Corollary 7 (size of the orbit).** Let o be the size of the orbit of the mark under the automorphisms of P that fix t.
- If t has a cover of type C₂, C₃ or C₄, then o ≤ 2.
- If both sums c + x and c + e occur as sums of pairs in M(W₀, y₀), then o = 1.
- Hence if o = 3, all covers of t are of type C₁ or C₅.

If t is protected, then o = 1 by Theorem 9.51.

*Proof.* Apply Theorem 6 to the automorphisms β of P that fix t. An automorphism that moves the mark to an outer atom b gives, by its inverse, n(t) = b. ∎

## 4. Checks on the complete lists of ranks five and six

The Δ elements of all types of rank five and rank six were listed by a separate program, with an integer presentation, both clauses of the definition, the types of all covers of t, and the orbit of the mark. Conditions (U1)–(U3) were recomputed from W, y, c, x, e alone. Counts are by type, so an interval with several presentations is counted several times.

| | rank 5 | rank 6 |
|---|---|---|
| types with a Δ element | 520 | 56,176 |
| Δ elements | 568 | 62,789 |
| unprotected | 235 | 18,729 |
| (U1) ⇔ first clause of the definition fails | all | all |
| (U2) and (U3) ⇔ every cover of t is of type C₁, …, C₅ | all | all |
| only (U1) fails | 0 | 38 |
| the multiset of cover types agrees with Theorem 2 (all t with (U2)) | 284 / 284 | 20,904 / 20,904 |
| unprotected t for which Theorem 6 excludes an atom of the orbit | 0 | 0 |

Corollary 3 was also checked directly for all 235 unprotected elements of rank five.

## 5. What is not proved

(A) at t asks that n(t) lie in the orbit of the mark under the automorphisms of P that fix t. Theorem 6 leaves 1, 2 or 3 candidates for n(t). Number of unprotected t by candidates and orbit size:

| candidates | orbit | rank 5 | rank 6 |
|---|---|---|---|
| 1 | 1 | 19 | 1,154 |
| 2 | 2 | 77 | 1,999 |
| 3 | 3 | 45 | 709 |
| 2 | 1 | 22 | 4,565 |
| 3 | 1 | 37 | 7,444 |
| 3 | 2 | 35 | 2,858 |

In the first three rows the candidates are exactly the orbit: 141 of 235 in rank five, but only 3,862 of 18,729 in rank six. In these rows every isomorphism β can be corrected at t alone: some automorphism of P fixing t carries n(t) to the mark. This is a statement about one t and one β. It is not (A), which asks for one isomorphism that preserves the marks of all Δ elements at once, and which may move the Δ elements. (Correction after ANS-334, point (i); an earlier version said "so (A) holds at t".)

### 5.1 Using all elements above t

For z ≥ t put

C_z(t) = {α⁻¹(m(α(t))) : α ∈ Aut[0̂, z]},

where m(s) is the mark of s in the presentation (W, y). Here α need not fix t.

**Theorem 6″ (candidates from smaller ranks).** Assume that Conjecture 9.39 holds in all ranks smaller than the rank r of P; by Theorems 9.45 and 9.54 this is so for r ≤ 7. Let β: P → P′ be an isomorphism of reduced sum-free intervals, and let n(t) = β⁻¹(m′(β(t))). Then n(t) ∈ C_z(t) for every z with t ≤ z < 1̂. So n(t) lies in the intersection C(t) of these sets.

*Proof.* By Proposition 9.40, [0̂, z] and [0̂, β(z)] are intervals of reduced sum-free pairs, of rank less than r because z < 1̂. Their diagrams are the restrictions of the diagrams of P and P′, so the marks of their Δ elements are the marks in P and P′. By the hypothesis (in the form with marks, Corollary 9.50), there is an isomorphism κ: [0̂, z] → [0̂, β(z)] with κ(m(s)) = m′(κ(s)) for every Δ element s ≤ z. Let α = κ⁻¹β, an automorphism of [0̂, z]. Apply the property of κ to s = α(t), which is a Δ element ≤ z with κ(s) = β(t). It gives κ(m(α(t))) = m′(β(t)). Hence

α⁻¹(m(α(t))) = β⁻¹κ(m(α(t))) = β⁻¹(m′(β(t))) = n(t). ∎

*Remarks.*
- Taking α with α(t) = t shows that C_z(t) contains O_z = {α⁻¹(⟨xe⟩) : α ∈ Aut[0̂, z], α(t) = t}. If t is the only Δ element ≤ z, then C_z(t) = O_z. For covers z of t this is the setting of Theorem 6, by Theorem 2.
- C(t) contains the orbit of the mark under the automorphisms of P that fix t: apply the theorem to such automorphisms β of P. So if C(t) equals this orbit, then some automorphism of P fixing t corrects β at t.
- The same formula for z = 1̂ defines a set C_1̂(t), which consists of exactly the atoms n(t) that arise from automorphisms β of P. It lies between the orbit and C(t).

**Counts.** The program is r5all/cset.py. It computes C_z(t) for every z with t < z < 1̂ (z = t gives nothing, since Aut[0̂, t] moves the mark to every outer atom), with no restriction on the other Δ elements below z, and stops as soon as the intersection equals the orbit. It also computes C_1̂(t). All unprotected t of ranks five and six were run; those already settled by Theorem 6 were not rerun.

| | rank 5 | rank 6 |
|---|---|---|
| unprotected t | 235 | 18,729 |
| C(t) = orbit, by Theorem 6 alone | 141 | 3,862 |
| C(t) = orbit, using all z | 141 | 14,046 |
| C(t) larger than the orbit | 94 | 4,683 (2,357 interval classes) |
| C(t) misses an atom of the orbit | 0 | 0 |
| C_1̂(t) = orbit | 235 | 18,729 |
| C(t) = orbit already from the coatoms above t | all settled ones | all settled ones |

The last line means that whenever C(t) equals the orbit, the coatoms z above t already give it. The line before it compares automorphisms of one presentation only: C_1̂(t) = Aut(P)_t·m(t) is an identity inside P, about a single t. It does not compare two presentations, and it is not (A). In these ranks (A) itself is Theorem 9.54, proved by a separate classification. (Correction after ANS-334, point (i).)

*Difference from the earlier count (Theorem 6′, previous version of this section).* That count used only the z with t < z < 1̂ such that t is the only Δ element ≤ z, and it was run on a random sample of 2,670 of the 14,867 rank-six elements not settled by Theorem 6. On the same 2,670 elements:
- earlier bound B = orbit: 1,396; C(t) = orbit: 1,869;
- all 473 additional elements have some z with a second Δ element below it, so the gain comes exactly from the z that were skipped;
- C(t) ⊆ B in all cases.
In rank five nothing changes: the only z with t < z < 1̂ are the covers of t, and they have no second Δ element.

Of the 4,683 remaining rank-six elements, 3,833 have t as the only Δ element of P, 826 have two and 24 have three. Smallest remaining case in rank six: 61 elements, W = (3⁵, 5³, 7), y = (10, 12, 15), t = (5; 3, 7), orbit 2, C(t) all three atoms. In rank five, the smallest of the 94 has 39 elements: W = (3⁴, 4³, 5), y = (8, 9, 12), t = (4; 3, 5), orbit 2.

**A further observation (computed, not proved).** If some group G ∈ M(W₀, y₀) has sum c + x (resp. c + e), then ⟨cx⟩ (resp. ⟨ce⟩) is not in the orbit; if some G ≠ cc has sum 2c, then the orbit is {⟨xe⟩}. This extends Theorem 6 from pairs to all groups; no exception in the complete lists, but no proof. Together with C(t) it settles 151 (rank 5) and 14,091 (rank 6).


## 6. Comparison with an independent derivation

A second derivation of the same material was made by OpenAI Codex from the same question, without access to this note (report ANS-332). This note was written before that report was read. Both are by AI systems and neither has been refereed.

**Agreement.** The classification of the covers of t (Theorem 2, including the sizes of the intervals), the characterisation of unprotected elements (Theorem 1), and [W₀, y₀] ≅ [t, 1̂] (Corollary 3) agree. The report's condition "no attachment lies in [W, y]" is (U2) together with part of (U1): it speaks of merging 2c or 3c with an entry of W₀, and the merge of 2c with 3c is covered by c²xe ∉ M.

The proofs of Theorem 2 differ. Here the complete list of the 473 types of rank four is used. The report enumerates the equality patterns of {u, v} and the sum conditions, and excludes further coincidences by exact linear algebra, so it does not depend on that list.

**What the report adds.** The following concern a class H of a realization of the residual pair (W₀, y₀). Each has a short proof from Theorem 1.
- (R1) If ∅ ≠ G ⊊ H, then σ(G) is neither 2c nor 3c. *Proof.* Let σ(G) = b ∈ {2c, 3c} and H = G ⊎ L. In the partition of t = W₀ ⊎ {2c, 3c} in which 2c and 3c are alone, exchange the entry b with G. Then G is a class with sum b, and {b} ⊎ L is a class with sum σ(H). This contradicts (U2). ∎
- (R2) If cc ⊆ H, then H = cc. This is (R1) for G = cc.
- (R3) xe ⊄ H. Otherwise {x, e} ∈ M(W₀, y₀), against (U3).
- (R4) If r ≥ 4 is the rank of P, then r + 3 ≤ |W| ≤ 2r − 1. *Proof.* By Corollary 3, (W₀, y₀) has rank r − 3 = |W₀| − |y₀| ≥ 1. Reducedness gives 1 ≤ |y₀| ≤ |W₀|/2. So r − 2 ≤ |W₀| ≤ 2(r − 3), and |W| = |W₀| + 5. ∎

The complete lists agree with (R4): the unprotected elements of rank five have |W| = 8 (38) or 9 (197), and those of rank six have |W| = 9 (215), 10 (5,906) or 11 (12,608).

The report also reduces (A) in each fixed rank to a finite, explicit enumeration.

**What this note adds.** (R1)–(R3) restrict the part of a t-realization outside the core c³xe. Corollary 4(c) is about the other realizations, those that are not t-realizations, and lists the 17 ways in which they can divide the core. The two statements concern different realizations and neither contains the other. Theorem 6, Corollary 7 and Theorem 6″ have no counterpart in the report. Both texts leave (A) open, for the same reason: the realizations that are not t-realizations are not controlled.

## 7. The realizations beside t

A realization of y is *beside t* if it is not a t-realization (Corollary 4(c)). For each unprotected t, all realizations beside t were listed, with the partitions of the core c³xe they induce (over all choices of the copies of c, x, e). Script r5all/side.py; counts by the number k of such realizations.

| k | rank 5: all | rank 5: C(t) > orbit | rank 6: all | rank 6: C(t) > orbit |
|---|---|---|---|---|
| 0 | 60 | 0 | 554 | 0 |
| 1 | 97 | 41 | 2,899 | 671 |
| 2 | 53 | 32 | 5,370 | 1,563 |
| 3 | 18 | 17 | 4,624 | 1,407 |
| 4 or more | 7 | 4 | 3,282 | 1,042 |

So every t without a realization beside it is settled by C(t) (computed). In rank six all 17 core partitions of Corollary 4(c) occur; in rank five 12 of them occur.

**Single realization beside t, C(t) larger than the orbit.** The induced core partitions (a realization can induce several partitions when c, x or e has extra copies):

| core partitions | orbit | |C(t)| | rank 5 | rank 6 |
|---|---|---|---|---|
| cc · c · x · e | 2 | 3 | 11 | 222 |
| cc · ce · x | 2 | 3 | 11 | 105 |
| cc · cx · e | 2 | 3 | 8 | 104 |
| ccx · c · e, cc · cx · e | 2 | 3 | 4 | 38 |
| xe · c · c · c | 1 | 3 | 0 | 29 |
| cce · c · x, cc · ce · x | 2 | 3 | 1 | 21 |
| cc · xe · c | 1 | 3 | 3 | 10 |
| ccc · x · e, cc · c · x · e | 1 | 2 or 3 | 2 | 21 |
| other | | | 1 | 121 |

Example (the smallest, rank five, 39 elements): W = (3⁴, 4³, 5), y = (8, 9, 12), t = (4; 3, 5). The realizations beside t are just {3333, 44, 45}: it puts c and e = 5 into one class, and the orbit is {⟨xe⟩, ⟨cx⟩}, so ⟨ce⟩ is the atom excluded.

**Observation H (computed, not proved).** If, in some realization beside t, a class contains c and x (resp. c and e) for some choice of the copies, then ⟨cx⟩ (resp. ⟨ce⟩) is not in the orbit of the mark. No exception among the 235 and 18,729 unprotected elements. As a statement about the orbit it is a property of P only; to use it for (A) one must show that the excluded atom is determined by the poset, as in the proof of Theorem 6. If that were done, H together with C(t) would settle 177 of 235 (rank 5) and 15,768 of 18,729 (rank 6).

## 8. One realization beside t: what the order sees

### 8.1 The core partition does not determine the orbit

There are 97 unprotected t in rank five and 2,899 in rank six with exactly one realization R beside t. To each belongs the set of core partitions that R induces over all choices of the copies of c, x, e. In rank five 13 such sets occur, and 11 of them determine the orbit. In rank six 36 occur, and 24 determine it.

- If every induced partition is cc|cx|e, the orbit is {⟨xe⟩, ⟨ce⟩}; if cc|ce|x, it is {⟨xe⟩, ⟨cx⟩} (25 and 24 cases in rank five, 508 and 356 in rank six).
- If x and e lie together in a class of R for some choice, the orbit is {⟨xe⟩}.
- If every induced partition is cc|c|x|e, the orbit is not determined. It has 2 elements in all 11 cases of rank five. In rank six it has 3 elements in 216 cases, 2 in 528 and 1 in 19.

The core partition belongs to the presentation, so even where it determines the orbit it says nothing about another presentation.

**A rule that is false.** "If some group G ≠ {c, x} in M(W, y) has sum c + x, then ⟨cx⟩ is not in the orbit", and the same for c + e and for the sum 2c. It fails for W = (4, 5³, 6, 7², 8²), y = (10, 14, 15, 16), t = (5; 4, 6), 78 elements, and for 107 elements of rank six. For groups in M(W₀, y₀) no exception is known (Section 5.1).

### 8.2 An order-only condition (computed, not proved)

Let h be the element of rank two below t that lies above no outer atom; h = ⟨ccc⟩. Call an atom a *side atom* if it lies neither below t nor below a cover of t other than 1̂. Let

(G) there is z ≥ h with z ≱ t such that z lies above a side atom.

This is a condition on the poset and t only.

**Observation.** If (G) holds, the orbit of the mark is {⟨xe⟩}. No exception among all 235 unprotected t of rank five and 5,614 of the 18,729 of rank six (random order, stopped by a time limit), nor among the 2,899 of rank six with one realization beside t.

| | rank 5 | rank 6, the 5,614 |
|---|---|---|
| (G) holds, orbit 1 | 47 | 2,594 |
| (G) holds, orbit 2 or 3 | 0 | 0 |
| (G) fails, orbit 1 / 2 / 3 | 31 / 112 / 45 | 1,306 / 1,486 / 228 |
| C(t) larger than the orbit | 94 | 1,379 |
| of these, (G) holds | 45 | 724 |

*What this does and does not give.* The observation says that under (G) the mark is fixed by every automorphism of P that fixes t. That is a statement about one presentation. It does not give n(t) = ⟨xe⟩ for an isomorphism β: P → P′. For that one needs a rule, stated in terms of the order and t alone, that points at one outer atom whenever (G) holds, together with a proof that in every presentation the atom it points at is the mark. Applied in P and in P′, such a rule picks atoms that correspond under β, and so n(t) = ⟨xe⟩. With such a rule, (A) would hold at 186 of the 235 elements of rank five. No such rule is known; see 8.4.

*Where (G) comes from.* Let W₀ = G be a single class with no value c, x, e. If σ(G) = 2c, the realization beside t is {cc, xe, cG}, and [cc, cG] = [ccc, G], because contents and sums agree. This element lies above h and above the side atoms ⟨cg⟩, g ∈ G. If σ(G) = c + x, the realization is {cc, cx, eG}, and [cc, eG] contains only two c's, so it does not lie above h.

### 8.3 A provable property of the mark, and why it is not enough

**Lemma 9.** Let z ≥ h, z ≱ t, and suppose that T is obtained from z by merging an entry x with an entry e, and T ≤ 1̂. Then for every w ≤ z there is v ≤ T with v ≥ w, v ≥ ⟨xe⟩ and rk v = rk w + 1.

*Proof.* z is obtained from w by merging. By sum-freeness the entries x, e of z are unmerged, so they are entries of w. Let v be w with these two entries merged. The merges that lead from w to z do not use them, so they lead from v to T. ∎

The conclusion is a property Q of the atom ⟨xe⟩ in the poset. To use it, the pairs (z, T) of the lemma must be recognized in the poset. The obvious condition "h ≤ z, z ≱ t, T covers z, T ≥ t" also admits other pairs. For those the mark can fail Q: this happens for 24 of the 235 elements of rank five and for 1,209 of the 4,683 elements of rank six that C(t) leaves open. The weaker guess that in such pairs no outer atom has Q is false as well (4 and 105 cases; the smallest has 77 elements, W = (4, 5, 6⁴, 7², 8), y = (11, 12, 14, 18), t = (6; 4, 8)). So this route is open at exactly one point: an order-only description of the pairs (z, T) in Lemma 9.

Counting does not replace it. For the outer atoms b, twenty simple quantities (the number of elements or of coatoms above b, with or without a condition at ⟨cc⟩, h or t, and similar) were compared on all 235 unprotected elements of rank five. None has the mark always at the minimum or the maximum in a way that decides more than C(t) does.

## 9. Towards Observation H in order-only terms (rank five, the 41 cases)

Here k = 1 and C(t) is larger than the orbit: 41 elements of rank five. In 35 of them the orbit is {⟨xe⟩, b}; let d be the third outer atom. Script r5all/dist41.py.

**Where d and b first differ.** Compare the elements above d and above b that are not above t. For each such z, record its number of atoms, whether it lies above ⟨cc⟩ and above h = ⟨ccc⟩, and how many outer atoms lie below it. The lowest rank at which the multisets for d and b differ is 2 in 23 cases and 3 in 12. The extra elements of d are never above ⟨cc⟩ or h, and they lie above d alone among the outer atoms.
- At rank 2 they are elements with two atoms, namely d and an atom ⟨uv⟩ with {u, v} disjoint from the pair of d.
- At rank 3, in 11 cases, d has an element with 6 atoms where b has one with 3.

These are counts of disjoint companions. They depend on how many values are available, not on a structural feature. The rule "d has strictly more two-atom elements of rank 2 above it than the other two atoms" holds for d in 94 of the 112 orbit-2 cases of rank five. But the mark also has this property in 19 cases of rank five and 373 of 2,201 sampled in rank six, so it cannot exclude anything.

**An obstruction: the orbit pattern alone does not decide.** The mark can be the fixed atom while ⟨cx⟩ and ⟨ce⟩ are exchanged by automorphisms fixing t. This happens in 30 of the 78 elements with orbit 1 in rank five, and in 578 of 4,488 sampled in rank six. The smallest has 36 elements: W = (2², 3⁵, 4²), y = (5, 6, 7, 9), t = (3; 2, 4). So when the outer atoms split 2 + 1 under the stabiliser of t, the mark lies in the pair in some intervals and is the single atom in others. Both kinds occur among intervals of the same rank, so no rule of the form "the mark is in the larger (or smaller) part", and no comparison of counts that is constant on orbits, can decide where the mark lies. (A) needs a reason why one interval, with two presentations, cannot have the mark in different positions. This is an obstruction to the counting approach, not a counterexample to (A).

**A value form.** In the complete lists, "c + e ∈ y" is equivalent to "{c, e} is a class of some realization". The same holds for c + x. The following rule has no exception (235 and 18,729): if c + e ∈ y then ⟨ce⟩ is not in the orbit, and the same for c + x. Together with C(t) it settles 148 and 14,081. Observation H is stronger: 177 and 15,768.

**Observation J (computed, not proved).** Let J be the set of outer atoms ⟨uv⟩ such that, for some realization beside t and some choice of the copies, u and v lie in one class. Then J is a union of orbits of the automorphisms of P that fix t. No exception among all 235 elements of rank five, and among 10,054 of rank six. These are all those with orbit 2 or 3, and 4,488 of those with orbit 1, for which the full orbit partition was computed. If J were known to be preserved by every isomorphism β: P → P′ (that is, if J has a description in terms of the order and t alone), this would give n(t) ∈ J_P(t) ⇔ m′(β t) ∈ J_P′(β t). To replace the right side by ⟨xe⟩ ∈ J_P(t), one needs in addition that whether the mark lies in J does not depend on the presentation; this does not follow from the invariance of J. (Correction after ANS-334, point (ii): an earlier version drew this conclusion directly.) With Observation H and this additional statement, one would get the 177 and 15,768 above. Section 10.3 makes the additional statement explicit for the set L: there, Proposition L says where the mark lies in terms of F_h, and F_h is transported by Lemma 10. The variant with "for every choice of the copies" is not a union of orbits (1 case in rank five, 26 in rank six).

So the question is now one about the interval: find an order-only description of J. The elements found above (companions of d at rank 2 and 3) do not give it.

### 8.4 Statements found false (with the smallest counterexamples)

- *Converse of Observation (G).* "If the mark is the outer atom that differs from the other two in all the counts of Section 8, then (G) holds." False: 7 elements of rank six with one realization beside t. Smallest: 84 elements, W = (6⁴, 8, 9⁴, 10), y = (15, 18, 18, 27), t = (9; 8, 10). Here (G) fails and the orbit is {⟨xe⟩}.
- *Lemma 9 applied to all pairs that look alike.* "If h ≤ z, z ≱ t, T covers z and T ≥ t, then the mark has property Q for (z, T)." False: 24 elements of rank five and 1,209 of the 4,683 elements of rank six that C(t) leaves open. Smallest: 53 elements, W = (3, 4⁵, 5², 6), y = (8, 9, 10, 12), t = (4; 3, 5).
- *The way out.* "For the pairs (z, T) that do not come from merging x with e, no outer atom has Q." False: 4 elements of rank five and 105 of rank six. Smallest: 77 elements, W = (4, 5, 6⁴, 7², 8), y = (11, 12, 14, 18), t = (6; 4, 8). There the pair z = (4, 7, 12, 14, 18) < T = (11, 12, 14, 18) gives Q to ⟨ce⟩ alone.
- *Comparing counts.* "The atom that is not in the orbit has strictly more two-atom elements of rank two above it." It is true for that atom in 94 of the 112 cases of orbit 2 in rank five. But the mark has the same property in 19 cases of rank five and 373 of 2,201 sampled in rank six, so it cannot be used to exclude an atom.
- *Groups of W.* "A group G ≠ {c, x} in M(W, y) with sum c + x excludes ⟨cx⟩." False: smallest 78 elements, W = (4, 5³, 6, 7², 8²), y = (10, 14, 15, 16), t = (5; 4, 6) (Section 8.1).

### 8.5 Looking for the rule under (G): where it stops

Let Z be the set of witnesses of (G): elements z < 1̂ with z ≥ h and z ≱ t that lie above a side atom. In rank five Z always contains a coatom (47 of 47); in rank six it does too (3,088 of 3,088, all elements of rank six with (G) found in a time-limited random run). The natural candidates for a rule were tested (scripts r5all/grule.py and gjoin.py).
- Which outer atoms lie below some witness, or below some coatom witness: in rank five the pattern is the same for the three atoms in 35 of 47 cases (none below, 30; all three below, 5).
- The number of witnesses above each outer atom, and the least rank of a witness above it: the mark is the unique extreme in 2 of 47 cases (rank five) and in 113 of 3,088 (rank six).
- For each minimal witness z₀ and each outer atom b, the least rank of a common upper bound of z₀ and b (also with the bound not above t): the mark is the unique extreme in 2 of 47 and in at most 48 of 1,532.

*The step that fails.* The witnesses see the three outer atoms symmetrically. In the smallest case there is a single witness, and it lies above no outer atom. That case has 46 elements: W = (6³, 8, 9³, 10), y = (18, 18, 27), t = (9; 8, 10), and the single witness is the coatom w = (8, 10, 18, 27). Its join with each outer atom is 1̂. Yet the mark is fixed and ⟨cx⟩, ⟨ce⟩ are exchanged by automorphisms fixing t. In values, w is y with the class {8, 10} = {x, e} split. This class occurs both in the t-realization {999, 8 10, 666} and in the realization beside t {6669, 8 10, 99}. So the rule would have to recognize, in the order, "the coatom obtained by splitting the class of the mark". The single relation "lies below" between atoms and witnesses does not see this.

*J by single order features.* For each outer atom b and each type of element above b that is not above t, recorded as (coatom or not, above ⟨cc⟩, above h, number of other outer atoms below it, above a side atom), "there is such an element" was compared with membership in J. Script r5all/jfeat.py. The best single type misclassifies 101 of the 705 pairs (t, b) in rank five. So J is not one of these simple features. Combinations were not tried.

## 10. Comparing two presentations: what an isomorphism does to the realizations

2026-12-23. Theorem 6″ now applies for rank r ≤ 8, since Conjecture 9.39 holds in rank seven (paper 6, version 23).

### 10.1 Notation

For a realization R let I(R) = q(F(R)) ⊆ P be the set of elements that have a representative packing into R; it contains 0̂ and 1̂, but it need not be a down-set of P (a lower element may have no representative that packs into R). For an unprotected t:
- the *t-realizations* are those with t ∈ I(R) (Corollary 4: exactly those containing {ccc, xe} or {cc, cxe}); I_t is the union of their I(R);
- the realizations *beside t* are the others; I_side is the union of their I(R) minus 1̂;
- E: Δ × P₀ → I_t, (d, f₀) ↦ d ⊎ f₀ is the map (9) of ANS-332, with Δ = [0̂, t] and P₀ = [W₀, y₀] ≅ [t, 1̂];
- for d ∈ Δ, the *slice* F_d = {f₀ ∈ P₀ : E(d, f₀) ∈ I_side};
- J = {outer atoms b : b ∈ I_side} (this is J of Section 9), and L = {outer atoms b : F_b ≠ ∅}.

### 10.2 Computation: every isomorphism maps the ideals beside t to ideals

Data: all isomorphism classes of intervals of ranks five and six that contain an unprotected t not settled by C(t) (49 and 2,357 classes; 12 and 690 of them have two or more types). For each class, the first type A was compared with every type B of the class, A itself included, through every isomorphism β: A → B. That gives 887 isomorphisms in rank five (337 automorphisms) and 369,928 in rank six (106,231 automorphisms). Script r5all/pairs.py, pcoord.py, pside.py.

| | rank 5 | rank 6 |
|---|---|---|
| realizations R, over all β | 3,050 | 1,516,258 |
| β(I(R)) is the ideal of a realization of B | 2,788 | 1,398,042 |
| it is not | 262 | 118,216 |
| of these, R contains {ccc, xe} of a Δ element whose mark β moves | 262 | 118,216 |
| R contains {ccc, xe} of a moved Δ element, but β(I(R)) is an ideal | 0 | 0 |
| unprotected t: all ideals beside t map to ideals | 1,015 / 1,015 | 408,713 / 408,713 |
| unprotected t: β(I_side(t)) = I_side(β t) | 1,015 / 1,015 | 408,713 / 408,713 |
| unprotected t: β maps E to E′ (β(E(d, f₀)) = E′(βd, β̂f₀)) | 1,015 / 1,015 | 408,713 / 408,713 |
| ideal of a realization beside t contains a Δ element whose mark β moves | 0 | 0 |
| ideal of a t-realization contains another moved Δ element | 0 | 0 |

So β(I(R)) is an ideal of a realization exactly when R does not contain the branch {ccc, xe} of a Δ element whose mark β moves. This is not an exchange of units of (B′): by Theorem 9.56 no group of a Δ element lies in a unit. It is the exchange visible in row N10 of Lemma N. Smallest case: W = (3⁴, 4³, 5), y = (8, 9, 12), t = (4; 3, 5), 39 elements. The automorphism exchanging ⟨35⟩ and ⟨34⟩ maps the ideals of {333, 345, 44} and {3333, 44, 45} onto themselves. The ideal of {444, 35, 333} (18 elements) goes to a set that is contained in no ideal of a realization.

The cases where an ideal beside t fails to map, which the task asked to classify, do not occur.

### 10.3 Proved: what follows from transport

**Lemma 10 (transport).** Let β: P → P′ be an isomorphism, t unprotected, t′ = β(t). Assume
- (T1) for every realization R beside t, β(I(R)) is the ideal of a realization R′ of y′ (necessarily beside t′, since t ∉ I(R)), and conversely for β⁻¹;
- (T2) β(E(d, f₀)) = E′(β(d), β̂(f₀)), where β̂: P₀ → P₀′ is induced by β on [t, 1̂] (Corollary 3).

Then β(J) = J′, β̂(F_d) = F′_{β(d)} for every d ∈ Δ, and β(L) = L′. In particular F_h ≠ ∅ if and only if F′_{h′} ≠ ∅, where h = ⟨ccc⟩ and h′ = ⟨c′c′c′⟩.

*Proof.* By (T1), β(I_side) = I′_side. Then b ∈ J ⇔ b ∈ I_side ⇔ β(b) ∈ I′_side ⇔ β(b) ∈ J′. Next, f₀ ∈ F_d ⇔ E(d, f₀) ∈ I_side ⇔ β(E(d, f₀)) ∈ I′_side ⇔ E′(βd, β̂f₀) ∈ I′_side ⇔ β̂f₀ ∈ F′_{βd}, using (T2). L is defined from the F_b, so β(L) = L′. Finally h is the only element of rank two below t that lies above no outer atom, so β(h) = h′. ∎

*Lemma 10 is a statement about one isomorphism β.* Its hypotheses and conclusions hold for all unprotected t at once, with the same β. So Corollary 11 below restricts n(t) for every t simultaneously. This is still not (A): it gives a set of candidates for each n(t), and (A) needs one isomorphism that puts every mark in place at the same time (ANS-334, point (i)).

**Observation L.** The mark ⟨xe⟩ lies in L if and only if F_h ≠ ∅. Since L is the set of outer atoms b with F_b ≠ ∅, this says: F_xe ≠ ∅ ⇔ F_h ≠ ∅. Computed: no exception among all 235 unprotected t of rank five and all 18,729 of rank six (script r5all/lset.py). Proved below when W₀ contains none of the values c, x, e (Proposition L).

*Notation for the proof.* By Lemma 2.5 of paper 6 an element of P is the multiset of sums of any of its representatives (unmerged entries included); call it the value of a family. A family ρ packs into R if each of its groups lies in a class of R. Put y₀ = y − {2c, 3c} and let W₀ also denote the bottom of P₀. Four conditions on t:
- (hb) W₀ ∈ F_h: some realization beside t has a class containing c, c, c;
- (ht) y₀ ∈ F_h: some realization beside t has a class {x, e};
- (xb) W₀ ∈ F_xe: some realization beside t has a class containing x and e;
- (xt) y₀ ∈ F_xe: some realization beside t has a refinement with value {2c, c, c, c} ⊎ y₀.

For (hb) and (xb): the representatives of h = ⟨ccc⟩ and of ⟨xe⟩ are the single groups ccc and xe (Lemma 2.5). For (ht): a refinement of R with value {3c, x, e} ⊎ y₀ splits one class of R, which must have sum 2c, into parts with sums x and e; by sum-freeness (Definition 2.4) neither part has two or more elements, so the class is {x, e}.

**Lemma L1 (proved, every unprotected t).** (hb) ⇒ (xt), and (xb) ⇒ (ht).

*Proof.* Recall (Corollary 4(b), from (U2)) that a realization is a t-realization exactly when it has {c, c, c} and {x, e} as classes, or {c, c} and {c, x, e} as classes (any copies of the values).

(hb) ⇒ (xt). Let R be beside t with a class H ⊇ {c, c, c}. By (U2), 3c ∈ y, so R has a class D of sum 3c. If H = D, then H = {c, c, c}; splitting it gives a refinement of R with value {c, c, c} ⊎ (y − {3c}) = {2c, c, c, c} ⊎ y₀. If H ≠ D, let R₁ be R with H replaced by {c, c, c} and D replaced by M = (H − ccc) ∪ D. The sums are unchanged, so R₁ is a realization, and splitting its class ccc gives the value above. R₁ is beside t: M has sum σ(H) > 3c (H contains ccc and is not ccc, since ccc would have sum 3c and then also be a class of sum 3c, which is the case H = D up to naming), so M is none of {x, e}, {c, c}, {c, x, e}. Hence classes of R₁ of these three forms are classes of R. If R₁ had classes {c, c, c} and {x, e}, then R would have the class {x, e} and the class H ⊇ ccc, so {ccc, xe} would pack into R. If R₁ had classes {c, c} and {c, x, e}, so would R. Both contradict that R is beside t.

(xb) ⇒ (ht). Let R be beside t with a class K ⊇ {x, e}. If K = {x, e}, we are done. Otherwise let D be a class of sum 2c (it exists by (U2)); D ≠ K, since a class of sum 2c containing x and e is {x, e}. Let R′ be R with D replaced by {x, e} and K by K′ = (K − xe) ∪ D. It is a realization with the class {x, e}. Suppose R′ is a t-realization. Case {c, c, c} is a class of R′: it is not {x, e}; if it is a class of R, then {ccc, xe} packs into R (via K), a contradiction; if it is K′, then σ(K) = 3c, so K − xe has sum c and D ⊆ ccc has sum 2c, so D = {c, c} and K = {c, x, e}, and R contains {cc, cxe}, a contradiction. Case {c, c} and {c, x, e} are classes of R′: K′ ≠ {c, c}, since σ(K′) = σ(K) > 2c; so {c, c} is a class of R. If {c, x, e} is a class of R, R contains {cc, cxe}. If it is K′, then σ(K) = 3c, K − xe = {c} and D = {x, e} as values, so K = {c, x, e} is a class of R, again a contradiction. ∎

**Proposition L (proved when W₀ contains none of c, x, e).** For such t, the following are equivalent: F_h ≠ ∅; (hb) or (xb); F_xe ≠ ∅. So Observation L holds for these t.

*Proof.* Under the assumption, W contains c exactly three times and x, e once each.

F_h ≠ ∅ ⇒ (hb) or (xb). Let R be beside t and ρ a family that packs into R with value E(h, f₀), f₀ ∈ P₀. By Lemma 2.5 the merged content of ρ is c³ ⊎ C₀ with C₀ ⊆ W₀, and x, e are unmerged. Add the group {x, e}: the family ρ ⊎ {xe} has value E(t, f₀), which lies in P by Corollary 3. Since the order of P is merging of entries, a family whose value lies below 1̂ packs into some realization R*. If R* is beside t, it has a class containing x and e: (xb). If R* is a t-realization, consider where the three c's go. They are merged in ρ. If R* has the classes {c, c, c} and {x, e}, the groups of ρ inside {c, c, c} contain only c's and leave none unmerged, so ccc is a group of ρ; it packs into R, which gives (hb) for R. If R* has the classes {c, c} and {c, x, e}, then the group {x, e} fills the class {c, x, e} except for one c, which would be unmerged in ρ; impossible.

F_xe ≠ ∅ ⇒ (hb) or (xb). The same argument with the roles exchanged. Let ρ pack into R (beside t) with value E(xe, f₀): merged content {x, e} ⊎ C₀, the c's unmerged. Then ρ ⊎ {ccc} has value E(t, f₀) and packs into a realization R*. If R* is beside t, it has a class containing ccc: (hb). Otherwise R* has a class containing the group ccc, so its classes are {c, c, c} and {x, e}; x and e are merged in ρ and their groups lie in the class {x, e}, so {x, e} is a group of ρ, and R has a class containing x and e: (xb).

Finally (hb) ⇒ (xt) ⇒ F_xe ≠ ∅ and (xb) ⇒ (ht) ⇒ F_h ≠ ∅ by Lemma L1, and (xb) ⇒ F_xe ≠ ∅, (hb) ⇒ F_h ≠ ∅ directly. ∎

*Checks and attempts to break it.* On the complete lists, the four conditions satisfy (ht) ⇔ (xb) and (hb) ⇒ (xt) without exception, and "F_h ≠ ∅ ⇔ (hb) or (xb)" holds for every t, including those where W₀ contains c, x or e (rank five: 150 of 235 elements have such a W₀; rank six: 9,766 of 18,729). The converse (xt) ⇒ (hb) is false (3 elements of rank five, 180 of rank six; smallest W = (3, 6, 8, 10, 12³, 21), y = (24, 24, 36), t = (12; 3, 21), 92 elements); there (ht) holds instead. The exchange constructions of Lemma L1 were also run on every realization beside t that satisfies the hypothesis (script r5all/swap.py): the new realization was beside t in every case. The configurations that the case analysis rules out by (U1) and (U2) indeed never occur (r5all/gap.py, gap3.py). Where W₀ contains c, x or e, the step "R* is a t-realization ⇒ ρ contains ccc (resp. xe)" can fail as written, because other copies of c can be unmerged; Observation L is then only computed.

The proof uses only (U2), Corollaries 3 and 4, Lemma 2.5 and sum-freeness, all inside one presentation. It uses neither Theorem 9.49 nor an isomorphism.

**Corollary 11 (conditional).** Under (T1), (T2) and Observation L for t in P and for t′ in P′ (proved by Proposition L when the W₀ of both presentations contain none of c, x, e; whether this condition is the same on both sides is not known): if F_h ≠ ∅, then n(t) ∈ L; otherwise n(t) ∉ L.

*Proof.* Let A = L if F_h ≠ ∅, and A = outer atoms − L otherwise. Observation L in P′ says the mark of t′ lies in A′, the set defined in the same way. By Lemma 10, β(A) = A′. So n(t) = β⁻¹(mark of t′) ∈ A. ∎

The rule never excludes an atom of the orbit (0 exceptions, all 235 and 18,729). Together with C(t) it leaves exactly the orbit for 214 of 235 elements in rank five and 17,454 of 18,729 in rank six. The remaining 21 and 1,275 all have the mark in L with |L| ≥ 2, except 5 elements of rank six.

The rule uses only (T1), (T2) and Observation L. It does not use Theorem 9.49 or any lift of β at t.

### 10.4 Towards (T1): where the proof stops

The natural proof of (T1) copies Theorem B of the (S) proof for a single realization R beside t:
1. *A lift on the ideal.* If β preserves the marks of all Δ elements of I(R) − {1̂}, then for every coatom w of I(R) the restriction of β to [0̂, w] preserves marks. It is an isomorphism in rank r − 1 ≤ 7, so it lifts by Corollary 2 of the (S) proof. Lifts are unique (Theorem 9.41(2)), so they glue to γ_R on the families below R. This uses (S) only in lower rank and for mark-preserving restrictions, so it is not circular. Whether the hypothesis holds is the question: the table shows it holds in every case of ranks five and six, but this is not proved.
2. *The element z.* Theorem C and Lemma A use only γ_R and give z with LC(z) = γ_R(∂R).
3. *Excluding z ∉ D′.* Rows N1–N6 of Lemma N are excluded by arguments that use only ↓R, ↓z and, when y has a single realization, all of P (then β preserves all marks, since every Δ element lies in I(R)). Rows N7–N9 use an element F′ of rank r − 1 below another realization of y′ and need a lift of β⁻¹ on [0̂, β⁻¹q′(F′)]. Row N10 needs a lift of β⁻¹ on the Δ element s′ = q′({c³, xe}) of P′.

*The step that fails.* In rows N7–N10 the extra lifts concern elements outside I(R). In row N10 the Δ element β⁻¹(s′) can be t itself, whose mark β moves. Then step 3 has no lift to work with. So (T1) is reduced to two statements, neither proved:
- (T1a) no Δ element of I(R) − {1̂} has its mark moved by β, for R beside t;
- (T1b) rows N7–N10 do not occur for γ_R when R is beside t, or they can be excluded without lifts at moved elements.

(T2) is not proved either. On ↓t and on ↑t, E is described by the order. For general (d, f₀) no order description is known. Two candidates were tested (script r5all/t2.py). Both fail:
- "E(0, f₀) is the unique maximal element below u = E(t, f₀) that lies above no atom of t" holds for all u ≥ t at only 39 of 235 elements of rank five, and 85 of 4,458 sampled in rank six.
- "E(d, f₀) is the least upper bound of d and E(0, f₀)" holds at 167 of 235, and 2,338 of 4,458.
- "E(d, f₀) is the only element z with d ≤ z ≤ E(t, f₀) and rk z = rk d + rk f₀" fails at every one of the 235 elements of rank five and of the 4,471 sampled in rank six. Such z are usually not unique: there are up to 60 of them in rank five and up to 231 in rank six (script r5all/t2b.py).
So (T2) has no description by these simple order conditions.

### 10.5 Where this leaves (A)

At an unprotected t, (A) would follow in 214 of 235 cases (rank five) and 17,454 of 18,729 (rank six) from (T1a), (T1b), (T2) and Observation L, all of which hold without exception in these ranks. (T1a) is a statement about one presentation at a time, and so are (T1b) and Observation L. Only (T2) compares two presentations. Observation L is now proved when W₀ contains none of c, x, e (Proposition L); (T1a), (T1b) and (T2) are not proved.
