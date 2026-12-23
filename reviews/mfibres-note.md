Date: 2026-12-23 12:22 JST.

# Condition (M) holds for every moved mark (every rank)

Found and written by Claude (DIAGTHEORY agent). NOT REFEREED. Not in Lean; not checked by a human.
Uses: Lemma 2.5, (U1)–(U3) (Proposition 9.60), Lemma 4(b) of `branch.md` (no residual group properly contains cc; ccc is not residual), Theorem 9.64, and Theorem 9.68(a) (`v24.md`; reviewed in `review_L1.md`).

## 1. Statement

t is unprotected with core c³xe; m = ⟨xe⟩ is its mark, k = ⟨cc⟩, h = ⟨ccc⟩, v = ⟨cxe⟩; n ≠ n′ are the two other outer atoms; km, kn, kn′ are the joins with k. L_m = {m, km}. A realization is beside t if neither A_t = {ccc, xe} nor B_t = {cc, cxe} packs into it.

**Theorem 1.** Suppose E(d, z) = E(d′, w) with d ∈ L_m and d′ ∉ L_m. Then xe packs into a realization beside t. Hence no isomorphism from P to a reduced sum-free interval moves the mark of t.

**Corollary 2 (condition (M) in every rank).** Let β move the mark of t and let b = β⁻¹(m′(βt)). If E(d, z) = E(d′, w), then d and d′ lie in the same of the sets L_m, L_b = {b, kb}, L_0 = the rest.

*Proof of the corollary.* If d and d′ lie in different sets, then one of them lies in L_m or in L_b, and the other one does not. If exactly one of them lies in L_m, Theorem 1 contradicts the assumption that β moves the mark. If exactly one lies in L_b, apply β: by Theorem 9.64, E′(β_Δd, β₀z) = E′(β_Δd′, β₀w), and exactly one of β_Δd, β_Δd′ lies in L_{m′}. By Theorem 1 for βt, β⁻¹ does not move the mark of βt, so β⁻¹(m′) = m(t). But this is b ≠ m(t). ∎

## 2. Preparations

Let F and G represent z and w in the diagram of (W₀, y₀). For d write K_d for the usual representative: K_m = {xe}, K_k = {cc}, K_n = {cx} or {ce}, K_h = {ccc}, K_v = {cxe}, K_km = {cc, xe}, K_kn = {cc} ∪ K_n. By Lemma 2.5, E(d, z) = E(d′, w) says that K_d ⊎ F and K_{d′} ⊎ G have the same content and the same multiset of sums. We use the symmetry x ↔ e to assume K_n = {cx} when n occurs alone.

**Lemma A.** No class of a realization of (W₀, y₀) has the form J ⊎ c with σ(J) = 2c.
*Proof.* Let R₀ have such a class. In the realization {cc, cxe} ⊎ R₀ of y replace cc and J ⊎ c by J and ccc. Content and sums do not change. The new realization has the classes ccc and cxe, so ccc and xe lie in two different classes, and the second class is not xe. This contradicts (U2). ∎

**The exchange.** Let G ⪯ R₀ for a realization R₀ of (W₀, y₀), and let T = A_t ⊎ R₀ or T = B_t ⊎ R₀ be chosen so that K_{d′} packs into the core classes of T. Choose a bijection between the members of K_{d′} ⊎ G and those of K_d ⊎ F that preserves sums, and replace each member of K_{d′} ⊎ G, inside the class of T where it lies, by its partner. The content of all classes together and the sum of each class do not change. So the result is a realization R*. Every class of T has a *new version* in R*.

**Lemma B.** Let L be a class of R₀. Its new version is ccc only if the partner of some member of L is a core member (a member of K_d).
*Proof.* Suppose the new version is ccc and all the partners in it are members of F. If there is none, L = ccc, against Lemma 4(b). The member ccc is not in F, by Lemma 4(b). So there is exactly one partner, it is cc, and L = J ⊎ c with σ(J) = 2c, against Lemma A. ∎

**Lemma C.** Suppose R* has a class Q with xe ⊂ Q (possibly Q = xe). If R* is not beside t, then one of these holds:
(i) ccc and xe are classes of R*, and Q is the only class of R* into which xe packs (so Q = xe);
(ii) cc and cxe are classes of R*, and Q = cxe is the only class into which xe packs.
*Proof.* By (U1) and (U2) the groups of A_t or of B_t are classes of R*, and the other classes form a realization of (W₀, y₀). By (U3), xe does not pack into any of these. ∎

## 3. Proof of Theorem 1

**Excluded pairs.** By Proposition 9.73(1), (m, 0̂), (m, v), (m, t), (km, 0̂), (km, k), (km, t) do not occur. In the pair (km, kn) we cancel cc and get the pair (m, n). There remain seven pairs. In each of them we show that R* is beside t and that xe packs into it.

**(m, k):** xe, F and cc, G. Take T = B_t ⊎ R₀ and let xe be the partner of the core member cc. Then R* has the classes xe and cxe. By Lemma C (two classes contain xe), R* is beside t.

**(m, n):** xe, F and cx, G. The sums are 2c, σ(F) and c + x, σ(G). As c + x ≠ 2c, G has a member J with σ(J) = 2c. Take T = B_t ⊎ R₀ and let xe be the partner of J. Let H ∈ F be the partner of cx, and let L ∋ J be the class of R₀ that contains J. The classes of R* are cc, H ⊎ e, the new version Q = xe ⊎ (L − J) of L (with other members of L also replaced), and the new versions of the other classes of R₀.
- Case (i): ccc is a class of R*. It is not H ⊎ e, not Q, and by Lemma B not another new version. Impossible.
- Case (ii): Q = cxe. Then L − J has one element, which is c, because a member of G inside L − J would leave at least two elements. So L = J ⊎ c, against Lemma A.

**(m, kn):** xe, F and cc, cx, G. Take T = B_t ⊎ R₀, let xe be the partner of cc, and H ∈ F that of cx. The classes of R* are xe, H ⊎ e, and new versions of classes of R₀, in which all partners are members of F.
- Case (i): ccc is not H ⊎ e and, by Lemma B, not a new version. Impossible.
- Case (ii) is impossible, because xe is a class and xe ≠ cxe.

**(m, h):** xe, F and ccc, G. Since 3c ≠ 2c, G has a member J with σ(J) = 2c. Take T = A_t ⊎ R₀ and let xe be the partner of J. Then R* has the class xe of A_t, which was not changed, and another class that contains the new xe. By Lemma C, R* is beside t.

**(km, h):** cc, xe, F and ccc, G. G has two members J₁, J₂ with the sum 2c. Take T = A_t ⊎ R₀, with cc and xe the partners of J₁ and J₂. Again R* has the old class xe and another class that contains xe.

**(km, n):** cc, xe, F and cx, G. G has two members J₁, J₂ with the sum 2c, in classes of R₀. Take T = B_t ⊎ R₀, with cc and xe the partners of J₁ and J₂, and H ∈ F the partner of cx. The classes of R* are the old cc, H ⊎ e, and new versions of the classes of R₀.
- Case (i): ccc is not H ⊎ e. If it is a new version, then by Lemma B a partner in it is a core member, and this is cc (not xe). So the class was J₁ ⊎ c, against Lemma A.
- Case (ii): cxe is the class that contains the new xe, so it was J₂ ⊎ c, against Lemma A.

**(km, v):** cc, xe, F and cxe, G. G has two members J₁, J₂ with the sum 2c, since 2c, 2c, σ(F) = 3c, σ(G). Take T = B_t ⊎ R₀, with cc, xe the partners of J₁, J₂, and H ∈ F, σ(H) = 3c, the partner of cxe. The classes of R* are the old cc, H, and new versions of the classes of R₀. H is not ccc by Lemma 4(b). The rest is as for (km, n).

So xe packs into a realization beside t in all cases. The second assertion of Theorem 1 is Theorem 9.68(a). ∎

*Remarks.* (1) In (ii) for (m, n), (km, n), (km, v): the new version of L is cxe and contains the partner xe, so exactly one further element c remains, and it is not in a replaced member, because members have at least two elements. (2) If the partner of J is xe and L contains further members of G, these are replaced too; the class has then at least four elements and is neither ccc nor cxe. (3) No use is made of the rank or of the number of moved marks.

## 4. What this gives

(TW′) is now equivalent to condition (N) alone for every moved mark: no element of U_b = E((L_m ∪ L_b) × P₀) has a representative that packs into a realization beside t. By Theorem 9.68(b) this is known for z = 0̂, d ∈ {m, b}.

*The same exchange and (N).* Let g pack into a realization R beside t with q(g) = E(d, z), d ∈ L_m. Exchanging g for K_d ⊎ F inside R gives a realization R* into which xe packs. If R* is beside t, Theorem 9.68(a) applies. So for a moved mark R* is never beside t, and by Lemma C exactly one class of R* contains xe. This is the remaining case: a realization R beside t that turns into A_t ⊎ R₀ or B_t ⊎ R₀ by an exchange inside a lower family. The rank-five interval of ANS-341, Section 5 (91 elements) shows that it occurs: {6 11, 8 10 12, 9 9, 10 10} becomes {8 9, 9 10 11, 6 12, 10 10}, which is B_t ⊎ {8 9, 6 12}. In that interval the mark is not moved, so it is not a counterexample to (N) for moved marks.

## 5. Computation

**Complete lists (`r5all/mfib2.py`, `r5all/mixswap.py`).** A mixed pair is a pair (d, z), (d′, w) with the same value such that one of d, d′ lies in {q, kq} for an outer atom q and the other does not.

| | rank 5 | rank 6 |
|---|---|---|
| unprotected t | 235 | 18,729 |
| t with some mixed pair | 23 | 731 |
| mixed pairs that contain m or km | 0 | 0 |
| mixed pairs that contain b or kb for an atom b ≠ m in the orbit of the mark | 0 | 0 |

So Theorem 1 is not tested in these ranks: its hypothesis never holds there. All mixed pairs come from nonmark atoms outside the orbit. Their types (n, n′ nonmark), with the number of t in ranks 5 / 6 and the smallest rank of the common value: (n, 0̂) and (kn, k) 20 / 637, ranks 1 and 2; (n, v) and (kn, t) 3 / 97, ranks 3 and 4; (n, n′) and (kn, kn′) 1 / 23, ranks 2 and 3; (n, k) and (kn, 0̂) 1 / 20, rank 2; (kn, n′) 0 / 1, rank 3; (n, t) and (kn, v) 0 / 3, rank 4. The type (n, h) does not occur.

**Examples in which the hypothesis holds (constructed).** t is unprotected by a direct test of (U1)–(U3) on all realizations. For every coincidence that involves m or km, the exchange was carried out for up to 200 representatives G of w (5 in the last three rows), with one representative F of z and with all sum-preserving bijections. In every case R* is a realization beside t into which xe packs.

| type | intervals | ranks | exchanges | exceptions |
|---|---|---|---|---|
| (m, k): the 432-element example of ANS-341 | 1 | 7 | 2 | 0 |
| (m, k), (m, kn) (`mixsyn.py`, seeds 1 and 2) | 199 | 7–9 | 1,096 | 0 |
| (m, n), (km, kn) (`mn_ex.py`) | 12 | 9 | 96 | 0 |
| (km, v) (`hard_ex.py`) | 6 | 13 | 96 | 0 |
| (km, n) | 6 | 14 | 24 | 0 |
| (km, h) | 6 | 15 | 96 | 0 |
| (m, h) | none found | – | – | – |

For (m, h) two explicit families of solutions of the signature identity were tried; in all of them t is protected (3,111 and 1,002 attempts). I do not know whether this type occurs. The proof covers it.
