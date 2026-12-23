# Lifting one branch at a time: which families have a principal lift

2026-12-23. Appendix to [`paper.md`](paper.md), version 24 (Theorems 9.63 and 9.64). The theorem and its proof were found by OpenAI Codex ([`ANS-335`](../../reviews/ANS-335-codex-branch-lifting.md)) and refereed by Anthropic Claude ([report](../../reviews/ANS-335-claude-review.md): no gap; five points to be made explicit, which are written out here and marked †). This text was written by Claude after that report. It was reviewed by OpenAI Codex in the REQ-343 referee report ([ANS-343](../../reviews/ANS-343-codex-referee-v24.md)) and accepted with the listed corrections, which are made here. In version 26 the base in rank at most four (Section 2) and the statement on C₅ (Section 8) are taken from [`handrank4.md`](handrank4.md), where they are proved by hand; before, they were finite computations. Not checked by a human; not in Lean.

## 0. Setting and results

Notation is that of [P6] (`paper.md`) and of [L] (`lifting.md`). (W, y) and (W′, y′) are reduced and sum-free, P = [W, y], P′ = [W′, y′], q: D → P is the diagram, and primes denote the objects of (W′, y′). U is the poset of formal families, ⪯ is packing, ↓f = {g : g ⪯ f}, C(f) is the content of f, and ∂f is the set of its lower covers. M is the set of groups contained in a class of a realization.

For an element s of type Δ with core c³xe, x + e = 2c, the two representatives are

> A_s = {ccc, xe} (small branch, |↓A_s| = 6) and B_s = {cc, cxe} (large branch, |↓B_s| = 10).

The mark is m(s) = ⟨xe⟩, and the *outer atoms* of s are ⟨xe⟩, ⟨cx⟩, ⟨ce⟩. The coatom ⟨ccc⟩ of [0̂, s] is the only one with a single atom, ⟨cc⟩, below it. So every isomorphism β maps ⟨ccc⟩ and ⟨cc⟩ of s to ⟨c′c′c′⟩ and ⟨c′c′⟩ of βs, and outer atoms to outer atoms.

**Definition.** Let β: P → P′ be an isomorphism. The mark of s is *moved* if β(m(s)) ≠ m′(βs). A family f ∈ D is *β-admissible* if A_s ⋠ f for every s whose mark is moved. A *principal lift* of f is an order isomorphism γ: ↓f → ↓f′ with f′ ∈ D′ and q′γ = βq on ↓f.

**Theorem 1 (branch lifting; every rank).** A family f ∈ D has a principal lift if and only if it is β-admissible. The lift is unique, and the lifts of two families agree on the families below both. Together they form an order isomorphism from the β-admissible families of D onto the β⁻¹-admissible families of D′.

**Corollary 2.** Call a family *safe* if A_s ⋠ f for every s of type Δ. Then β induces a bijection R ↦ R′ from the safe realizations of y to those of y′, with β(q(↓R)) = q′(↓R′).

**Theorem 3 (coordinates).** Let t be an unprotected element of type Δ, P₀ = [W₀, y₀] ≅ [t, 1̂] as in Proposition 9.60, and E: [0̂, t] × P₀ → P the map E(q(a), q₀(f)) = q(a ⊎ f). Define E′ in the same way for βt. Let β_Δ be the restriction of β to [0̂, t], and β₀: P₀ → P₀′ the isomorphism given by β on [t, 1̂]. Then βE(d, z) = E′(β_Δ d, β₀z) for all d ≤ t and z ∈ P₀.

*Status.* The proofs are by hand and use results of [P5], some of which have computer-assisted proofs. They use Theorems 9.49, 9.51 and Proposition 9.60, and in rank at most four [`handrank4.md`](handrank4.md) (cited as [H]). The classification in rank four (Theorem 9.30) and the finite checks used before version 26 are no longer needed; they remain as corroborations (Section 9).

## 1. Necessity and uniqueness

*Necessity.* Let γ be a principal lift of f and A_s ⪯ f. Then γ(A_s) represents βs and has a down-set with six elements, so γ(A_s) = A′_{βs}. The atoms below A_s are ⟨cc⟩ and m(s), and those below A′_{βs} are ⟨c′c′⟩ and m′(βs). Since β⟨cc⟩ = ⟨c′c′⟩, we get β(m(s)) = m′(βs). So no moved s has A_s ⪯ f.

*Uniqueness.* By Theorem 9.41(1) a family is determined by its value and its set of lower covers. Induction on the rank shows that two lifts agree wherever both are defined. ∎

If γ is a principal lift of f, then f′ = γ(f) is β⁻¹-admissible, since γ⁻¹ is a principal lift of f′ for β⁻¹. So once "admissible ⇒ lift" is proved for all pairs and all isomorphisms, the last statement of Theorem 1 follows.

*Proof of Corollary 2.* A safe R is admissible for every β. Its image R′ has the value β(1̂) = 1̂, so it is a realization. If A′_{s′} ⪯ R′, then γ⁻¹(A′_{s′}) represents β⁻¹s′ and has a down-set with six elements, so A_{β⁻¹s′} ⪯ R, a contradiction. Use β⁻¹ for the converse. ∎

The image q(↓R) need not be a down-set of P. For Δ itself, q(↓B) does not contain ⟨ccc⟩.

## 2. Admissible families lift: rank of f at most four

We prove "admissible ⇒ lift" by induction on the rank of f, for all reduced sum-free pairs and all isomorphisms at once.

*Reduction to f a realization.* By Proposition 9.40, [0̂, q(f)] is the interval of the reduced sum-free pair (C(f), s), where s is the multiset of sums of f. Its diagram is the part of D over [0̂, q(f)], and its realizations are the representatives of q(f). The elements of type Δ below q(f), their marks and their representatives are the same in both descriptions. The same holds for βq(f). So we may assume that f is a realization of y, and then rk P = rk f and W = C(f).

*Rank at most four (by hand, [H]).* If P has no element of type Δ, there are no marks, β lifts to the diagrams by [H], Proposition 1.1 and Theorem 4.1, and all families are admissible. Suppose P has an element of type Δ and is not isomorphic to one of Δ, C₁, …, C₅ (Proposition 9.43). Then P has rank four, because in rank three an interval with an element of type Δ is Δ. By [H], Theorem 3.1, β preserves the marks, and by [H], Theorem 4.1, it lifts. So no mark is moved and every family has a principal lift, the restriction of the lift.

Let P be one of the six intervals. By [H], Section 2.7.4 (Proposition 2.9; for Δ, Theorem 9.13), the diagrams of both presentations are isomorphic to the standard model of the class, with their actual marks. The isomorphisms onto the model are lifts of isomorphisms κ, κ′ of P and P′ onto the interval of the model. Put α = κ′βκ⁻¹, an automorphism of that interval.

† *α and β correspond to each other in admissible families and principal lifts.* Since κ and κ′ lift, they preserve all marks (Section 1). So β moves the mark of s if and only if α moves the mark of κ(s). Composition with the lifts of κ and κ′ turns principal lifts for α into principal lifts for β, and conversely.

So it is enough to consider the automorphisms of the six standard models. The families with a principal lift are exactly the admissible ones ([H], 2.7.1–2.7.3 and table (2.8)):

| class | families | automorphisms | moving the mark | admissible families for each of these |
|---|---|---|---|---|
| Δ | 12 | 6 | 4 | 11 |
| C₁ | 24 | 6 | 4 | 22 |
| C₂ | 36 | 4 | 2 | 34 |
| C₃ | 32 | 2 | 1 | 30 |
| C₄ | 22 | 2 | 1 | 20 |
| C₅ | 19 | 6 | 4 | 17 |

## 3. The induction step: construction of the image

Let f be a β-admissible realization of rank r ≥ 5, and assume the claim for families of smaller rank.

*The proper part.* Every g ≺ f is admissible, so it has a principal lift γ_g. By uniqueness these agree on common domains. Let γ⁻ be their union, defined on ↓f ∖ {f}, with image J ⊆ D′.
- J is a union of sets ↓γ_g(g), so it is down-closed in D′ and in U.
- γ⁻ is injective. Take two families of least rank with the same image. Their values agree. Their sets of lower covers have the same image, so they agree by injectivity in lower rank. By Theorem 9.41(1) the families are equal.
- † γ⁻ reflects the order. If γ⁻h₁ ⪯ γ⁻h₂, then γ⁻h₁ = γ_{h₂}(h) for some h ⪯ h₂, and h = h₁ by injectivity.

So γ⁻ is an order isomorphism from ↓f ∖ {f} onto the down-closed set J.

*f simple.* Then f = ⟨W⟩ and every submultiset of W with at least two elements is in M. In particular c²xe ∈ M for every core c³xe in W. By Theorem 9.51(a) all marks are preserved, and Theorem 9.49 gives a lift of β.

*f not simple.* Let θ: ↓N(f) → ↓f be the isomorphism from the normal form ([P5], Proposition 5.5). γ⁻θ maps ↓N(f) ∖ {N(f)} isomorphically onto J. Theorem C and Lemma A of [L] concern such maps in U only and mention no marks. They give z ∈ U with ∂z = γ⁻(∂f) and ↓z = J ∪ {z}. So γ = γ⁻ ∪ {f ↦ z} is an isomorphism ↓f → ↓z. As in [L, Section 3], z is not simple: its only member would have r + 1 ≥ 6 entries, so N(z) = z, and there is no gluing from N(f), which has at least two members, to z. Every value in z occurs in a lower cover of z, hence in W′.

If z ∈ D′, then z has rank r and is a realization of y′. Its value is 1̂ = βq(f), so γ is a principal lift of f. **It remains to exclude z ∉ D′.** In that case (z, W′) is in one of the rows N1–N10 of Lemma N in [L]. We use the shapes of f listed in [L, Section 3], (R1) and (R2). They depend only on ↓f ≅ ↓z.

## 4. Rows N1–N6

- *N1, N2, N3, N6.* ↓z has one atom and is not a chain. By step 1 of these rows in [L], all members of f are powers of one value.
- *N4.* By step 1 of N4 in [L], f = (a²b)^k.
- *N5.* ↓z is a chain, and f = g^r for one pair g.

In all these cases W = C(f) has at most two different values, while the core of an element of type Δ has three. So P has no such element, and Theorem 9.49 gives a lift of β. By uniqueness it agrees with γ⁻ on the proper part. So its value f′ ∈ D′ at f has ∂f′ = ∂z. Both f′ and z are non-simple (f′ is a realization of y′ whose down-set is isomorphic to ↓f, and the argument of Section 3 applies). So f′ = z by [P5, Lemma 3.2], and z ∈ D′, a contradiction.

## 5. Rows N7–N9

Here z = π₁^{n₁} ⊎ π₂^{n₂} with (π₁, π₂) = (cx, cz), (c², cx), (c³, cx), and Lemma N gives the realization R₂′ = z − π₁ − π₂ + T′ of y′ with T′ = cxz, c²x, c³x. Choose F′ of rank r − 1 below R₂′ as in Step 1 of [L]. In N7 and N8, remove a pair of z that is still a member of R₂′, from the factor of larger multiplicity (from either one if the multiplicities are equal). In N9 with at least two members cx, remove cx. In N9 with only one member cx, replace a member c³ by c². Then F′ ∈ D′, F′ ∉ J (it contains T′, which packs into no member of z), and F′ covers two families a′, b′ ∈ J.

In [L] the preimage of F′ is taken under a lift of β over the whole proper part. Here such a lift is not available. It is replaced by the following observation.

*F′ is safe.* In N7 and N8 no member of F′ contains a value three times. In N9 a repeated triple in a member can only be ccc, while every pair contained in a member of F′ contains c. The two outer values of a core with centre c are different from c. So no A_{s′} packs into F′.

Hence F′ is β⁻¹-admissible, and by the induction hypothesis (rank r − 1, isomorphism β⁻¹) there is a principal lift δ: ↓F′ → ↓F with F ∈ D. By uniqueness δ = γ⁻¹ on ↓a′ and ↓b′. So F covers a = γ⁻¹a′ and b = γ⁻¹b′. The families a, b and all F ∈ D of rank r − 1 covering both are determined in Steps 2 and 3 of [L]:

| f | a | b | F |
|---|---|---|---|
| A ⊎ g^L, ↓A a chain, A = g₁ⁿ or u³ | A ⊎ g^{L−2} | A⁻ ⊎ g^{L−1} | A ⊎ g^{L−1} |
| (p³)^i q^ℓ, ℓ ≥ 2, q ≠ p² | (p³)^i q^{ℓ−2} | p² (p³)^{i−1} q^{ℓ−1} | (p³)^i q^{ℓ−1} |
| (p³)^i q, i ≥ 2, q ≠ p² | p² (p³)^{i−1} | (p²)² (p³)^{i−2} q, or {p³, q} if i = 2 | p² (p³)^{i−1} q |
| {(p³)^i, u³}, u ≠ p | (p³)^i | p² (p³)^{i−1} u² | (p³)^i u² |

(A⁻ is the element one step below A.) In the third row there are two more candidates in U when q = pv, namely {p²} ⊎ (p³)^{i−2} ⊎ {p³v} and, for i = 2, {p²v, p³}. They are not in D: each misses exactly the values p, p of W, so by (F2) of [L] adding the pair p² would give a realization of y = {(3p)^i, p + v}, but the result has fewer than i sums 3p.

In all cases F ⪯ f. Then F ≠ f because rk F = r − 1, and δ⁻¹ = γ on ↓F by uniqueness. So F′ = γ(F) ∈ J, a contradiction.

## 6. Row N10

Here z = (c³)^i (cx)^ℓ, W′ = C(z) − c + e and x + e = 2c. By Lemma N, z − cx + xe is a realization of y′. So P′ has the element t′ of type Δ with representatives {ccc, xe} and {cc, cxe}. Put s = β⁻¹t′, and let its core be p³uv with mark ⟨uv⟩.

(1) γ⁻¹⟨ccc⟩ = ⟨ppp⟩. Indeed β⁻¹ maps the value of ⟨ccc⟩ to the value of ⟨ppp⟩ (Section 0), and ⟨ppp⟩ is the only family with this value, since its content has three entries.

By (R1) and (R2) of [L], f has one of the following shapes.
- *f = g₁² g₂^ℓ, all members pairs* (i = 1). Then γ⁻¹⟨ccc⟩ = {g₁, g₁}, against (1).
- *f = (a³)^i q^ℓ with q ≠ a²*, where i = 1 is included. Here γ⁻¹⟨ccc⟩ is ⟨aaa⟩, or possibly {a², a²} if i = 2. † By (1) the second does not occur, and a = p is the centre of s.
- *f = {(a³)^i, w³} with w ≠ a* (i ≥ 2, ℓ = 2). Then γ⁻¹⟨cx⟩ = ⟨ww⟩. But ⟨cx⟩ is an outer atom of t′, so γ⁻¹⟨cx⟩ is an outer atom of s, a pair of two different values. Contradiction.

So f = (p³)^i q^ℓ. Since γ⁻¹⟨cx⟩ = ⟨q⟩ is an outer atom of s, q ∈ {pu, pv, uv}.
- If q = pu, then W = C(f) does not contain v, although the core p³uv of s lies in W. Contradiction. The case q = pv is the same.
- If q = uv, then A_s = {ppp, uv} ⪯ f. But β(m(s)) = ⟨cx⟩ ≠ ⟨xe⟩ = m′(t′), so the mark of s is moved, and f is not admissible. Contradiction.

So z ∈ D′, and the induction is complete. This proves Theorem 1. ∎

**Remark.** Row N10 is the only place where admissibility of f itself is used. It is the obstruction that occurs: in Δ, the four automorphisms that move the mark have no lift on the small branch.

## 7. Literal members

From now on t is unprotected, with core c³xe, W₀ = W − c³xe and y₀ = y − {2c, 3c}. We use Proposition 9.60 in this form:
- (U1) c²xe ∉ M.
- (U2) If a realization R has ccc and xe in two different classes, these classes are exactly ccc and xe. If it has cc and cxe in two different classes, these classes are exactly cc and cxe. (Otherwise a value of W₀ would be attached to a class of a representative of t below y.) The other classes of R then form a realization of (W₀, y₀).
- (U3) If {u, v} is a residual pair (a group of M(W₀, y₀)) and u + v = 2c, then u = v = c.

**Lemma 4.** (a) If A_t or B_t packs into a family F ∈ D, its two groups are members of F. (b) No residual group properly contains cc. In particular ccc is not a residual group.

*Proof.* (a) Let F ⪯ R for a realization R. The two groups do not lie in one class of R, by (U1), so by (U2) they are classes of R. A member of F that contains one of them lies in the same class, hence is equal to it. (b) † Suppose a class G of a realization R₀ of (W₀, y₀) contains cc properly. The realization {cc, cxe} ⊎ R₀ of y then has cc inside G and cxe in another class, and G ≠ cc. This contradicts (U2). ∎

**Lemma 5.** Every z ∈ P₀ has a representative F₀ in the diagram D₀ of (W₀, y₀) that is β-admissible as a family of D.

*Proof.* Take any representative F₀. If A_s ⪯ F₀ for some s whose mark is moved, then s is unprotected by Theorem 9.51, so the two groups of A_s are members of F₀ by Lemma 4(a). Replace them by the groups of B_s. † Content and sums are unchanged, so the new family has the same value z, and it lies in D₀ because every family with a value in P₀ packs into a realization of (W₀, y₀). † The number of members of the form ddd drops by one, since B_s = {dd, duv} has no such member. So the process ends. ∎

**Lemma 6.** If F₀ is as in Lemma 5, then G = {cc, cxe} ⊎ F₀ and K = {ccc} ⊎ F₀ are β-admissible.

*Proof.* Let A_s = {ddd, uv} pack into G or K with the mark of s moved. As before, s is unprotected and ddd and uv are members. In G, neither cc nor cxe is of the form ddd or a pair of two different values. So both are members of F₀, a contradiction. In K, the pair uv is a member of F₀, so ddd is not (F₀ is admissible), and ddd = ccc is the core member. Then u + v = 2c with u ≠ v, against (U3). ∎

## 8. Proof of Theorem 3

Let z ∈ P₀ and let F₀, G, K be as above. If z = 0̂, the statement is βE(d, 0̂) = E′(β_Δ d, 0̂), which is the definition of β_Δ. So we may assume F₀ ≠ ∅. Let γ_G and γ_K be the principal lifts, which agree on common families. Let p be the centre of βt, so γ⟨cc⟩ = ⟨pp⟩ and γ_K⟨ccc⟩ = ⟨ppp⟩.

**Claim.** γ_K(a ⊎ b) = γ_K(a) ⊎ γ_K(b) for a ⪯ {ccc}, b ⪯ F₀, and γ_G(a ⊎ b) = γ_G(a) ⊎ γ_G(b) for a ⪯ {cc, cxe}, b ⪯ F₀.

*Proof.* By Lemmas A and A′ of [L], a failure gives a family x = a ⊎ b with a, b ≠ ∅ of one of the following forms. (Here γ is defined on the whole down-set. So the top a ⊎ b = K or G is treated like the other families, and the proofs of these lemmas and of Lemma S apply without change.)
- (E1) x = {g, h}, g ≠ h, and γx = ⟨u²v⟩.
- (E2) x = {g, g} and γx = ⟨u³⟩, γ⟨g⟩ = ⟨u²⟩.
- (E3) x = {aaa, aa}, with one part on each side, and γx = ⟨u⁴⟩.

*For K.* The part on the side of ccc is cc or ccc.
- (E1) By Lemma S of [L], a group of size three on the side of g that contains g must have shape (2,1). But ccc does not.
- (E2) x = {cc, cc} and u = p. † So γ_K{cc, cc} = ⟨ppp⟩ = γ_K⟨ccc⟩. The last equality holds because ⟨ppp⟩ is the only family with the value β⟨ccc⟩. This contradicts injectivity.
- (E3) By Lemma 4(b), ccc is not a residual group. So x consists of the core member ccc and a residual pair cc, and γ_K x = ⟨p⁴⟩. By Proposition 9.60, E(t, ⟨cc⟩) covers t and has a lower interval of type C₅. Its image covers βt and has type C₅. By Proposition 9.60 for βt it is E′(βt, ⟨pp⟩). In C₅ only one element of rank three has a single atom below it, and it is the value of {ccc, cc} ([H], Lemma 2.10). So β q(x) = q′({ppp, pp}), whose sums are 3p and 2p, while ⟨p⁴⟩ has the sum 4p. Contradiction.

*For G.* Let g be the pair on the side of {cc, cxe}.
- g = cc: (E1) and (E2) are statements about {cc, h} ⪯ K, where γ_G = γ_K, and were excluded.
- g ⊂ cxe: (E1) contradicts Lemma S, since cxe has three different values. (E2) is impossible because γ⟨g⟩ is an outer atom of βt, a pair of two different values.
- (E3) needs a residual group ccc, or a group aaa in {cc, cxe}. Neither exists. ∎

Now put H₀ = γ_G(F₀) = γ_K(F₀). γ_G maps B_t = {cc, cxe} to a representative of βt with ten families below it, so to B′_{βt}. By the claim, γ_G(G) = B′_{βt} ⊎ H₀. By (U2) for βt (which is unprotected, since protection is a property of the interval), H₀ is a family of (W₀′, y₀′). Its value satisfies

E′(βt, q₀′(H₀)) = q′(γ_G G) = β q(G) = βE(t, z) = E′(βt, β₀z).

The map E′(βt, ·) is the isomorphism of P₀′ with [βt, 1̂], so q₀′(H₀) = β₀z.

Every d ≤ t with d ≠ ⟨ccc⟩ has a representative a ⪯ {cc, cxe}. So βE(d, z) = q′(γ_G(a ⊎ F₀)) = q′(γ_G(a) ⊎ H₀) = E′(β_Δ d, β₀z). For d = ⟨ccc⟩ use K: βE(d, z) = q′({ppp} ⊎ H₀) = E′(β_Δ d, β₀z). ∎

E need not be injective. If cc is a residual group, then E(⟨cc⟩, 0̂) = E(0̂, ⟨cc⟩).

## 9. Computations

*Not used in the proofs since version 26:* the table in Section 2 and the statement on C₅ in Section 8 are proved by hand in [H]. They were found by computation (`base_cases.py` of Codex; recomputed by the referee with its own program [`bl_base.py`](../../scripts/general-intervals/v24/bl_base.py)), which remains a corroboration.

*Further checks, not used in the proofs* (referee's program [`bl.py`](../../scripts/general-intervals/v24/bl.py), every type with an element of type Δ in the complete lists):

| | rank five | rank six |
|---|---|---|
| types / classes of intervals | 520 / 342 | 56,176 / 42,562 |
| isomorphisms tested | 9,994 | 7,053,161 |
| pairs (isomorphism, family) | 616,280 | 1,479,948,361 |
| not admissible | 20,421 | 32,326,688 |
| disagreements with Theorem 1 | 0 | 0 |

Rank five is complete. In rank six, 83 classes with more than 12 types were tested only through one fixed type (all automorphisms of each type and the isomorphisms to and from the fixed type; 63,671 pairs of types were skipped). Theorem 3 was tested in rank five for all isomorphisms (405,416 pairs (d, u) with d ≤ t ≤ u) and in rank six for 1,273 of the 8,285 classes with an unprotected element (518,589,478 pairs), without a failure. In ranks six to eight, Theorem 1 was also tested on six products, among them Q × Δ with Q = ({3⁴, 4³, 5}, {8, 9, 12}), without a failure.

## 10. Dependencies

- [P5]: Lemmas 3.1–3.3, Definition 1.0′, Proposition 5.5, Theorems 1.1, 1.2, 2.2.
- [P6]: Lemma 2.5; Theorems 9.13, 9.41, 9.49, 9.51; Propositions 9.40, 9.60.
- [H]: [`handrank4.md`](handrank4.md), Proposition 1.1, Proposition 2.9, Lemma 2.10, table (2.8), Theorems 3.1 and 4.1.
- [L]: Lemmas A, A′, S, Theorem C with the statements (C1)–(C4) (by hand in [H], 3.3), Lemma N, and the shapes (R1), (R2) with Steps 1–3 of the proof of Theorem B.

Statement (A) is not used.
