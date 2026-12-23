# Referee report on ANS-366 (condition (**) for one-sided moves (R))

Referee: Anthropic Claude (independent instance), 2026-12-24 JST.
Object: [`ANS-366-codex-condSS.md`](ANS-366-codex-condSS.md). Background read: `moves.md`
Sections 19 (Definitions 19.1, 19.2, proof of Theorem 19.3), 25 (Definitions 25.1–25.3, Lemmas 25.4, 25.5),
29 (Definition 29.2, Theorem 29.3, Remark 29.4), 32; the working note `moveJ.md` (Proposition J.1, for context; not included, now contained in Proposition 33.14).
Codex's `check.py` was not read or used.

Claim: in a move (R) with X'=∅ and all members of X of shape T2 or T3a, distinct g,g'∈X do not overlap.

## Verdict: CORRECT

The proof is correct. I found three small presentation gaps (G1–G3), each closed in one or two lines below.
No counterexample exists in my test range (Section 5).

| Section | Verdict |
|---|---|
| 1, Case 1 (k a kernel group) | CORRECT |
| 1, Case 2 (k in a member of a unit) | CORRECT; G1 (uniqueness of the unit; a_U(∅)=∅) |
| use of c_full on non-realization families | CORRECT (legitimate, and in Case 2 essential) |
| 2, comparison of sums | CORRECT for integers; G2 (for vector values "s>t or t>s" is not exhaustive; one-line repair) |
| 3, "every g∈X is a realization class" and the conclusion | CORRECT; G3 (say why f,h are not realizations: (F1)) |
| 4, multiplicities | CORRECT |
| 5, example | reproduced by hand |

## 1. Lemma of Section 1

Setting. Since X'=∅, c_{X'} is the identity, the target rewritten system is the ordinary system of (W',y'),
and α=Φ∘e_X. By (b) of Definition 19.2 for the rewritten systems,
Φ(e_X(R)) = ψ(e_X(R)^K) + Σ_{U_j⊆e_X(R)} U'_j = R'. This uses a_j(U_j)=U'_j (an order isomorphism
↓U_j→↓U'_j sends top to top) and a_j(∅)=∅ for the units with e_X(R)|_{U_j}=∅ (bottom to bottom).

**Case 1.** k kernel: deleting one copy of k changes only the kernel part, so Φ(e_X(R)−{k})=R'−{ψ(k)}, and
likewise for S. Both have content W'−ψ(k) (every class of a realization has ≥2 elements by (F1), so
C(R')=C(S')=W') and member sums y'−{σψ(k)}. By Lemma 2.5 they are equivalent. ✓

**Case 2.** k is contained in a member C of a unit U. Since k⊆C and |k|≥2, the member k of e_X(R) overlaps C.
(U1) for the rewritten realization e_X(R) therefore gives U⊆e_X(R), and no member of e_X(R)−U overlaps a
member of U. So every copy of k in e_X(R) is a member of U, and e_X(R)|_U=U. The same holds for e_X(S).
Then (e_X(R)−{k})|_U=U−{k}, which lies in ↓U, and the kernel part and the other unit parts are unchanged. So
Φ(e_X(R)−{k})=R'−U'+V with V=a_U(U−{k}), and likewise Φ(e_X(S)−{k})=S'−U'+V. Here U'⊆R' and U'⊆S' as
sub-multisets by (b). Content and sums agree as stated, so the two families are equivalent. ✓

*G1.* The text should say that the unit U is the same for R and S. This holds because k lies in a member of
only one unit: members of different units of a system do not overlap (Definition 19.1, "system of units"),
and two members containing k would overlap. a_U(∅)=∅ should also be stated, as above.

**Use of c_full.** e_X(f) and e_X(h) lie in e_X(D). They are not rewritten realizations, because e_X is
injective (Lemma 25.4) and f,h are not realizations. c_full in Definition 29.2 quantifies over **all** such
pairs, so it may be applied, and its reflection direction gives e_X(f)≈e_X(h), i.e. f≈h (the rewritten
equivalence is carried over from D by definition). This is legitimate.

It is also where the full condition matters. In Case 2 the restriction e_X(f)|_U=U−{k} is neither ∅ nor U,
so condition (c) of Definition 19.2 (the first version of (R), Remark 29.4) would not apply. In Case 1,
(c) would apply, since all unit restrictions are ∅ or the whole unit. The statement "this dependency is
essential" is accurate for Case 2.

## 2. Lemma of Section 2

[f]=y−{s}+{σ(a),x} and [h]=y−{t}+{σ(b),z} are correct: R is a realization, so its member sums are y (F1),
and x is the one value of W left unmerged. Cancellation gives (1) {σ(a),x,t}={σ(b),z,s}.

*G2.* In paper 6, values are nonzero vectors in ℕ^c (Section 1). For vectors, "s>t, or t>s, or s=t" is not
exhaustive. Repair, with no case split: s occurs on the right of (1), so it equals σ(a), x or t. Now
s−σ(a)=x and s−x=σ(a) are nonzero vectors with nonnegative coordinates, so s≠σ(a) and s≠x. Hence s=t.
Equivalently, compare the coordinate sums ℓ: ℓ(σa),ℓ(x)<ℓ(s). Section 4's appeal to "positivity of the
entries" is the right idea; only the wording of Section 2 needs this change.

## 3. Proof of (**) (Section 3)

- *Every g∈X is a class of some realization.* g∈X⊆M lies in a class C of some realization. By (N2),
  C∈X, and C=g or (g=uuu and C=uuuv). C∈X has shape T2 or T3a by hypothesis, so it is not uuuv (T3b). Hence
  C=g. ✓
- *Overlap ⇒ common expansion member.* Overlapping groups share a subgroup with ≥2 elements, hence a common
  pair. For T2 uuv and T3a uuu every pair subgroup is a member of the expansion. So there is k with
  ε(g)={k,a}, ε(g')={k,b}. ✓ (This matches the case check in moveJ.md, Proposition J.1.)
- *e_X(f)=e_X(R)−{k}.* a is a pair, so it is not expandable and not in X. Hence e_X(f)=e_X(R)−ε(g)+{a}
  =e_X(R)−{k}, also when a=k (T3a). ✓ f∈D, since f⪯R.
- *G3.* "Leaves one element of W ungrouped, so neither is a realization": the reason is that [f] contains the
  value x∈W, while no entry of y is a value of W ((F1): reduced and sum-free). Say so.
- Then Section 1 gives f≈h, Section 2 gives σ(g)=σ(g'), and g=k+{r}, g'=k+{r'} give r=r' and g=g'. The case
  R=S is included and causes no problem. ✓

The theorem uses neither (A) nor (B) beyond what is built into Definition 29.2, and needs no (K). This agrees
with the text.

## 4. Section 5 (example)

W={7,10²,11,13,17}, y={31,37}. The two realizations are as stated. X={10·10·11, 10·10·17} is admissible*.
For (A): the other class does not contain 10 twice and does not overlap. For (B): ε=(10·10,10·11) or
(10·10,10·17) would need three copies of 10. (N2) holds. With k=10·10, [f]={10,21,37} and [h]={10,27,31},
which are inequivalent, as the theorem predicts.

## 5. Independent computation ([`check366.py`](../scripts/general-intervals/v28/review366/check366.py), written from the definitions)

The program checks the arithmetic core of Sections 2–3, without the move. For every reduced sum-free
presentation in the range, and every pair of realizations R,S (R=S allowed), it takes distinct triple classes
g∈R, g'∈S of shape T2 or T3a with a common expansion member k, forms f=R−g+a and h=S−g'+b, and tests [f]≠[h].

- Integer values 1–8, 4–8 blocks (12,705 multisets): 15,982 overlapping pairs; equivalent f,h: **0**.
- Vector values in ℕ² with coordinates ≤2, 4–7 blocks (6,270 multisets): 786 pairs; equivalent: **0**.

So in this range the only way to obtain f≈h is the one Section 2 excludes. The move-theoretic part
(Section 1) is checked by the argument above, not by computation.
