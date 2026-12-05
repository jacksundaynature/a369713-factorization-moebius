# The equal-length layer as a signed chain count

> Paper proof written by AI, not machine-checked, not refereed by a human.

Notation as in `upper_bounds.md` §0: 𝒩 is the set of partitions with all parts ≥ 2, ν ≤* w means that ν packs into
the bins w, and μ_𝒩(ν, w) := μ_P(ν ∪ 1^m, w) with m = |w| − |ν|.

## 1. Statement

Let ν, w ∈ 𝒩 with ℓ(ν) = ℓ(w) = a, where w has no part ≤ 2 and ν ≤ w (sorted componentwise). An **admissible
step** goes from y to y′ = y + e, with e ∈ {0,1}^a, e ≠ 0 (read as multisets), such that no two bumped parts of y
have consecutive sizes p and p + 1. Put g(w, w) = 1 and

    g(ν, w) = − Σ_{y′ admissible from ν, y′ ≤ w} g(y′, w),

that is, g(ν, w) = Σ over admissible chains ν = y_0 → y_1 → … → y_r = w of (−1)^r.

**Theorem 1.1.** μ_𝒩(ν, w) = g(ν, w).

## 2. Proof

Induction on |w| − |ν|.

**Packing criterion (C).** ν ⊔ (2) packs into ν + e if and only if two bumped parts have consecutive sizes p and
p + 1. This is Lemmas 3–5 of `upper_bounds.md` §3. (The direction ⇐ is immediate: put the part p + 1 into the bin
p + 1 that came from bumping p, and the parts p and 2 into the bin p + 2.)

**Case (i): ν ⊔ (2) packs into w.** Use the A-trick (`upper_bounds.md` §1) with A = ν ⊔ (2). In the equal-length
situation without parts ≤ 2, its survivors are exactly the y = ν + e ≤ w into which ν ⊔ (2) does not pack
(`upper_bounds.md` §2). By (C) these are exactly the admissible steps. w itself is not a survivor, because w ≥ A.

**Case (ii): ν ⊔ (2) does not pack into w.**
- Every y ∈ [ν, w] has length a. A y with at most a − 1 parts leaves an empty bin of size ≥ 3 for the extra 2,
  and a y with a + 1 parts would satisfy ν ⊔ (2) ≤ y ≤ w. Both contradict non-packing.
- So [ν, w] = {ν + e : e ≤ d}, where d = w − ν ∈ {0,1}^a has no two bumped parts of consecutive sizes; otherwise
  (C ⇐), or some d_i ≥ 2, would give a packing.
- Every element of the interval is one admissible step from ν, because a subset of a set without consecutive
  sizes has none. The chain recursion is therefore the Möbius recursion of this interval. ∎

## 3. Checks (not part of the proof)

Compared with the exact row program `compute/nrowt.c` (via `compute/chain.py`, `compute/chain2.py`), 0 failures:
parts 2..5, bins 3..6, a ≤ 5 (3,527 pairs); parts 2..7, bins 3..8, a ≤ 4 (11,339 pairs); parts 2..9, bins 3..10,
a ≤ 3 (8,249 pairs). The criterion (C ⇒) was also checked exhaustively for parts 2..9, a ≤ 6 (141,568 cases).

## 4. Reformulation

Particles at heights ν_i move up by unit steps in rounds; two particles at adjacent heights may not move in the
same round; the weight of a history is (−1)^{#rounds}. Then μ_𝒩(ν, w) is this signed count. `upper_bounds.md`
§5–§6 bounds it by a sign-reversing involution.
