# Cores p^a: the merged survivors cancel

> Paper proof written by AI, not machine-checked, not refereed by a human.

Notation: for y ∈ 𝒩 (all parts ≥ 2) and k ≥ |y|, μ(y, (k)) := μ_𝒩(y, (k)) = μ_P(y ∪ 1^{k−|y|}, (k)). The A-trick
is `upper_bounds.md` §1: for A ∈ (x, w] with A ≠ w, μ(x, w) = −Σ_{y ∈ (x, w), y ≱ A} μ(y, w).

## 1. Theorem: cores 2^a

**Theorem 1.1.** For a ≥ 2 and k ≥ 2a + 1,

    μ(2^a, (k)) = − Σ_{r ≥ 1} μ(3^r 2^{a−r}, (k)),

i.e. in P_k: Σ_{r=0}^{a} μ(3^r 2^{a−r} 1^{k−2a−r}, (k)) = 0.

*Proof.* For L ≥ 1 put U(L) := Σ { μ(y, (k)) : all parts of y in {2, 3}, ℓ(y) ≥ L, |y| ≤ k }.

1. For y ∈ 𝒩: 2^L ≤* y iff Σ_i ⌊y_i/2⌋ ≥ L, and then 4·2^{L−2} ≤* y iff, in addition, y has a part ≥ 4. (A part
   ≥ 4 supplies the two 2-slots for the 4; the other L − 2 twos use the remaining Σ⌊y_i/2⌋ − 2 ≥ L − 2 slots.)
2. Let L ≥ 2 and 2L < k. Apply the A-trick to x = 2^L, w = (k), A = 4·2^{L−2}; A ≤ (k), and A ≠ (k) because
   |A| = 2L < k. It gives μ(2^L, (k)) = −Σ_{y ∈ (2^L, (k)), y ≱ A} μ(y, (k)). By step 1 the survivors are exactly
   the y ≠ 2^L with all parts in {2, 3}, ℓ(y) = Σ⌊y_i/2⌋ ≥ L and |y| ≤ k ((k) itself is not one, since k ≥ 5).
   Hence U(L) = 0.
3. Σ_{r=0}^{a} μ(3^r 2^{a−r}, (k)) = U(a) − U(a+1), and U(a) = 0 by step 2.
   - If k ≥ 2a + 3, then U(a+1) = 0 by step 2.
   - If k = 2a + 1, U(a+1) is an empty sum.
   - If k = 2a + 2, U(a+1) = μ_𝒩(2^{a+1}, (2a+2)). Every y in that interval has only even parts, so the interval
     is isomorphic to [1^{a+1}, (a+1)] in P_{a+1}, where μ = 0 for a + 1 ≥ 3 (`basic.md` §0). ∎

Checked numerically for k ≤ 17, and for the edge cases k = 2a+1, …, 2a+5 with a ≤ 5.

## 2. Theorem: cores p^a

**Theorem 2.1.** Let p ≥ 2, a ≥ 2 and pa < k. Then

    μ(p^a, (k)) = − Σ { μ(y, (k)) : y ≠ p^a, y ≠ (k), all parts of y ≤ 2p − 1, #{parts ≥ p} ≥ a }.

*Proof.* The slot argument of §1 with p in place of 2: p^a ≤* y iff Σ⌊y_i/p⌋ ≥ a, and A = (2p) ⊔ p^{a−2} ≤* y iff,
in addition, some ⌊y_i/p⌋ ≥ 2. The A-trick with this A has exactly the stated survivors. ∎

None of the survivors merges two parts of ν: for cores p^a the "merge" layer contributes nothing.
Checked numerically for p = 3, 4, a = 2, 3, k ≤ pa + 8 (32 cases, 0 failures).

## 3. The statement fails for mixed cores (numerical)

The natural extension, μ(ν, (k)) = −Σ over the y ∈ (ν, (k)) that admit no single merge of ν, is false for mixed
cores (`compute/nomerge.py`): for ν = (3,2,2), k = 13 and for ν = (4,2,2), k = 16 the complementary sum is −2
instead of −1; at k = 16 it fails for 60 of 121 cores. With several merge types one A-trick does not suffice;
`crosscut.md` gives the exact replacement.
