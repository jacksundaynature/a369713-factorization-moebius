# Two large parts: an exactly solved walk with one defect

> Paper proof written by AI, not machine-checked, not refereed by a human.

Let f(d, m) := μ((L+d, L) ∪ 1^m, (2L+d+m)), where L > m + d + 2, so that L enters only through the gap d.

**Theorem 1.** For m ≥ 2,

    f(d, m) = −f(d+1, m−1) − [d ≥ 1] f(d−1, m−1) − [d ≠ 1] f(d, m−2),

with f(d, 0) = −1, f(0, 1) = 1 and f(d, 1) = 2 for d ≥ 1.

*Proof.* Apply the A-trick (`upper_bounds.md` §1) with A = (1+1), i.e. two ones merged. The survivors y ≱ A are:
- one bump: (L+d+1, L) ∪ 1^{m−1} and (L+d, L+1) ∪ 1^{m−1} (for d = 0 these coincide);
- two bumps: (L+d+1, L+1) ∪ 1^{m−2};
- the merged blocks (2L+d) ∪ … and (2L+d+1) ∪ …, whose two contributions cancel.
The exception is the double bump when d = 1: then L + (1+1) = L + d + 1, so (L+2, L+1) ≥ A by the other grouping.
This is the consecutive-sizes rule of `upper_bounds.md` Lemma 5. ∎

Checked against exact values for d ≤ 3, m ≤ 10 (`compute/fc/frec.py`).

**Reading.** With u = |f| (the sign is (−1)^{m+1}): u(d, m) = u(d+1, m−1) + u(d−1, m−1) − [d ≠ 1] u(d, m−2). So u is
a nearest-neighbour walk on the gap d with a "−x²" term at every site except d = 1. Without the defect the
solution is polynomial (the generic value of `upper_bounds.md` §13); the single missing term at d = 1 acts as a
point potential whose bound state produces the exponential rate φ^{1/2} ≈ 1.272 for d = 0.

This picture does not extend to cores with three or more small parts: see `../negative_results.md` §8 (shift
invariance fails).
