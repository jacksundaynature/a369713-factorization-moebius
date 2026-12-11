ANS-130 — Two top degrees, and the thin-block family

Written 2026-12-11 (JST from `date`; thin-family computations finished 15:42, report after that).
Folder: working folder, not published. No Lean, no git, no outward writes; every run < 5 min, `nice -n 15`.
ANS-127 and ANS-129 were used as stated inputs; I did not referee them.

**Summary.** Items 1-2 (vanishing of homology below degree d-1, counting beta_d and beta_{d-1}): no proof; I give the
precise form a fibre-lemma proof would need, and why the obvious tools fail. Item 3 (thin blocks): the recurrence is
written down and proved; the family is numerically small (|M|^{1/(a+b)} <= 1.392 in the computed range); the
equal-parts transfer reproduces Gamma_2, Gamma_3, Gamma_4 exactly; P_4 is irreducible of degree 7 (not 4); and a
z-difference identity (PROVED) explains why weights are polynomial in the number of parts equal to 2. No exponential
bound is proved, even for the thin family.

## 3. Thin blocks (done first: it is the part that moved)

Thin core: P = {(l_1,1),...,(l_b,1)}, l_i >= 2, a = sum l_i. Write M(l) = w(P) (= w({(1,l_i)}) by colour symmetry).

### 3.1 The recurrence (PROVED)
Cores below P are thin cores Q = {(m_k,1)} with at most one block per slot (each slot has second coordinate 1).
Atom (0,2) never fits. With m = |Q|:
- (1,1) fits iff m < b (an empty slot (l,1), l>=1, takes it);
- (2,0) fits iff m < b, or m = b and some perfect matching Q -> P (m_k <= l) leaves a residual >= 2;
- both fit iff two empty slots exist, or an empty slot has l>=3, or (m=b-1) some matching leaves residual >= 2.
Hence, by c = 1 - [(1,1) fits] - [(2,0) fits] + [both fit] (ANS-120 (19)):
- m = b: c = 1 iff every perfect matching has all residuals in {0,1} ("tight"), else 0;
- m = b-1: c = -1 iff every injective matching leaves empty a slot with l = 2 and has all residuals <= 1, else 0;
- m <= b-2: c = 0.
So M(l) = - sum_{tight Q != P} M(Q) + sum_{special Q, |Q|=b-1} M(Q), M(empty) = 1: a one-dimensional problem
(multisets of integers >= 2). Implemented in `thin.py`; agrees with all 175 thin core weights in the 15x15 data
(`verify.py`).

### 3.2 Polynomiality in the number of 2's
**Lemma (PROVED).** For rho with all parts >= 3 and z >= 1,
  M(2^z ⊔ rho) = M(2^{z-1} ⊔ rho) + R,
where R is a signed sum of at most 2^{len(rho)+1} values M(l') with strictly smaller excess e(l') = sum(l'_i - 2) <
e(rho).
*Proof.* Parts equal to 2 cannot be lowered (1 is not a core part). Every tight Q != P lowers some part of rho, so its
excess is smaller. Among the special Q, the one with no lowering is 2^{z-1} ⊔ rho: in any injective matching of it into
P the empty slot has size <= total residual = 2, so it is a 2, and all other residuals are 0; hence it is special,
with sign +. Every other special Q lowers some part, so its excess is smaller. Lowerings are subsets of rho's parts. ∎
NUMERICAL: M(2^z⊔rho) is a polynomial in z of degree len(rho) for rho = (3),(4),(5),(3,3),(3,4) (z up to 4-5; e.g.
M(2^z,3) = -(z+1), M(2^z,3,3) = C(z+2,2), M(2^z,3,4) = -((z+2)^2-1)). CONJECTURE: degree len(rho) in general.
Consequence seen in the data: for fixed excess e = a - 2b the maximum of |M| is polynomial in b
(e=1: b; e=2: C(b,2); e=3: b^2-1, b = 3..7).

### 3.3 Size of the family (NUMERICAL)
max over l (b parts, sum a) of |M|, a = 2b..2b+14, b = 1..7 (`table.py`): max |M|^{1/(a+b)} = 1.000, 1.204, 1.301,
1.368, 1.380, 1.386, 1.392. Compare |nu(k,k)|^{1/2k} ≈ 2.18 at k=18. **The thin family is far from the size of nu on
the diagonal**; it controls row rates (3.4), not the diagonal amplitude.

### 3.4 Equal parts, the polynomials P_b(t), t = x^b (NUMERICAL, exact recurrences)
Berlekamp–Massey on n -> M((n)^b) (`bm.py`, 29 terms each, order far below half the length):
- b=2: 1 - t - t^2 (Fibonacci), dominant growth 1.618 per t = Gamma_2^2.
- b=3: (1 - t)(1 + 3t - t^2 - t^3); the cubic is ANS-129's t^3+t^2-3t-1 reversed; growth 3.2143 = Gamma_3^3.
- b=4: 1 - 5t - 16t^2 + 7t^3 + 17t^4 - 8t^5 - 2t^6 + t^7, **irreducible over Q, degree 7**; growth 7.0765 per t,
  7.0765^{1/4} = 1.6310 = Gamma_4.
So "P_b has degree b" (ANS-129, from b=2,3) fails at b=4 for this family. Degrees 2, 3, 7 (after removing the factor
1-t) do not follow an obvious pattern (Catalan numbers 2, 5, 14 bound the size of the transfer T_b of ANS-098).
**Gamma_b < 3:** the proved bound is Gamma_b <= 3 (N <= 3^h per t-step of cost h = b, ANS-098/ANS-125). Per-t growth
1.618, 3.214, 7.077 against 3^b = 9, 27, 81; nothing proved beyond <= 3^b.

### 3.5 Where the thin bound fails to close
Induction on excess with the lemma of 3.2 gives |M| <= prod over levels of 2^{len(rho)+1}, i.e. 2^{O(e^2)}: the same
quadratic exponent as D_j in ANS-102. Failing line: bounding R in 3.2 by the number of its terms. Smallest sufficient
statement: |R| <= C^{e} (z+1)^{len(rho)-1} uniformly, which with 3.2 gives |M(2^z⊔rho)| <= C^e (z+1)^{len rho} <=
(2C)^{a+b}. Numerically R is tiny (R = ±1 for rho=(3),(4),(5)).

## 1. Vanishing of H~_i for i < d-1 (not proved)

Natural tool: the orbit map f: Pi_bar_n -> V_bar_{a,b} and the poset fibre theorem (Björner–Wachs–Welker 2005, recalled
from memory, not re-checked): if every fibre f^{-1}(V_{>=v}) is l(f^{-1}(V_{>v}))-connected, then Pi_bar is homotopy
equivalent to V_bar wedged with fibre-joins. Since Pi_bar_n is a wedge of (n-3)-spheres, (n-5)-connectivity of V_bar
would follow from suitable connectivity of the fibres.
The fibre over v is the union of the cones [sigma, 1hat) over the lifts sigma of v; by the nerve lemma it is homotopy
equivalent to the complex on the lifts whose faces are the sets with join != 1hat. At a coatom v this is a discrete set
of |G|/|Stab| points (pairwise joins are 1hat). The required connectivity there is only (-1) (nonempty), which holds,
but one rank lower the fibre must be connected, and that already needs every two lifts to be linked by a chain of
lifts with proper pairwise joins. **Smallest statement to check** (computationally cheap, not done here): for every v
of corank 2, the "proper-join graph" on the lifts of v is connected; in general, the join-proper complex on the lifts
of v is (corank(v) - 2)-connected. If this fails at some v, the fibre route gives nothing at that rank; ANS-127's data
(H~_{d-1} != 0 from b>=4, a>=5) shows the full equivalence cannot hold there, so at best the theorem gives connectivity
d-2, which is exactly the target of item 1.
Integer-partition intervals (ANS-116) are not Cohen–Macaulay; I did not try to transfer that, as asked.

## 2. Counting beta_d and beta_{d-1} separately (not done)
I did not identify the H~_{d-1} generator at (5,4) or a combinatorial basis of H~_d. Why b <= 3 has no H~_{d-1} is also
not proved. The only proved structural fact pointing in this direction is ANS-120 Thm 1-2 (pure and size-2 blocks
vanish by a sign-reversing pairing); it is a matching on Mobius sums, not on chains, so it does not by itself give
a Morse matching.

## Files (working folder, not published)
`thin.py` (recurrence of 3.1), `verify.py`, `growth.py`, `table.py`, `bm.py`.

---

*Editorial note (2026-12-12; added on publication, not part of the report, lines 1–92 unchanged).* §3.1 and §3.2 were refereed by a separate Claude instance in ANS-148 (ACCEPT; ANS-148 itself is not refereed), with one wording point: in line 23, "both fit" means that (1,1) and (2,0) fit **within the same matching** (two empty slots; or an empty slot with l ≥ 3; or an empty slot together with an occupied slot of residual ≥ 2).
