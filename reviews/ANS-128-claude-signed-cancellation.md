ANS-128 — Signed cancellation in nu(a,b): support extension, (P1), complementation, structure

Written 2026-12-11 (JST from `date`; report finished after 14:53). Folder: working folder, not published.
No Lean, no git, no outward writes. Each computation < 5 min, `nice -n 15`.

**Summary.** No bound proved. Two routes are closed by explicit counterexamples (repeated mixed blocks do not
vanish; the Björner–Walker complementation identity fails in V_{a,b}). Proved: three small lemmas (L1-L3 below) and
the equivalence of (P1) with the target. One structural observation (weights are polynomial in the multiplicity of the
minimal block (2,1) in the computed cases) is NUMERICAL.

## 1. Extending the support theorem to mixed blocks

### 1.1 Repeated mixed blocks do not vanish (NUMERICAL, exact; proof for one family)
Data: all 194,216 core weights with sigma <= (15,15) (`corevals-15-15.pkl`, cross-checked in ANS-123).
- Only 822 of 194,216 core weights are zero. The smallest zero cores are {(2,2),(2,2)}, {(1,2),(2,1),(2,2)},
  {(2,3),(3,3)}, {(3,2),(3,3)}, ... (list in `rep.py` output); they have no common "repeated block" pattern.
- **Smallest repeated mixed block with nonzero weight:** w({(2,1),(2,1)}) = 1 (sigma=(4,2)). So no involution of the
  Theorem-1 type can delete all repeated core blocks.
- Multiplicities: w((2,1)^m) = 1 (m<=7), w((2,2)^m) = -1,0,1,-1,0,1,-1, w((3,1)^m) = (-1)^m, w((3,2)^m) = 2,3,-1,-29,-101,
  w((3,3)^m) = -3,-8,194,586,-48073 (m=1..5). Repeats of larger blocks grow.
- The relations w(P+v+v) = ±w(P+v) fail for every v tested ((2,1): equality in 455 of 20,416 pairs; (3,1),(2,2),(3,2)
  similarly) (`h1.py`).

**L1 (PROVED).** w((2,1)^m) = 1 for all m >= 1 (and symmetrically for (1,2)).
*Proof.* The only core block fitting in capacity (2,1) is (2,1), so the cores below (2,1)^m are (2,1)^k, k<=m. For
Q=(2,1)^k, k<m, the free slots have capacity (2,1), each holding at most one atom from {(2,0),(1,1)} and never (0,2).
Hence S ⊆ A fits iff S ⊆ {(2,0),(1,1)} and |S| <= m-k. If m-k >= 2, c = 1-2+1 = 0; if m-k = 1, c = 1-2 = -1. By
ANS-120 (20), w((2,1)^m) = w((2,1)^{m-1}) = ... = w((2,1)) = nu(2,1) = 1. ∎

**L2 (PROVED, a locality tool).** c(P,Q) = 0 whenever the family of fitting atom sets is a cone, i.e. there is an atom
z such that S fits ⇒ S ∪ {z} fits. In particular c(P,Q) = 0 when all three atoms fit simultaneously.
*Proof.* A cone has reduced Euler characteristic 0, and c(P,Q) = 1 - v + e - t is minus that reduced characteristic. ∎
So in (20) only cores Q that leave "almost no" residual capacity for atoms in some coordinate contribute. This is not
locality in sigma(P)-sigma(Q): e.g. P={(10,1),(1,10)}, Q={(9,1)} leaves residual (1,10) but (2,0) never fits, and
c != 0.

**NUMERICAL observation.** The weight is affine in the multiplicity m of (2,1) in the tested families:
w((2,1)^m+(3,1)) = -(m+1), w((2,1)^m+(4,1)) = m+1, w((2,1)^m+(3,3)) = -3 (m=0..6). If w(P+(2,1)^m) is a polynomial
in m of degree <= |P| in general, repeats of the minimal blocks cost only polynomially. Not proved; not tested
beyond these families.

### 1.2 Why the "distinct blocks pay (l-1)!" route is circular as stated
The surviving terms in ANS-120 (9) include, for every (a,b), cores whose weights are themselves of the size of nu
(ANS-123 §2.2: the largest multi-block weights are two-block cores such as {(2,2),(k-2,k-2)}). A bound of the form
|w(P)| <= (l-1)! C^{|sigma(P)|} for distinct blocks contains the target as the case l = 1. So an involution can only
help if it removes **large-weight** cores, not merely repeated ones; the data show the large ones have two distinct
blocks. The integer-partition analogy (generic distinct parts give Pi_l and (l-1)! paid by n >= l^2/2) is about upper
intervals, where distinct generic blocks really do give Pi_l; for lower intervals (core weights) no such structure
appears.

## 2. (P1)

**L3 (PROVED).** (P1) of ANS-125 is equivalent to the target, up to the constants.
Write G_b = sum_{l<b} M_{bl} F_l for the start state (0,1)^b. R1 gives K_b F_b + G_b = 0 (b >= 2).
- **(P1) ⇒ target:** F_b = -H_b G_b, and sum_{h,q} N(p,q) R^{-h} <= (1-3/R)^{-b} (ANS-098 via ANS-125), so
  sum_a |nu(a,b)| Gamma^{-a} <= (1-3/Gamma)^{-b} B^b whenever every state's G satisfies (P1).
- **Converse:** G_b = -K_b F_b involves f_q for all same-length states q (not only the start state), and K_b has at
  most 2^b candidates per state. So the target for all upper intervals with b tags (the "upper-interval version" of
  the conjecture) implies (P1) with B replaced by 2(1+1/Gamma)B. The target for nu alone does not obviously imply it.
So (P1) is not weaker than the target; it is the target at one H-level. No closed form for G_b beyond G_b = -K_b F_b
was found; summing R1 over states gives only the trivial upper-set identities.

## 3. Complementation (Crapo / Björner–Walker) — fails

Take x = {(a,0),(0,1)^b} (all reds in one block). From the definitions (`bw.py`, all a,b with 2<=a<=6, a+b<=10):
- the complements of x (only 0hat below both, only 1hat above both) are exactly y_lambda = {(1,lambda_1),...,(1,lambda_a)},
  lambda a partition of b into at most a parts (zeros allowed) — proved by hand too: a common lower bound other than
  0hat exists iff y has a block with >= 2 reds; a proper common upper bound exists iff y has a block with no red;
- they form an antichain (each has exactly a blocks);
- **but** nu(a,b) != sum_lambda mu(0hat,y_lambda) mu(y_lambda,1hat). **Smallest counterexample: (a,b)=(3,2):
  nu = 2, sum = 1.** Also (4,2): -3 vs -1; (5,4): 13 vs 7. It holds for a = 2 and for b = 1 in the range.
Hence the lattice hypothesis of Björner–Walker is essential and V_{3,2} is not a lattice. The poset version would need
a correction term over pairs (y,z) of non-complement elements, which I did not find in closed form.
This was attractive because the complements are indexed by partitions of b (subexponentially many) and the lower
factor vanishes unless lambda has at most one part 1 (support theorem); its failure removes that route.

## 4. Structure of the diagonal (HEURISTIC)
Least-squares linear recurrences on nu(k,k), k<=20 (`prony.py`): order 3-4 give a dominant complex pair of modulus
≈9.7 and argument ≈0.75 (period ≈8.4), plus a real root ≈8.7, but the relative fit error is 40-55 %, so nu(k,k) is
not close to a low-order C-finite sequence. This is consistent with a D-finite diagonal of a 2-variable GF whose
dominant singularities on the relevant curve form a complex-conjugate pair (oscillation period 8-10, sign change at
k=6-7), with a polynomial factor k^alpha. Per unit of a+b, sqrt(9.7) ≈ 3.1, versus the windowed 2.80 of ANS-122; the
gap is within the fit error. Nothing here is proved.

## 5. Where it stands (exact failing lines)
- Involution route: fails at w({(2,1),(2,1)}) = 1; the large weights sit on two-block cores with distinct blocks.
- Complementation route: the identity nu = sum mu(0,y)mu(y,1) over complements is false at (3,2).
- (P1): equivalent to the target at one H-level (L3); no new identity.
- Smallest statements still sufficient: ANS-125 (P1); or a Morse matching on mixed cores with exponentially many
  critical cells (ANS-127's computations decide whether that is plausible); or a corrected complementation formula
  for non-lattices whose correction is supported on subexponentially many pairs.

## Files (working folder, not published)
`rep.py` (repeated blocks, zero cores), `h1.py` (multiplicity relations), `bw.py` (complements and the identity, from
the definition), `prony.py` (diagonal recurrences).

---

*Editorial note (2026-12-12; added on publication, not part of the report, lines 1–95 unchanged).* **Corrections (from ANS-147, a re-verification by the author of this report, not an independent referee; ANS-147 itself is not refereed).** (1) Lines 34–35: the illustration "P={(10,1),(1,10)}, Q={(9,1)} … c != 0" is wrong. The fitting family there is {∅,(1,1),(0,2),{(1,1),(0,2)}}, a cone with apex (1,1), so c = 0. Lemma L2 itself is unaffected; the intended point (c ≠ 0 is not a local property of σ(P) − σ(Q)) needs a different example. (2) Line 53 (L3) and line 8 (summary), also line 88: "(P1) is equivalent to the target" overstates what is proved. Proved: (P1) ⇒ target (conditional on the H-bound of ANS-098/ANS-125); and conversely the target **for all upper intervals with b tags** ⇒ (P1), with constant (1+1/Γ)B (the 2(1+1/Γ)B of line 59 is valid but loose). The target for ν alone is not known to imply (P1). ANS-147 accepts L1, L2, the complements of §3, the failure of the Björner–Walker identity and the numerical values of §1.1 (in the stated range).
