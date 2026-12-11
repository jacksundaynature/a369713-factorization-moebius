PROVED: no vanishing theorem. Proved: (i) the BWW fibre theorem cannot apply to the orbit map Pi_bar_n -> V_bar_{a,b} in either orientation for (5,2) (its conclusion would force beta_d(V_bar) <= dim H~_d(Pi_bar)^G = 3 < 4); (ii) an exact attachment lemma: V_bar is Pi_bar_n with cones attached over pieces Z_u, and each Z_u is W_bar(u) with N(u) cones attached over partition lattices Pi_bar_|u|; (iii) a rational reformulation: H~_i(V_bar;Q) = H_{i-1}(K) for i <= d-1, where K is the kernel of Delta(Pi_bar)/G -> Delta(V_bar).

ANS-132 (Claude). Written on request (2026-12-11). Started 15:45 JST, report written after 16:11 JST (times from `date`).
Folder: working folder, not published. No Lean, no git, nothing outside the allowed folders. Each run used `nice -n 15` and a time limit.
Notation: n=a+b, d=n-3 (top dimension of Delta(V_bar)); for a multiset v of k nonzero vectors, W(v) = poset of its coarsenings
(merge order), W_bar(v) = open interval (v,1hat). Then V_bar_{a,b} = W_bar(units), and every upper interval (u,1hat) of V is W_bar(u).

## Summary (<= 40 lines)
Sources checked (step 1). From Wachs, "Poset topology: tools and applications" (arXiv math/0602226, §5.2-5.3), text read
from the PDF: Thm 5.2.1 (Quillen): fibres f^{-1}(Q_{<=y}) contractible for all y => P ≃ Q. Thm 5.3.1 (BWW): if f^{-1}(Q_{<=q})
is l(f^{-1}(Q_{<q}))-connected for all q, then Delta(P) ≃ Delta(Q) ∨ ⋁_q Delta(f^{-1}(Q_{<=q})) * Delta(Q_{>q}). Thm 5.3.3
(BWW, equivariant homology over C): the same hypothesis with "acyclic" gives
H~_r(P) ≅_G H~_r(Q) ⊕ ⨁_{q∈Q/G} ⨁_i (H~_i(f^{-1}(Q_{<=q})) ⊗ H~_{r-i-1}(Q_{>q})) ↑_{G_q}^G. The survey also fixes the conventions:
(-1)-connected = nonempty, and every complex is r-connected for r <= -2. Björner's 2003 connectivity version is NOT stated in the
survey, I could not read it, and I do not use it.
NUMERICAL (step 2, all (a,b) with a+b <= 7, homology mod 2, 3, 1000003; files fib_a_b.txt):
- Lower fibres L_v = f^{-1}(V_{<=v}) (required: (n-|v|-2)-acyclic) fail already at n=4: (3,1) v={(2,0),(1,1)}: L_v has
  H~_0=2 (two components), and (2,2) v={(1,1),(1,1)}: H~_0=1. Failure counts per (a,b) are in table 4(a).
- Upper fibres U_v = f^{-1}(V_{>=v}) (BWW on the opposite posets; required: (|v|-3)-acyclic) hold for every v with n <= 5 and for
  (3,3), (5,1), (6,1). First failures at (4,2): v={(2,1),(1,0)^2,(0,1)} (H~_1=6, H~_2=3) and v={(2,0),(1,1),(1,0),(0,1)}
  (H~_1=6, H~_2=27). Every failure up to n=7 (6 of them: (4,2),(4,3),(5,2)) misses by exactly one degree: the fibre has
  homology in its top degree |v|-2 and in |v|-3, and nowhere lower.
- So the connectivity lost is exactly one degree, both in V_bar and in the upper fibres. That matches the target, but I could not
  turn it into a proof: BWW needs the full well-connectedness.
PROVED (Prop. 1): for (5,2) BWW cannot apply in either orientation. Its equivariant version would give beta_d(V_bar) <= dim H~_d(Pi_bar)^G,
  but beta_d(Y)=3 < beta_d(V_bar)=4 (computed, s1_78.txt). The same holds for (5,3) (7<8) and (6,2) (3<5), and for (5,4), since H~_{d-1}(Pi_bar)=0.
PROVED (Lemma 1, any poset map) and (Lemma 2, sum maps): V_bar(v) is homotopy equivalent to Pi_bar_k with cones attached over
  Z_u (u ∈ W_bar(v), coarse first), with H_i(step) = H~_{i-1}(Z_u); and Z_u ≃ W_bar(u) ∪ N(u) cones over Pi_bar_{|u|} (attached by
  the sum map g_u), so ... -> ⊕ H~_{i-1}(Pi_bar_m) -> H~_{i-1}(W_bar(u)) -> H~_{i-1}(Z_u)...: H~_{m-2}(Z_u) = ker g_u*,
  H~_{m-3}(Z_u) = coker g_u*, H~_i(Z_u) = H~_i(W_bar(u)) for i <= m-4 (m=|u|).
PROVED (Prop. 3, rational): with Y = Delta(Pi_bar)/G and K = ker(C(Y) -> C(Delta V_bar)) (spanned by differences of G-orbit
  lifts of one chain of V_bar), H~_i(V_bar;Q) ≅ H_{i-1}(K) for i <= d-1. Target <=> H_j(K)=0 for j <= d-3. Exact, not a proof.
Step 3 (Babson–Kozlov): Delta(Pi_bar)/G -> Delta(V_bar) is an isomorphism iff every chain of V_bar has one G-orbit of lifts. Counting top
  cells: equal for (2,1),(2,2),(3,1); first difference at n=5: (3,2) has 27 orbit-lifts against 26 maximal chains, and (4,1) has 16 against 15.
  (I have not re-read Babson–Kozlov; I use only this counting form of their regularity condition.)
NUMERICAL: the right inductive class is {W(v): v any multiset of vectors}, which is closed under upper intervals.
  Conjecture G: H~_i(W_bar(v)) = 0 for i < |v|-4. Checked: every upper interval of V_{a,b}, a+b <= 9 (708 multisets; over Q only 4 have
  H in top-1 (plus units(4,4) mod 2), e.g. {(2,0),(1,0)^3,(0,1)^4}: H4=1, H5=35); all one-colour multisets lambda |- n <= 22 with 4 <= len <= 8 (2804;
  top-1 occurs 266 times from n=15, e.g. (3,3,2,2,2,1,1,1); nothing lower). b=0: V_bar_{a,0} has a unique atom (2,1^{a-2}), so it is
  contractible.
NUMERICAL: (S1) "top homology of V_bar is spanned by the image of H~_d(Pi_bar_n)" is FALSE: cokernel 1 at (5,2) and (5,3), 2 at (6,2);
  true for the other 12 pairs with n <= 8.
Exact failing step: in Lemma 1/2 the attachments contribute E^1 classes in every degree (u with |u|=m adds H~_{m-2}(Z_u) in degree
  m-1). Vanishing below d-1 needs the d^1-complex C_m = ⊕_{|u|=m} H~_{m-2}(Z_u) to be exact for m <= n-4, together with control of the
  coker g_u* and top-1 terms of W_bar(u). I did not prove that exactness. Smallest sufficient statements: (M1) H_j(K)=0 for j <= d-3
  (equivalent to the target over Q); or (M2) Conjecture G together with exactness of C_* at m <= |v|-4, proved jointly by induction on |v|.
b <= 3 (H~_{d-1}=0): not explained. In this framework it says H_{d-2}(K)=0 for b <= 3.
ANS-129 vs ANS-120: my Thm A = ANS-120 Thm 4 ((19)-(21)); Thm B = ANS-120 (7); Prop C = ANS-120 Thm 3 (11) (they index i<j, I index p>q).
  So ANS-129 rediscovered these; nothing in it is new apart from the row-denominator observations (partly corrected by ANS-130: P_4 has degree 7).

## 1. Lemma 1 (attachment lemma, any poset map) — PROVED
Let f: P -> Q be order preserving (finite posets). Let M = P ⊔ Q with the orders of P and Q, and p < q iff f(p) <= q (never q < p);
this is transitive. (a) Delta(M) ≃ Delta(Q): r: M -> Q, r|P=f, r|Q=id is order preserving, and r^{-1}(Q_{<=q}) = f^{-1}(Q_{<=q}) ∪ Q_{<=q}
has the maximum q, hence is contractible. Apply Thm 5.2.1. (b) Fix a linear extension q_1,...,q_N of Q and put M_j = P ∪ {q_1..q_j}. In M_j the elements
comparable with q_j are L_j := f^{-1}(Q_{<=q_j}) ∪ Q_{<q_j} (below it). Nothing lies above it: P-elements are never above
Q-elements, and the larger q_i come later. Hence Delta(M_j) = Delta(M_{j-1}) ∪ (q_j * Delta(L_j)), the two parts meeting in Delta(L_j), and
H_i(M_j, M_{j-1}) ≅ H~_{i-1}(L_j). Applied to f^op (upper version), the pieces are
  Z_u = f^{-1}(V_{>=u}) ∪ V_{>u}, with w < sigma iff w <= f(sigma) (homology does not see the orientation),
attached in order from coarse to fine. Consequences: H~_i(V_bar) = 0 for i <= d-2 holds if H~_i(Z_u) = 0 for all u and all
i <= d-3. This crude criterion is FALSE already at n=7 (fib_4_3: 26 u, fib_5_2: 22, fib_6_1: 14), because Z_u has its top homology in
degree |u|-2 <= d-3 when |u| is small. So cancellation between different u is necessary.

## 2. Lemma 2 (structure of Z_u for a sum map) — PROVED
Let v be a multiset of k vectors, g: Pi_bar_k -> W_bar(v) the block-sum map (blocks of v labelled 1..k), u ∈ W_bar(v), m=|u|.
(i) Upward lifting: if g(tau) <= w then some sigma >= tau has g(sigma) = w (group u's blocks into w and pull back).
(ii) In Z_u, the lifts sigma (g(sigma)=u) are minimal. Their upper link is (sigma,1hat)_Pi ≅ Pi_bar_m, and nothing lies below them.
(iii) A_u ∪ B_u, with A_u = {g > u} and B_u = (u,1hat)_W = W_bar(u), is ≃ B_u: x ↦ g(x) or x is order preserving, and its upper fibres have
the minimum b. Apply Quillen to the opposite posets. Hence Z_u ≃ W_bar(u) ∪ ⋃_sigma Cone(Pi_bar_m), where each cone is attached via the sum
map g_u of u, and H_i(Z_u, A∪B) ≅ ⊕_sigma H~_{i-1}(Pi_bar_m), which is concentrated in degree i = m-2. With dim W_bar(u) = m-3 this gives the
identities in the summary. (Check, (3,2), v={(2,0),(1,0),(0,1)^2}: U contractible, A∪B ≃ B with H1=3, link H1=6, Z: H2=15;
zcheck.py. Indeed 3*6 - 3 = 15.)
Numerically every Z_u for n <= 6 and for (4,3), (6,1) is concentrated in degree m-2, i.e. g_u* is onto and W_bar(u) has no top-1.
At (5,2) three u are not: e.g. u={(2,0),(1,1),(1,0)^2,(0,1)} has H in degrees 2,3, where coker g_u* ≠ 0.

## 3. Prop. 3 (rational reformulation) — PROVED
Y = Delta(Pi_bar)/G is a Delta-complex: a g fixing a chain fixes it pointwise, since ranks are distinct. By transfer,
H~(Y;Q) = H~(Pi_bar;Q)^G, which is concentrated in degree d. The type map phi: Y -> X = Delta(V_bar) sends cells onto cells and is onto on
chains. 0 -> K -> C(Y) -> C(X) -> 0 is exact, and the long exact sequence with H~_i(Y)=0 for i ≠ d gives H~_i(X) ≅ H_{i-1}(K) for
i <= d-1, and H_d(Y) -> H_d(X) -> H_{d-1}(K) -> 0. In particular coker(H_d(Y) -> H_d(X)) = H_{d-1}(K) (dimension 1 at (5,2)).
Prop. 1 follows from Thm 5.3.3 applied with G = S_a x S_b acting trivially on V_bar: taking invariants would give
dim H~_r(V_bar) <= dim H~_r(Pi_bar)^G.

## 4. Tables
(a) Fibre hypotheses (number of v failing / |V_bar|): (2,1) 0,0/2; (3,1) 1,0/5; (2,2) 1,0/7; (4,1) 3,0/10; (3,2) 2,0/14;
(5,1) 6,0/17; (4,2) 7,2/27; (3,3) 10,0/29; (6,1) 14,0/28; (5,2) 14,2/45; (4,3) 25,2/55 (lower, upper). Upper failures:
(4,2) {(2,1),(1,0)^2,(0,1)}: H1=6,H2=3 (req. 1-acyclic); {(2,0),(1,1),(1,0),(0,1)}: H1=6,H2=27.
(4,3) {(2,1),(1,0)^2,(0,1)^2}: H2=18,H3=3; {(2,0),(1,1),(1,0),(0,1)^2}: H2=18,H3=59 (req. 2-acyclic).
(5,2) {(2,1),(1,0)^3,(0,1)}: H2=40,H3=4; {(2,0),(1,1),(1,0)^2,(0,1)}: H2=60,H3=209.
The smallest failing v is at n=6. In every failure v contains a block (2,1) or the pair (2,0),(1,1).
(b) Bottom surjectivity (S1) (orbit-lift top cells / maximal chains of V_bar; beta_d(Y), beta_d(X), rank): (3,2) 27/26 2,2,2;
(4,2) 123/111 3,3,3; (3,3) 152/144 3,3,3; (4,3) 935/822 5,5,5; (5,2) 634/512 3,4,3; (4,4) 7428/6096 8,8,8; (5,3) 6255/4988 7,8,7;
(6,2) 3671/2602 3,5,3; b=1: all 1,1,1.
(c) Upper intervals W_bar(u): see summary; files upper8.txt, upper9.txt, upperint.txt.

## Files (working folder, not published)
fibre.py (fibres and Z pieces; uses the program hm of ANS-127), zcheck.py, s1check.py (orbit chains via canonical forests),
wposet.py, upper_all.py, upper_int.py, vposet.py (b=0), outputs fib_*.txt, s1_78.txt, upper8.txt, upper9.txt, upperint.txt.

---

*Editorial note (added on publication; not part of the report, lines 1–97 unchanged).* **Correction: Conjecture G (lines 37–40) is false for upper intervals** (numerically refuted in ANS-139, not refereed). Counterexamples: v = {(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)}, an upper interval of V_{10,5}, where W_bar(v) has dimension 5 and H~_3 = 30, H~_4 = 11, H~_5 = 1260; and the one-colour λ = (8,7,4,3,3,2,2,1) ⊢ 30, with H~_3 = 6, H~_4 = 176, H~_5 = 1262. The sufficient statement (M2) (line 46), which includes Conjecture G, therefore cannot hold in this form. Concentration for the full interval V_bar_{a,b} is not refuted: all intervals of V_{a,b} with a+b ≤ 10 have homology only in their top two degrees (ANS-139). Lemmas 1–2 and Props. 1, 3 of this report were refereed in ANS-135 (ACCEPT) and are not affected.
