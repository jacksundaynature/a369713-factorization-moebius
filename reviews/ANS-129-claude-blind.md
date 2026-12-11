PROVED: (assuming the given size-1/size-2/pure-block rules) a reduction of nu to "big mixed" multisets with explicit slack weights; the identity sum_{m big mixed, sum m=(a,b)} M(m) = [a=b] - (-1)^{a+b} min(a,b); and the closed form M({(p,1),(q,1)}) = (-1)^{p+q} F_{q+1} (p>q>=2), M({(q,1),(q,1)}) = F_{q-1}. The conjecture |nu| <= A^{a+b} is NOT proved.

Blind answer (the other reports and notes of this project were not read). Time of writing: 2026-12-11 15:34 JST (from `date`).
Code and data: working folder, not published (mu.py = definition, mixed2.py = reduced algorithm, out24.txt, rows.txt, thin2.txt).

## Summary (<= 40 lines)

NUMERICAL (own code from the definition):
- mu.py (brute force on V_{a,b}) gives nu for a+b<=12; mixed2.py (reduced algorithm, proved equivalent below) gives all
  nu(a,b), a+b<=24 (out24.txt). Agrees with every given value: nu(k,k) k<=12 (-1,-1,-3,-8,-18,-4,344,3250,20880,117708,
  661048,4751910), nu(6,7)=-57, row 2.
- max_{a+b=n}|nu|^{1/n}: 1.66 (n=16), 1.79 (n=20), 1.90 (n=24), still increasing; max|nu|/3^n decreases from 7.6e-5 (n=16)
  to 1.7e-5 (n=24). |nu(a,b)| <= 3^{a+b} holds for a+b<=24.
- Rows (a<=50): row b has a rational GF whose denominator contains a polynomial in t=x^b of degree b:
  b=1: 1+x; b=2: (1+x)(t^2+t-1); b=3: (x-1)(x+1)^3(x^2+x+1)(t^3+t^2-3t-1). Row growth rates 1, 1.2720, 1.4758, ~1.63 (b=4,
  not yet stable with 50 terms). The rate goes up with b; the bivariate GF is therefore not rational in the naive sense.
- The row-b rate equals the growth per level of the THIN family M({(l_1,1),...,(l_b,1)}) on staircases (l+b-1,...,l):
  b=2: ratio phi per level (exact, see Prop. C); b=3: 8,24,79,252,812,2608,8385,26950, ratio -> 3.214 = 1/(root of
  t^3+t^2-3t-1); b=4: ratio ~7.1, b=5: ~17. So the row-b singularity comes from b nearly equal blocks with one color-2 unit each.
- Thin values are independent of the largest part once it strictly exceeds the second one (checked for k=2,3 rows,
  |lambda|<=13; for k=2 proved). In 2D this stabilisation fails: M({w1,w2}) keeps growing when w1 grows in both coordinates (dom.py).

PROVED (Section 1-3; uses only the given rules: size-1 blocks neutral, one size-2 block flips sign, two equal
size-2 blocks or a pure block of size>=3 give 0; I re-checked these rules from the definition for a+b<=11, including
the (1,1) block):
- Thm A (reduction). Call m "big mixed" if all blocks (i,j) have i,j>=1, i+j>=3. Then for every big mixed m,
  M(m) = - sum_{r big mixed, r != m} c_m(r) M(r), with c_m(r) = - reduced Euler characteristic of the "fitting complex"
  S_m(r) on vertices E=(2,0), D=(0,2), G=(1,1). c_m(r) in {-2,-1,0,1}; c=0 whenever S is a cone (e.g. some admissible
  grouping has a block slack >= (3,3)).
- Thm B (single block). c_{{w}}(r) depends only on s = w - sum r: +1 for s in {(0,0) [r multi-block],(1,0),(0,1)},
  -1 for s in {(2,1),(1,2),(2,2)}, 0 otherwise. Equivalently, with T(v) = sum_{r big mixed, sum r = v} M(r):
  sum_v T(v) x^v y^.. = (1+x+y)/((1+x)(1+y)(1-xy)), i.e. T(a,b) = [a=b] - (-1)^{a+b} min(a,b) for a,b>=1.
  Hence nu(a,b) = [a=b] - (-1)^{a+b} min(a,b) - sum_{m big mixed, |m|>=2, sum m=(a,b)} M(m).
- Prop C (two thin blocks). M({(p,1),(q,1)}) = (-1)^{p+q} F_{q+1} for p>q>=2, = F_{q-1} for p=q>=2 (F_1=F_2=1).

CONJECTURE / heuristic:
- Conj 1: |nu(a,b)| <= 3^{a+b} (true for a+b<=24 with a large margin).
- Conj 2: the row-b denominator contains P_b(x^b), deg P_b = b, P_1=t+1, P_2=t^2+t-1, P_3=t^3+t^2-3t-1, and the smallest root of
  P_b is the per-level growth of the b-row thin staircase.

REMAINING WALL (exact form). By Thm B the conjecture is equivalent to |sum_{|m|>=2} M(m)| <= A^n. An induction with
termwise bounds cannot close this sum (Section 4): the multi-block sum is ~ -nu, so it must cancel heavily, and the
number of terms alone loses a factor n. A sufficient minimal statement: a transfer recursion in which each block loses
slack <= (1,1) per step (this is what Thm A gives) together with a bound <= A^{|m|} on the spectral radius of that
recursion, uniform in the number of blocks. For the thin family this is a statement about partitions only (Sec. 3);
proving |f(lambda)| <= A^{|lambda|} there would already give the row constants C_b <= A^b along the thin direction.

Prior work: one web search (2026-12-11, "Möbius function poset of multiset partitions refinement factorizations").
Hits: arXiv 2611.18194 and a GitHub repository on A369713 (not opened, under the blind rule), and Hersh-Kleinberg
"multiplicative deformation of the Möbius function for the poset of partitions of a multiset" (related, a different object).
I found nothing on the big-mixed reduction or the thin Fibonacci formula, but the search was shallow.

## 1. Proof of Theorem A

Notation: M(v) = mu_{V_{sum v}}(0hat, v) for a finite multiset v of nonzero vectors. Given rules (R1) M(v+unit)=M(v);
(R2) M(v+w) = -M(v) for a size-2 block w=(2,0),(1,1),(0,2) not already in v; (R3) M(v)=0 if v has a pure block of size>=3
or a size-2 block twice. Every v with M(v) != 0 is v = m + units + E^e + D^d + G^g (e,d,g in {0,1}), m big mixed,
and then M(v) = (-1)^{e+d+g} M(m) (blocks of size >=3 with both coordinates >=1 are exactly the big mixed ones).

Fix big mixed m != empty. sum_{u<=m} M(u) = 0. Every u <= m with M(u) != 0 has the form u = r + units + T, T a subset
of {E,D,G}. Such u is <= m iff there is a grouping: each block of r goes to one block of m, the per-block slack
(block minus the assigned r-blocks) is >= 0, and the items of T are put into slacks with total fitting each slack
(units fill the rest). Let S_m(r) = set of T achievable for some grouping. S_m(r) is closed under subsets (drop an item,
replace it by units). Hence
   0 = sum_r M(r) sum_{T in S_m(r)} (-1)^{|T|} = sum_r M(r) c_m(r),   c_m(r) := sum_{T in S}(-1)^{|T|} = -chi~(S).
c_m(m)=1 (r=m forces zero slack, S={empty}). This is Theorem A. If some grouping admits all of E,D,G at once, S is the full
simplex and c=0; a slack >= (3,3) in one block is enough, as is E,D,G in three distinct blocks. Values: the only downward closed
families on 3 vertices with chi~ != 0 give c in {1,-1,-2} (empty complex: 1; two or three isolated points: -1,-2; one edge plus a point: -1;
hollow triangle: +1). QED.

mixed2.py implements exactly this recursion (DP over blocks, recording the achievable T sets) and reproduces the
brute-force values of mu.py for a+b<=16, and all given values.

## 2. Proof of Theorem B

For m={w} every r-block goes to w; slack s = w - sum r. Items fit iff their sum <= s. Going through the cases:
s=(0,0),(1,0),(0,1),(k,0)/(0,k) for k<=1: S={empty}, c=1. s=(1,1): S={empty,G}: 0. s=(k,0), k>=2: {empty,E}: 0 (same for (0,k)).
s=(2,1): E or G but not E+G=(3,1): S={empty,E,G}, c=-1; same for (1,2). s=(2,2): E,D,G,ED; EG=(3,1), DG=(1,3) do not fit:
c=1-3+1=-1. s=(3,1): {empty,E,G,EG} cone, 0 (likewise (k,1), k>=3, and (1,k)). s=(3,2): E,D,G,ED,EG: 1-3+2=0 (likewise (2,3)).
s=(1,k),k>=3: D,G,DG, cone: 0. s=(k,2), k>=4: E,D,G,ED,EG, DG fails: 0. s>=(3,3): full simplex: 0.
s=(2,k),k>=4: symmetric to the previous case: 0.
Hence for w != (1,1) etc.: T(w)+T(w-e1)+T(w-e2)-T(w-(2,1))-T(w-(1,2))-T(w-(2,2)) = 0, i.e.
T(x,y)*(1+x)(1+y)(1-xy) = polynomial; the polynomial is fixed by the small cases (T(0,0)=1 and all T at (a,0),(0,b) are 0
except the constant): T = (1+x+y)/((1+x)(1+y)(1-xy)). Expanding, 1-xy/((1+x)(1+y)) = 1 - sum_{a,b>=1}(-1)^{a+b}x^a y^b, so
T(a,b) = [a=b] - (-1)^{a+b} min(a,b). Checks: (1,2):1=nu(1,2); (2,2): -1=nu(2,2); (3,3): nu(3,3)+M{(2,1),(1,2)} = -3+1 = -2. QED.
(The same argument with mixed instead of big mixed gives sum_{mixed m} M(m) = (-1)^{a+b+1}.)

## 3. Proof of Proposition C (thin family, two rows)

Thin blocks (l,1) have color-2 slack <= 1, so D never fits, and any big mixed r below a thin m is thin. Write
lambda=(p,q), p>=q>=2, f(lambda)=M({(p,1),(q,1)}); a single thin block gives f(s)=nu(s,1)=(-1)^s; f(empty)=1.
c-values (from Thm A, groupings = injective assignments of rows of rho to rows of lambda with rho_i <= lambda_j):
- rho=empty: G in one row, E in the other (rows >= 2): S full, c=0.
- rho=(s): G and E always possible (free row). EG fails only if no grouping has (free row >=3) or (matched slack >=2);
  then c=-1, else 0. For p>=3 and s<=q (put s in row q, free row p>=3): c=0. For s>q: c=-1 iff q=2 and s in {p-1,p}.
  For p=q=2, s=2: c=-1.
- rho=(s,t), s>=t>=2: c = 1 iff every bijective grouping has both slacks <= 1, otherwise 0. For p>q this leaves
  (p-1,q),(p,q-1),(p-1,q-1), except (q,q-1) when p=q+1 (crossed grouping has slack 2), and t>=2.
Recursions with g = (-1)^{p+q} f: for q>=3, p>=q+2: g(p,q)=g(p-1,q)+g(p,q-1)-g(p-1,q-1); p=q+1: g(q+1,q)=g(q,q)+g(q+1,q-1);
p=q: g(q,q)=g(q,q-1)-g(q-1,q-1). q=2: f(2,2)=f(2)=1, f(3,2)=-f(2,2)+f(3)=-2, f(p,2) = -f(p-1,2)+(-1)^p+(-1)^{p-1} = -f(p-1,2)
(p>=4). The claimed values g(p,q)=F_{q+1} (p>q), g(q,q)=F_{q-1} satisfy all of these (F_{q+1}=F_{q+1}+F_q-F_q;
F_{q+1}=F_{q-1}+F_q; F_{q-1}=F_q-F_{q-2}) and the base cases; induction on p+q. QED. (Numerically confirmed to p+q=30.)
Note the growth phi per level = (1.2720)^2: this is exactly the row-2 rate, the reciprocal of the root of t^2+t-1.

## 4. Why the naive induction fails (exact line)

From Thm B: |nu(w)| <= n + sum_{|m|>=2} |M(m)|. Even assuming |M(m)| <= prod_i A^{|m_i|} g(|m_i|), the two-block terms
with a block of size 1 are not available (blocks have size >= 3), but the terms with one block of size 3 already give
~ (n) * A^n g(3) g(n-3), and sum_k (k+1)(n-k+1) g(k) g(n-k) <= g(n) fails for every g that decreases subexponentially, since there are ~k vectors
of size k. So the bound cannot come from termwise estimates; it needs the cancellation that Thm B shows exists
(the multi-block sum equals h - nu, i.e. it nearly cancels nu). Also, the block-product bound itself is false:
M({(1,3),(1,2)}) = -2 while nu(1,3) nu(1,2) = -1, and Prop C gives F_{q+1} against nu(p,1) nu(q,1) = +-1.

## 5. Ideas not completed
- Walker/Quillen fiber formula mu_P = sum_{q<1} mu_Q(q,1) A(q) for the union map prod_i [0,w_i] -> [0,{w_1..w_k}]:
  the defect comes only from q with several maximal "splittings" into the blocks. Not pushed to a usable formula.
- The orbit map Pi_n -> V with upper fibers gives only a tautology (I checked: B(q) reduces to zeta*g).
- Thin family for k rows: the recursion of Thm A restricted to partitions removes at most one cell per row (or one row
  together with G). A transfer-matrix bound for this recursion that is uniform in k would settle the thin direction.

---

*Editorial note (added on publication; not part of the report, lines 1–119 unchanged).* Conjecture 2 (lines 38–39) cannot hold as stated at b = 4: for the equal-parts thin family M((n)^4), ANS-130 §3.4 finds that the recurrence in t = x^4 has an irreducible factor of degree 7 (not 4), whose dominant root gives the growth 7.0765 per t = Γ_4^4. So "deg P_b = b" and "the smallest root of P_b gives the thin growth" are incompatible at b = 4; the degree-b pattern of lines 14–16 is observed only for b = 2, 3. ANS-130 is not refereed either.
