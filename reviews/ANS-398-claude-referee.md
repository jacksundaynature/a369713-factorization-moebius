# Review of ANS-398 (signed fixed-total inversion)

Object: `reviews/ANS-398-codex-signed-fixed-total.md`, sha256
`12f26ea58fa5f144c2cdec1f583913f4f6b65094b1c1594e2b6525b79ba1f080`.
Reviewer: Claude; the author is Codex. My programs were written from the definitions without opening the author's
programs. After they had finished I opened only the output files `coefficients-13.json` and `coefficients-14.json`.

**Verdict: every numbered statement (1)-(21) is CORRECT.** No WRONG item. Three GAPs, all in the prose around the
theorems (items 13-15): one sentence is not proved, one is imprecise, and one hides that a proposed route is circular.

## 1. Judgement table

| # | Claim (lines) | Verdict | Basis |
|---|---|---|---|
| 1 | Fixed total means exact grouping; (1) (20-26) | CORRECT | zero slack; (1) is ANS-396 (17), whose review is `ANS-396-claude-referee.md` |
| 2 | (2), (3), direction and sign (27-43) | CORRECT | proof below; k = 2..8 |
| 3 | (4), (5), "saturated chains do not suffice" (45-60) | CORRECT | Hall's formula; from k = 5 the saturated sum is wrong (-20 against -18) |
| 4 | (6) (62-67) | CORRECT | ANS-120 (8), refereed in ANS-123 |
| 5 | Theorem (8), (9) and "exponential bounds are equivalent" (86-124) | CORRECT | proof below |
| 6 | (10) (126-138) | CORRECT | the same proof with the map i -> (2i,2i) |
| 7 | (11) and the example w((3,3)^3) = 194 (144-166) | CORRECT | unique atom; 194 is the published value (`negative_results.md` Section 12), not recomputed |
| 8 | Two and three blocks (168-178) | CORRECT | proof below; 3158 three-block cores |
| 9 | (12), (13), (14) and line 227 (182-227) | CORRECT | proof below |
| 10 | (15), (16), (17) (229-284) | CORRECT | proof below |
| 11 | (18), d <= (2n)^(2/3), (19) with 4/9 (286-318) | CORRECT | proof below |
| 12 | (20), (21) and line 349 (320-349) | CORRECT | D_t is one of at most N(a,b) summands |
| 13 | "do not admit a simple general product formula" (5) | **GAP** | not proved, not a precise statement |
| 14 | "Its coefficient mass is equivalent ... to the full mass" (3) | **GAP (wording)** | only exponential boundedness is equivalent |
| 15 | "Uniform exponential bounds on both ... would suffice" (351), open statement 1 (451) | **GAP (missing remark)** | true, but the coefficient bound alone already gives the target |
| 16 | Tables of Section 6 (353-396) | CORRECT where recomputed | Section 3; k = 15, 16, 17 and A_t for k = 9, 10 not recomputed |

## 2. Proofs checked by hand (proof, handwritten; the referee's own derivation)

**Items 1, 2.** From g(P) = sum_{Q<=P} w(Q), inversion from below gives w(P) = sum_{Q<=P} g(Q) mu(Q,P). The argument of
mu is (source, endpoint), so at P = T the coefficients are upper Moebius values, and no sign appears. The minus sign of
the recurrence was used when w(P) was moved to the left side of ANS-396 (17).

**Item 5.** *Left inequality.* Merging core blocks gives core blocks, so the interval above a core is the same in C_t and
in V_{a,b}. L is a partial sum of the nonnegative sum M. If there is no core, L = 0.
*Right inequality.* F has determinant 3, so it is injective on N^2, and additive. For nonzero (i,j) both coordinates of
F(i,j) are positive and their sum is 3(i+j) >= 3, so F(i,j) is a core block. The states above F(pi) are obtained by
grouping its blocks. The sum over a group G is F(sum of G). Hence every state above F(pi) is F(rho) for some rho above
pi, and rho is unique because F is injective. So two groupings give the same state above F(pi) exactly when they give the
same state above pi: no accidental coincidence is possible, and none is lost. The same argument for pairs rho <= rho'
shows that the order is the same in both directions. The cores F(pi) are different for different pi, so the sum of
|mu| over them is a partial sum of L(2a+b,a+2b).
*Equivalence.* If L <= C*A^n for all totals, then M(a,b) <= C*(A^3)^(a+b). The converse is the left inequality. On the
diagonal (k,k) maps to (3k,3k), so the diagonal statement (9) is closed under the comparison.

**Item 8.** For three blocks x, y, z the states strictly between are the two-block ones, each with coefficient -1, so
the coefficient is m-1 with m the number of different outcomes. {x+y,z} = {x+z,y} forces y = z, since x+y = y is
impossible. So m = 1, 2, 3 for all equal, exactly two equal, all different.

**Item 9.** Blocks assigned to Au have a sum with no v-part, so they contain no v-block. This gives (12). For (14), the
states above u^N v^N are the multisets of a*u+b*v, and (a,b) -> a*u+b*v is injective and additive, so item 5 applies
with F(a,b) = a*u+b*v. (This is F itself, so (14) is one term of (8).) For line 227: the signed chains through R add up to
mu(P,R)*mu(R,T), which is 0 for N >= 3.

**Item 10.** There are m-1 core types of mass m >= 3. log F(e^-s) = sum_k (1/k) sum_{m>=3} (m-1)e^{-skm}, at most
sum_k (1/k)(sk)^{-2} = zeta(3)/s^2. The minimum of ns+zeta(3)/s^2 is (3/2)*n*s at s = (2*zeta(3)/n)^{1/3}, which equals
3(zeta(3)/4)^{1/3} n^{2/3}. In (17), v = (a/r,b/r) is a core block exactly when r divides gcd(a,b) and (a+b)/r >= 3, and
different r give different cores.

**Item 11.** Every strict chain from P to T is contained in a saturated one, and a saturated chain has r-2 interior
elements. So |mu| <= 2^{r-2} * (number of saturated chains). The first bound is 2^{r-2}*r!(r-1)!/2^{r-1}.
*The count d <= (2n)^(2/3).* The number of core types of mass at most h is h(h-1)/2-1 for an integer h >= 3 and 0 below, so
it is at most h^2/2 for every real h > 0. With h = sqrt(d) at most d/2 of the d types present have mass <= sqrt(d), so at
least d/2 have larger mass. Therefore n >= (d/2)*sqrt(d), that is d <= (2n)^{2/3}. The total n is the same for every
state on the chain, so the bound holds at each step. The merged pair has at most d(d+1)/2 <= d^2 type choices, and the
types determine the outcome. There are r-1 steps, which gives (2n)^{4(r-1)/3}.
*The constant.* Every core block has mass at least 3, so r <= n/3. Then log|mu| <= (n/3)*(4/3)*log(2n) + (n/3)*log 2 =
(4/9)n log n + O(n). The sum over at most exp(O(n^{2/3})) cores does not change this. The first bound in (18) alone would
give 2/3.

### The three gaps

**Item 13 (line 5).** That the coefficients contain nu(N,N) and all scalar upper values is proved. That they therefore
have no "simple general product formula" is an opinion. Suggested text: "In particular, a formula for all inverse
coefficients would contain formulas for nu(a,b) and for all scalar integer-partition upper Moebius values."

**Item 14 (line 3).** (8) compares L at (a,b) with M at (a,b), and M at (a,b) with L at a total three times as large. The
two masses are far apart at the same total: L(3,3) = 2 and M(3,3) = 66. Suggested text: "An exponential bound for its
coefficient mass is equivalent to an exponential bound for the full two-prime A369713 mass."

**Item 15 (lines 351, 451).** By (8), |nu(a,b)| <= M(a,b) <= L(2a+b,a+2b). So an exponential bound on the coefficients
alone proves the target, without any information about the sources g_t. It is at least as strong as the target, and the
converse is not known. Estimating coefficients and sources separately is therefore no reduction of the problem. The text
says "would suffice" and "equivalent to the full two-prime absolute-mass bound", and leaves this consequence unsaid.
Suggested addition after line 351: "By (8), the bound on the coefficients would by itself imply
the exponential bound for nu; this route is therefore not easier than the original problem. A bound for A_t is also at
least as strong as the target, but it is not known to imply a bound for the full mass M."

## 3. Recomputation (computation; own programs, exact integers)

`check.py` computes lower weights on V_(k,k) from the definition, sources from ANS-396 (16) (smaller totals only), and
upper coefficients from the sets of coarsenings. It then compares (1), (2) for every P, (3) and (6).

| k | N | Z | L | A_t | positive, negative part | signed sum = nu(k,k) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 | 1 | 0, -1 | -1 |
| 3 | 2 | 2 | 2 | 3 | 0, -3 | -3 |
| 4 | 5 | 5 | 5 | 8 | 0, -8 | -8 |
| 5 | 11 | 11 | 12 | 22 | 2, -20 | -18 |
| 6 | 25 | 24 | 32 | 72 | 34, -38 | -4 |
| 7 | 55 | 55 | 92 | 532 | 438, -94 | 344 |
| 8 | 120 | 119 | 267 | 4166 | 3708, -458 | 3250 |

All entries agree with Section 6 of ANS-398, including 34 and 38 at (6,6). (1), (2), (6) hold for k = 2..8.
Coefficients only: N, Z, L agree for k = 9, 10, and N, Z, L and the maximum agree for k = 11, 12, 13, 14.

| Further check | Result |
|---|---|
| zeros on the 10 x 10 rectangle, 99 totals | exactly the equal-block cores counted by E(a,b) (`rect.out`) |
| zeros on the diagonal, k = 11..14 | the same |
| (8) at 14 totals from (1,0) to (3,3) | holds; e.g. L, M, L' = 1, 10, 32 at (2,2) and 2, 66, 800 at (3,3) |
| F maps each upper interval onto the upper interval of the image, and keeps mu | yes for every state at these 14 totals (the same routine computes both sides) |
| (10), m = 1..6 | S(m) = 1, 2, 2, 4, 6, 10; holds |
| (14), N = 1..4 | -1, -1, -3, -8 |
| two-block cores; three-block cores (3158); d <= (2n)^(2/3); (18), at 28 totals | 0 failures |
| (16), diagonal k = 2..14 | holds |

Controls:

| Change | k = 5 (true -18) | k = 6 (true -4) | k = 7 (true 344) |
|---|---:|---:|---:|
| an extra minus sign in (3) | 18 | 4 | -344 |
| the largest summand of (3) left out | -14 | -12 | 286 |
| the sign of one coefficient changed | -10 | -20 | 228 |
| saturated chains only in (5) | -20 | -8 | 522 |

Replacing F by the non-injective map (i,j) -> (2i+2j,2i+2j) changes mu at 2 of the 9 states of V_{2,2}, so
the injectivity in the proof of (8) is needed.

For k = 2, 3, 4 the saturated-chain control gives the right value; it separates the two formulas only from k = 5 on.

## 4. Overlap with published results (public commit ffa2c06)

- Scalar dilation and "exponential bounds for T_0, T, B, S are equivalent": `proofs/results_2026-12-06b.md` Section 6
  (ANS-075, refereed in ANS-082). (8) and (10) use the same principle for vectors; line 443 says so.
- |V_{a,b}| <= exp(4(a+b)^{2/3}): `proofs/results_2026-12-06f.md` Section 5 (ANS-110). (16) is of the same form with
  the smaller constant 3(zeta(3)/4)^{1/3} = 2.01, for cores only. ANS-398 does not cite this and should.
- |mu(x,(k))| <= 2^{l-2}(k-1)!/(k-l)! and S(k) <= p(k)2^{k-2}(k-1)!: ANS-071 Section 6 (README, table of results). This
  is the scalar form of (18), (19) and should be cited. (19) does not improve the published type of bound for M: inserted in (8)
  it gives the constant 4/3 in (a+b)log(a+b).
- (6) is ANS-120 (8). The values nu(k,k) are published. ANS-128 has w((3,3)^m).
- Not found there: the inversion (3) on the fixed-total core poset, L and its comparison (8), (14), the tables of Z, L, A_t.
- `negative_results.md`: no conflict. The text does not claim a new negative result.

## 5. Not checked

k = 15, 16, 17 of the coefficient table; A_t for k = 9, 10 and off the diagonal; the author's programs and the counts in
Section 7 (lines 402-418); the external searches of line 445.

Programs of the referee (not published): `check.py`, `check.out`, `rect.py`, `rect.out`.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* Correction by the referee: Section 4 says that (19) “does not improve the published type of bound for M”. This is inaccurate. Inserted in (8), (19) gives the constant 4/3 in the leading term (a+b)log(a+b), while the bound of ANS-071, Section 6, together with ANS-110 gives the constant 2. The form of the bound is the same; the constant is better. See (B.21) in Appendix B of [paper 2](../papers/moebius-order/paper.md). The object of this review is ANS-398 before the changes made on publication. SHA-256 of the report before these changes: `b05b34c15cb28084cdefe6bc0ad7f71b68b044aac3b585a3db4faf3842b94e74`.
