# Conjectures and their current status

Notation: c_ν(m) := μ(ν ∪ 1^m, (|ν| + m)) for a core ν (all parts ≥ 2); 2^ℓ is the core of ℓ twos.

## 1. Peak rule (exact on 80 shapes)

Let w = 6^i 5^j 4^k, a = i + j + k, and P_w(z) = Σ_b μ_𝒩(3^b 2^{a−b}, w) z^b. Take one letter X per even bin, one
Y per 6 and one F per 5, and keep the words whose height (X: +1, Y: −1, F: 0) never goes below 0. Then

    P_w(z) = Σ_{words} (−y)^{#F} · y^{#peaks},   y = 1 − z,

where a peak is an X followed immediately by Y or by the end of the word. Verified with exact equality (sign
included) on all 80 shapes with a ≤ 6 (`compute/peakrule.py` against `data/rows_all.txt` from
`compute/nrowt.c`). At z = 0 this is the balanced-6 theorem (`proofs/basic.md` §4), which is proved; the general
statement is not.

## 2. (M) Majorisation by the 2-core with the same number of parts

    (M)   |c_ν(k − |ν|)| ≤ A_ν · max_{k′ ∈ [k−3, k]} |c_{2^ℓ}(k′ − 2ℓ)|,   ℓ = ℓ(ν),   with A_ν ≤ e^{c|ν|}.

Tested: every core with |ν| ≤ 12 at k = 30 and 40 (`data/coredata_12_40.json`), A_ν ≤ 4.1 and
log A_ν / |ν| ≤ 0.136; and the larger cores 5³3², 4⁴, 65432, 3⁶, 3²2⁴, 3·2⁵, 3³2³, 3²2⁵, 3³2⁴ up to k = 44–46
(`compute/stressM.sh`, `data/cM_*.txt`), largest A about 5 (for 3²2^{ℓ−2}), log A / |ν| ≤ 0.14.

## 3. (U2) Uniform bound for the 2-cores

    (U2)   |c_{2^a}(m)| ≤ A^a B^m.

Holds on all exact data with 2a + m ≤ 54 (`data/f_2a1b.tsv`) for (A, B) = (4, 1.961) and (2, 3.268). With A = 1 no B ≤ 27 works.

**Still open uniformly in a.** The fixed-exception theorem gives
|c_{2^a}(m)| ≤ [a(a+1)]^{a+m−1} for each a ≥ 1, and a bound A_a(c)c^m for
every c > 1/(2^{1/a}−1), but these constants are not uniform in a.
The case a = 2 is explicit and satisfies |c_{2²}(m)| ≤ 5φ^{m/2}, φ = (1+√5)/2.
A mass bound C_2^{|x|} for every no-ones partition with at most two distinct sizes would imply
(U2) with A=C_2⁴ and B=C_2², by μ(2^a,1^m)=μ(4^a,2^m).
A further fixed-length bound is |c_{2^a}(m)| ≤ D*_a(5.22)^m for a ≥ 1, with explicit D*_a;
the asymptotic rate in m is at most C*=inf_{x>1}(1+1/(x−1)+x²), independently of fixed a.
ANS-098 now improves the fixed-a repeated-minimum rate to at most 3 (indeed Γ_a≤3^{1−1/a})
and proves rationality of this series, but still does not control amplitudes exponentially in a.
The relevant core is 2^a over repeated ones. See `proofs/results_2026-12-06e.md` §§1–3;
ANS-101 separately refereed these claims. Earlier bounds remain in
`proofs/results_2026-12-06b.md` §§4, 6, 18–19 and `proofs/results_2026-12-06c.md` §4.

(M) with A_ν ≤ e^{c|ν|} together with (U2) (with A, B ≥ 1) implies S(k) ≤ (2e^c max(√A, B))^k (proved:
`reviews/ANS-073-codex-walk-bound.md` §5, refereed in `reviews/ANS-074-claude-referee.md`).

## 4. (W1), (W2): the walk sums of the assembly lemma

W(ν, y) is the signed unit-bump walk sum of `proofs/upper_bounds.md` §9 (it does not involve μ). With
h = |y| − |ν| and d(ν) the number of distinct part sizes of ν:

- (W1) |W(ν, y)| ≤ 2^h. Tested for ν = (3,2), (4,3,2), 2^4, 2^8, (3,3,2,2), (5,4,3,2) and others, k ≤ 30 (2^4 to
  k = 44, 2^8 to k = 36); the observed growth rates in h are 1.27–1.62 (`compute/fc/wsum.py`, `wsum2.py`, `wmax.py`).
- (W2) Σ_y |W(ν, y)| C^{−h} ≤ c^{d(ν)} for C ≥ 2.5. **Proved for every C > 5.2193** (c = 14 at C = 6,
  c = 14151 for C ≥ 5.22): `proofs/walk_bound.md`. Open for 2.5 ≤ C ≤ 5.2193. At k = 34 and C = 5.22 the sum is
  1.24 for ν = 2^ℓ and 3^ℓ (ℓ ≤ 8) and about 1.238^ℓ for staircases; at k ≤ 36 the largest sum at C = 2.5 is
  24.4 (ν = (7,6,5,4,3,2)).

(W2) alone does not prove S(k) ≤ C^k. The reduction is now sharper: a uniform exponential bound on
terminal values alone, even only those without ones, is necessary and sufficient. If T_0(n) is their
maximum absolute top value, then B_k ≤ S(k) ≤ p(k)T_0(2k) for k ≥ 3; T_0(n) ≤ D^n implies
S(k) ≤ (2D²)^k. This dilation argument does not need (W2).
The merge-correction system is exact, but its equal-mass part is the strict coarsening zeta matrix;
any mass/slack-only absolute row norm is at least p(a)−1 on the core 2^a. Thus that strict-contraction
strategy fails. See `proofs/results_2026-12-06b.md` §§6–7.

## 5. Dominant-part formula — settled by a paper proof

If x=(v,u_1,…,u_r), all parts positive, and v > Σ_i u_i, then
μ(x,(|x|)) = (−1)^r r!/Π_s m_s!, where m_s counts occurrences among the u_i.
This is a special case of the separating-part formula in `reviews/ANS-073-codex-walk-bound.md` §4.1,
refereed in `reviews/ANS-074-claude-referee.md` §3. It is not merely a numerical conjecture.

## 6. Terminal ordering bound — refuted; exponential-loss replacement open

Write ord(x)=ℓ(x)!/Π_v m_v(x)!. The candidate
|μ(x)| ≤ ord(x)/(m_1(x)+1), for m_1(x) ≤ 1, is false:
|μ(3²,2^{22})|=287>276=ord(3²,2^{22}).
Also μ(1,3,2^{17})=176>171=ord(1,3,2^{17})/2, and
|μ(1,3,2^{22})|=608>552=ord(1,3,2^{22}).
The family (r²,s^m), for fixed distinct r,s ≥ 2, has exponential Möbius growth but a quadratic
ordering count, so no fixed multiplicative constant repairs this candidate.

**Open sufficient replacement:** there is an absolute L ≥ 1 such that
|μ(z)| ≤ L^{ℓ(z)}ord(z) for every nonempty partition z without ones.
The refereed implication is T_0(n) ≤ (φ√L)^n. ANS-091 gives the sharper conditional
majorant T_0(n) ≤ R^n and S(k) ≤ (2R²)^k, R=(1+√(1+4L))/2, by weighted compositions;
this refinement is a paper proof (Codex; refereed by Codex, separate run (ANS-095)). The ordering premise remains open.
A second open sufficient bound is |μ(z)| ≤ Catalan_{ℓ(z)−1}ord(z) for every nonempty partition.
Its implication |μ(z)| ≤ 5^{|z|−1}, and hence D=5, has been separately refereed by Codex;
the proposed chain matching that would prove the bound has not been constructed.
See `proofs/results_2026-12-06b.md` §§5, 22 and `proofs/results_2026-12-06c.md` §§13, 18.

## 7. Two repeated sizes — all fixed rows rational, regional bounds proved, balanced case open

For positive r ≠ s and a,b ≥ 1, with h=min(a,b), the paper proof gives
|μ(r^a,s^b)| ≤ [h(h+1)]^{a+b−1}.
More generally, at most J exceptional parts plus one repeated size gives
|μ(z)| ≤ [J(J+1)]^{ℓ(z)−1}, uniformly in the numerical sizes.
With j normalized exceptions, every c > 1/(2^{1/j}−1) gives an effective
size-independent bound A_j(c)c^m in the repeated multiplicity m.
For two exceptions the stronger bound is 5φ^{m/2}, with explicit rational and Fibonacci formulas.
For m(a,b)=μ(2^a,3^b), ANS-093 now proves m(a,3)=m(3,a) and the explicit rational formula
P_3(x)/Q_3(x) of reduced denominator degree 15. Its limsup rate is ρ^{−1/3}=1.4758074282...,
where ρ is the smallest positive root of 1−3z−z²+z³, and |m(a,3)|≤(4480/311)2^a<15·2^a.
The three-exception gap formulas share a common denominator before reduction.
Status: paper proof (Codex; refereed by Codex, separate run (ANS-097)).
ANS-081 did not prove rationality for every fixed row; ANS-098 now does, using a finite size-coordinate
transfer and polyhedral decomposition. For every r<s and fixed b≥1 the forward series is rational,
with coefficient bound D_b(R)R^a for every R>3 and limiting rate at most 3. Its mixed three-core formula
resolves the four-core obstruction described in the earlier inventory. These claims were refereed in ANS-101.
The exact fourth-row degrees 103/108, rate 1.631004417671781..., and eventual sign theorem retain a separate
qualification: ANS-101 did not independently reproduce the degree-108 certificate establishing the identity.
The fifth row has an explicit transfer expression and nonminimal scalar recurrence; its reduced denominator
and exact rate remain uncomputed (the proved rate upper bound is 1.75328751).
ANS-102, refereed in ANS-105, gives a reverse transfer for r<s with r∤s and the regional estimate
|μ(r^a,s^b)|≤40^{a+b} when min(a,b)²≤max(a,b). For divisible sizes only b²≤a is covered here.
The balanced region a≈b remains open. General transposition symmetry is false, despite m(a,3)=m(3,a).
A common analytic disk now exists, but exponential amplitude control is still missing: equivalently,
Σ_a|m(a,b)|R^(−a)≤A^b for some fixed R>3,A≥1 and all b≥1. Pole radii alone do not suffice,
as shown by b!x^b/(1−x). See `proofs/results_2026-12-06e.md` §§1–9 and the linked referee reports.

The exact identity Σ_{t=0}^{min(a,b)} μ(r^{a−t},s^{b−t},(r+s)^t)=0 holds, but introduces a third size.
The separately refereed residue normalization for coprime p,q ≥ 2 gives
Σ_λ μ(λ)x^{R(λ)}y^{S(λ)}w^{T(λ)}=x+y+w−x^q−y^p over positive semigroup-part partitions.
These are signed fiber sums, not individual values. ANS-091 gives an explicit infinite kernel
preserving every such two-generator identity, every base-b identity, every two-size cancellation,
and the known at-most-two-exception and pointed residue subclasses, while changing each
μ(2^a,3^b), a,b ≥ 3, independently. Status: paper proof (Codex; refereed by Codex, separate run (ANS-095)).
Thus those identities alone cannot establish an absolute C with |μ(2^a,3^b)| ≤ C^{a+b}.
The perturbed arrays need not satisfy the full Möbius recurrence; the growth conjecture remains open.
ANS-106 extends the obstruction to its partition-indexed rescaling identities through each target mass,
even fixing all smaller-mass values: every target (2^a,3^b) with a,b≥3 remains mutable.
Status: paper proof (Codex; refereed by Codex, separate run (ANS-109)). The gcd-one example at ANS-106
lines 201–205 requires b≥2; the main claims are correct. Positive-degree terms preserve mass;
mixed cores create strict-merge and upper-set intersection corrections. The sufficient mixed-core norm
estimate B_b^(2,3)(4)≤3^b remains conjectural; the review establishes no infinite bound for that premise.
See `proofs/results_2026-12-06e.md` §§11–13 and `proofs/results_2026-12-06f.md` §2.
Joint floor statistics recover partitions, but the separate identities do not determine their joint
signed sums. The multi-generator extension covers the stated coprime-complement semigroups only;
these additional results from ANS-091 are also refereed by Codex, separate run (ANS-095).
See `proofs/results_2026-12-06c.md` §§10–11, 14–16.
The pointed residue subclasses have rational series proportional to (1+x+y)^{−j}, under the precise
nondivisibility and nonoverlap hypotheses in `proofs/results_2026-12-06b.md` §20.
Rationality, algebraicity, and D-finiteness of the unrestricted (2^a,3^b) series remain open.
The new exact table `data/m23_table.tsv` contains all 384 nonempty pairs of mass at most 65;
ANS-097 independently recomputed only the subrange through mass 50. The table is not symmetric:
m(5,8)=50≠47=m(8,5); the expected rank sign fails at m(6,7)=−57. Both witnesses were reproduced.
Author-reported ranks using 955 coefficients now exclude rational numerator and denominator of
bidegree at most (10,10), and the bounded algebraic and differential classes listed in
`proofs/results_2026-12-06d.md` §8. These rank computations were not independently reproduced
by the referee. Rows b=4,5,6 exclude numerator and denominator degrees both at most 59,24,17,
respectively, on their computed ranges. These finite low-degree exclusions coexist with the now proved
fixed-row rationality; they do not exclude higher-degree row formulas. Unrestricted bivariate rationality,
algebraicity, and D-finiteness remain open. New exact CSVs extend row four through a=270, row five through
a=110, and the diagonal through 20; independent ANS-101 value checks reach only a=24, a=22, and k=12,
respectively. The finite value m(20,20)=302011977998222 is not an asymptotic estimate.
See `data/README.md` and `proofs/results_2026-12-06e.md` §14.
See `proofs/results_2026-12-06b.md` §§3–4, 15–20, 23.

## 8. General integers — bounded exponents settled, unbounded exponents open

For n > 1 and K=Ω(n), a(n) ≤ K!(K−1)!.
If every prime exponent is at most a fixed E ≥ 1, an elementary consequence is
a(n) ≤ C_E n²/K, with an explicit effective C_E; for E=2 one may take C_2=1.
This does not provide a bound uniform as E tends to infinity.
The elementary factorial bound and the restricted official theorem a(n)≤n² for positive n with every
prime exponent ≤2 are machine-checked in `lean/A369713.lean`, including n=1. The enlarged file also proves
`main_simple_prime_factor` with c=2 whenever some prime has exponent exactly one, with no bound on the
other exponents (Mirzavaziri–Yaqubi's simple-prime case), and `main_bounded_exponents_explicit` with
c=2(E+1) for every fixed E. It proves a(qp^k)=2^k for distinct primes p,q and k≥0.
The missing unrestricted statement requires a single c independent of all exponents on powerful n>1,
where every prime divisor has exponent at least two, as the maximum exponent grows across this class.
Every fixed cap is covered; ∀E ∃c_E does not imply ∃c ∀n. The stronger paper bound n²/Ω(n) is not
asserted as the Lean exponent-≤2 theorem's statement. See `lean/README.md` for exact declarations and
verification provenance. General two-size cancellation, both Fibonacci formulas, the unconditional
embedding a(n)≤S(τ(n)−1), and the walk involution and fixed-walk count are now formalized.
Terminal truncation and the R-weighted extension are not formalized, hence neither is (W2) itself.

The proposed scale is a(n) ≤ C^K H(n), with an absolute C and H the ordered-factorization count.
It is equivalent, after changing the constant, to a(n) ≤ D^K K!/Π_i e_i!.
The directional assembly and walk theorem retain the weight-six constant 14 without a dimension factor.
For ω(n) ≥ 2, the remaining polynomial problem is equivalent to a uniform bound
min_i B_{e,i} ≤ n^b, where B_{e,i} is the maximum over the union of directional correction
and terminal-value sets. An empty correction set contributes no element to this maximum.

The color-transfer bound a(n) ≤ (K!/Π_i e_i!)S(K) remains conjectural.
The product version a(n) ≤ D^K(K!/Π_i e_i!)Π_iS(e_i) also remains conjectural;
D=1 is false for five distinct primes, where 150 > 120.
For p ∤ m, fixed m>1 with a simple prime factor has a rational whole-column series a(p^a m)
and rate exactly 2. For arbitrary fixed m, only the bottom and bounded core-length sectors are
unconditionally controlled by the new theorem. The whole-column exponential question is equivalent
to T_β(a) ≤ L_β D_β^a for the maximum over factorizations without singleton p; no separate merge
estimate is needed. The p^a q² case remains open for arbitrary pure-part partitions (assertion T2).
The scalar hypothesis S(k) ≤ C^k would imply a(p^a m) ≤ (p^a m)^{τ(m)log₂ C} by mixed radix.
For both prime exponents unbounded, the scalar hypothesis still needs an additional transfer such
as CT2. Globally, (CT) plus the scalar bound implies a(n) ≤ n^{2+log₂ C}; the conjectural weighted
terminal bound (WVT) separately implies a(n) ≤ n^{2+2log₂ D}. These conditional implications,
the fixed-core theorem, and the fixed-column equivalence were separately refereed by Codex.
An unweighted dimension-independent terminal bound is false by the factorial family {2u_1,…,2u_r}.
See `proofs/results_2026-12-06b.md` §§1, 9–14 and `proofs/results_2026-12-06c.md` §§2–9.

## 9. Distinct-size constants and the remaining mass bound

ANS-110's block-sum approach gives μ_P=ν+Σ_q e_q μ_P(q,top) and
B_F(P̄)≤B_F(V̄)+Σ_q B_F(X_q)B_F((q,top)). Vertex counts are ≤exp(4(a+b)^(2/3))
for two coordinates and exp(o(n)) uniformly for no-ones scalar starting partitions.
Status: paper proofs, refereed by Codex in ANS-114, with q>bottom required for singleton-fibre
contractibility and z≠(n) for μ=−Φ(−1). The mass-40 sweep, first defects at mass 31, and reduced
Morse minima 10 at (4,4) and 15 at (5,4) were independently reproduced; the 328-trial pivot sweep was not.

ANS-115, refereed in ANS-118, proves unit cancellation, reduction of defects to cores without 2 or 3,
and contractibility for q>bottom if a≤3 or b≤2, hence m(a,b)=ν(a,b) on those strips.
With K(a,b)=Σ_(bottom<q<top)|e_q μ_P(q,top)|, the two uniform estimates
|ν(a,b)|≤A^(a+b) and K(a,b)≤B^(a+b) would imply an exponential bound on m(a,b).
Both remain conjectural. The first is also necessary for official main at fixed distinct primes p,q:
|ν(a,b)|≤a(p^a q^b)≤(max(p,q)^c)^(a+b), taking c≥0.
ANS-120, refereed in ANS-123 (no error found), proves an exact recurrence for ν over mixed cores
and the b=2 strip formula. Exact data through ν(20,20) (ANS-122; k=18–20 by one algorithm only)
force A≥|ν(20,20)|^(1/40)=2.2149…; the finite observation |ν(a,b)|≤2^(a+b) fails from a+b=27.
The data are consistent with exponential growth of about 2.8 per unit of a+b, but do not exclude
slowly superexponential growth. Each fixed row has limsup_a |ν(a,b)|^(1/a)≤3 (paper proof, ANS-119
draft refereed in ANS-125); Γ_b≤3^(1−1/b) is proved in the completed ANS-119 and refereed by Codex in a separate
session (ANS-167, ACCEPT; the same model as the author; `proofs/results_2026-12-12g.md` §5). By symmetry a uniform row amplitude
bound is equivalent to the source bound; positive majorants fail numerically, and the signed
statements (P1), (P3) of ANS-125 remain conjectural.
See `proofs/results_2026-12-11a.md` and `proofs/results_2026-12-11b.md`.
Not refereed (ANS-127, ANS-128, ANS-129; `proofs/results_2026-12-11c.md`): in 34 computed pairs the reduced
homology of the open interval of V_(a,b) lies only in dimensions a+b−3 and a+b−4, so an exponential bound on
those two Betti numbers would suffice if this persists (conjecture beyond the computed range); the diagonal
sign change is conjectured to be the lower Betti number overtaking the top one. **Correction (2026-12-12):** the concentration conjecture is refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed), first at (8,6) with
H̃_(d−2) ≠ 0; it holds there for two colours with a+b≤13 and for (7,7), (9,5), (10,4). The overtaking description is limited to a+b≤13; from (8,6) on three or more
dimensions contribute. (P1) is the target at one
inverse level (L3 of ANS-128). (Correction 2026-12-12: (P1) implies the target; the converse needs the target for all upper intervals with b tags (constant (1+1/Γ)B), not only for ν (ANS-147, not refereed).) The blind report ANS-129 conjectures |ν(a,b)|≤3^(a+b), true for a+b≤24.
Not refereed (addendum to ANS-127, ANS-130, ANS-132, ANS-133; `proofs/results_2026-12-11d.md`): the concentration
was also found in all dimensions at (8,4), (7,5), (6,6), with ν(6,6)=71−75; overtaking (ratio 1.43 at (7,6), from χ)
is numerically observed, unproved. Δ(S̄)≃Δ(V̄) is proved for all a,b. Conjecture G (ANS-132): H̃_i(W̄(v))=0 for
i<|v|−4, checked on 708 upper intervals (a+b≤9) and 2,804 one-colour multisets (n≤22).
**Correction (2026-12-11):** Conjecture G is false for upper intervals (numerically refuted in ANS-139, not refereed: counterexamples W̄(v) for v={(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} in V_(10,5), H̃_3=30 in dimension 5, and the one-colour W̄(8,7,4,3,3,2,2,1), H̃_3=6; concentration for the full V̄_(a,b) is not refuted by ANS-139 and holds for all intervals with a+b≤10; it is refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed) at (8,6)).
Top-two concentration for V̄_(a,b) itself remains a conjecture (all dimensions computed for 37 pairs; every interval
with a+b≤10), but no induction over upper intervals can prove it (ANS-139; `proofs/results_2026-12-11f.md`). **Correction (2026-12-12): refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed)** at (8,6); it holds there for two colours with a+b≤13 and for (7,7), (9,5), (10,4) (`proofs/results_2026-12-12b.md`). ANS-129's "deg P_b=b"
fails at b=4 (degree 7, ANS-130). ANS-135 (not refereed) shows that the product bound for two-block lower
intervals fails and that the remaining sufficient statement is essentially as hard as the target.
The specific 59,962 matching polynomial was not independently reproduced by ANS-118;
a different valid 132,136 polynomial independently establishes bad pivot choices at (5,5).

ANS-116, refereed in ANS-117, proves non-Cohen–Macaulayness and no ordinary shelling for a,b≥5,
and superexponential raw saturated-chain counts. These do not disprove exponential Möbius bounds.
Achieving Φ(1)≤D^n by good matching choices remains conjectural; singleton intervals are treated
separately. Two-coordinate estimates alone do not control all higher-dimensional sources and links.
See `proofs/results_2026-12-07a.md`; no new uniform exponential bound is established.

A per-part bound A C_d^{ℓ(z)} for all no-ones partitions with d distinct sizes requires C_d ≥ d−1,
even if A depends on the fixed size set. A bound with C_d bounded independently of d is refuted.
The family (3,2^m,4^m,…,(2d−2)^m) proves this and forces D ≥ 4^{1/5} in any bound T_0(n) ≤ D^n.
ANS-091 strengthens the necessary base to D ≥ √2: the pointed family (3,2λ), λ ⊢ m, gives
T_0(2m+3) ≥ 2^{m−1}/p(m) and limsup T_0(n)^{1/n} ≥ √2.
Status of this strengthening: paper proof (Codex; refereed by Codex, separate run (ANS-095)).
The exponential upper bound remains open; by dilation it is equivalent to S(k) ≤ C^k.
Bounded part multiplicities are separately settled by a refereed elementary subexponential bound:
m_j ≤ M implies log max(1,|μ(z)|)=O(√(Mn)log(Mn+2)), which is o(n) for fixed M.
This does not cover unbounded multiplicities.
See `proofs/results_2026-12-06b.md` §§6, 21 and `proofs/results_2026-12-06c.md` §§12, 17 and “What remains”.

The results from ANS-075, ANS-077, ANS-081, ANS-085, and ANS-086 were written by OpenAI Codex
and refereed by separate Codex runs, with reading-independence qualifications retained in the reports.
All results from ANS-091 are paper proofs by Codex, refereed by Codex, separate run (ANS-095), including its
conditional improvements. ANS-093 was written by Codex and refereed by Codex, separate run (ANS-097).
The reports and their review limitations are `reviews/ANS-095-codex-referee-of-ANS-091.md` and
`reviews/ANS-097-codex-referee-of-ANS-093.md`. ANS-098 was refereed in ANS-101, with the degree-108
certificate qualification; ANS-102 was refereed in ANS-105, excluding independent certification of the
finite-data-dependent norm enclosure. ANS-106 was refereed by Codex, separate run (ANS-109), with the
boundary qualification b≥2 in its gcd-one example. ANS-110 was refereed in ANS-114 with its two
endpoint corrections; ANS-115 in ANS-118 with partial numerical reproduction and the specific matching
polynomial qualification; ANS-116 in ANS-117, including all 325 declared pairs. No new mathematical
review or numerical reproduction was performed for this editorial update.
These paper results are not machine-checked. Only the declarations listed in `lean/README.md` have
the reported Lean verification; the file was written by OpenAI Codex and recompiled by Claude.
No human has checked the proofs or read the Lean file.
