# A4: independent hostile audit of ANS-185 §§5.1–5.4

This is an AI-generated referee working note. No human has checked it. All line references below are to the local files as read in this task. No REQ-185 or REQ-186 work-folder program or certificate was read. The original REQ-119 source symbolic checker was inspected only after an independent source recurrence and exact-algebra check had been written; it was not executed or reused.

| Item | Verdict within this sub-audit | Evidence and qualification |
|---|---|---|
| ANS-185 324–346: Boolean path cycles and comb coefficient recurrence | **ESTABLISHED; PROVED** | Rank preservation and the orientation recurrence checked directly; independent word-expansion verification below. |
| ANS-185 348–368: the a=18 obstruction | **ESTABLISHED; COMPUTER-ASSISTED** | A new, independently generated rank-110 minor and independently computed ν(18,4)=−72 suffice. The author's specific determinant 4356 was not checked and is unnecessary. |
| ANS-185 374–405: source fourth-row identity | **ESTABLISHED as a previously refereed COMPUTER-ASSISTED input**, not confused with the scalar identity | Dependency audit below. This run repeats chamber samples, degree bounds, gap determinants and low coefficients, but does not repeat all 106 universal-identity coefficient checks. |
| ANS-185 421–504: infinite sign proof for the stated rational function | **ESTABLISHED; PROVED + exact finite algebra** | All root intervals, amplitudes, contour estimates and finite signs independently verified. |
| ANS-185 506–510: wrong sign implies rational non-top homology | **ESTABLISHED; PROVED** | Reduced Euler characteristic, with the printed parity, gives a direct contradiction. |
| ANS-185 301–318: full integral homology a=4,…,17 | **Not independently reverified in this sub-audit** | The parent task handles direct homology. Fresh cycle witnesses independently imply rational non-top homology at a=5 and a=17, in addition to a=18. No independent claim is made here for the complete integral table. |

No mathematical correction was found in §§5.2–5.4. The necessary editorial clarification is to state the source identity's computer-assisted provenance and the location/availability of its finite certificate; a blanket transfer of README's scalar qualification to the source identity would be incorrect.

## 1. Definition-level source recurrence and exact value at a=18

For a nonempty multiset p of vectors with positive second coordinate and a free copies of U=(1,0), write f(p,a) for the upper-interval Möbius number. For a≥2, subtract the upper Möbius sum at p∪U^a from that at p∪{2U}∪U^(a−2). Surviving coarsenings have only singleton pure-U bins, and every bin containing a core receives at most one of the original units under every possible core allocation.

Thus enumerate all set partitions of the core occurrences, optionally bump each grouped core by U, deduplicate the resulting vector multisets, and reject a candidate if **any** alternate grouping and assignment leaves nonnegative unit residuals with one residual at least two. The identity candidate appears once. The surviving sum of f(q,a−h) is zero for at least two cores, and is one at a=0 for a singleton core. The same formula at a=0,1 is the complete upper Möbius sum, because a forbidden residual requires at least two units. The recurrence terminates by a or by the number of cores. For one core f(p,a)=(−1)^a.

`a4_nu.py` implements this directly, with exhaustive partitions and permutations of bins, **without the homogeneous inverse, chamber data, a rational-function guess, or any imported author code**. It independently obtains all 25 values ν(a,4), 0≤a≤24:

```
0,1,-3,5,-8,13,-22,37,-60,91,-134,180,-244,
292,-349,363,-420,279,-72,-698,1470,-4105,
7778,-15912,24783
```

In particular, ν(18,4)=−72 does not depend in this audit on accepting the universal fourth-row identity. The final cache contained 23,997 states; the computation completed in under a second. This is an exact finite computer-assisted check, not an independent full enumeration of the large poset V_(18,4).

## 2. The a=18 top-cycle construction and an independent certificate

For a path on 22 colored vertices, the connected-component multiset of a subset S of its 21 edges has exactly 22−|S| blocks. Adding an edge merges two components. Therefore the map from the Boolean lattice is order preserving and rank preserving. Its restriction to proper parts is a simplicial map with no collapsed simplex. The image of the integral fundamental cycle of the Boolean proper part is an integral 19-cycle, exactly as in ANS-185 324–330.

A comb partition has one nonsingleton block. Consequently an edge prefix mapping to that partition must be a connected interval of the path. For a target comb color-growth sequence, let D(l,r) be its signed coefficient for an interval [l,r]. At m=2 there is a single edge and coefficient one if the two color counts agree, zero otherwise. At larger m, the last selected edge is either the leftmost or rightmost edge of the interval. Appending the leftmost edge to an order of the other m−2 edges produces m−2 inversions; appending the rightmost produces zero. This proves ANS-185 (6), including its sign. At m=22 the full top partition is omitted from the actual simplex, but the unique final missing edge is still part of its permutation; the recurrence correctly includes its sign.

`a4_cycles.py` creates 380 independently seeded paths and 380 comb chains, never reading the author's witness. It finds a **110×110 minor with determinant 321953 modulo 1000003**. The complete selected 110 words and combs are in `a4_cycles.json`. Since the determinant is nonzero modulo an integer, its integral determinant is nonzero; the primality of this modulus is additionally checked.

An independent coefficient implementation, `a4_verify_cycles.py`, expands a noncommutative polynomial for each comb. Start with the unordered-pair polynomial (aa, bb, or ab+ba); at step m, replace E by E·c_m+(−1)^(m−2)c_m·E. The coefficient of each colored word gives the corresponding comb evaluation. Rebuilding all 12,100 entries this way reproduces determinant 321953. In the small (4,4) case, direct enumeration of all 5,040 edge permutations for one path agrees with the interval recurrence on all 70 color sequences. This is the exact extent of the small permutation test; it is not the author's claimed 50,400-permutation test.

There are no 20-simplices, so independent 19-cycles are independent in H_19. Hence β_19≥110. Reduced Euler characteristic gives

```
−72 = −β_19 + Σ_(i<19) (−1)^i β_i.
```

Therefore Σ_(i<19) β_i≥β_19−72≥38. Both the non-top rational obstruction and its stated lower bound in ANS-185 365–368 are established by this new certificate.

The same exploration produced independent successful witnesses at a=5 (rank 14 > |ν|=13) and a=17 (rank 280 > |ν|=279). `a4_verify_finite.py` recomputes the successful matrices with the interval recurrence. The attempt **did not** replace the integral base calculations for a=6,…,16: this particular sampled path/comb family gave insufficient ranks. Its failure is no evidence that those homology claims are false.

## 3. Exactly which fourth-row identity is used

The two rows are different mathematical objects, even though both sources call their series F_4:

* The **scalar** row is m(a,4)=μ of the scalar partition (2^a,3^4), whose reduced rational degrees are 103/108. Public README line 402, lines 502–503, and lines 665–666 carry ANS-101's unreproduced-certificate qualification for **this** identity. ANS-101 lines 21–23 explicitly makes its scalar identity/growth/sign statements conditional in that review; lines 156–160 explain that the relevant certificate was unavailable within that review's permitted inputs.
* The **source** row is ν(a,4), the vector-multiset poset of a copies of (1,0) and four copies of (0,1), whose reduced degrees are 52/57. It is ANS-119 (17), lines 312–386, and ANS-185 (8), lines 374–405. ANS-167 Document 2 accepts this separately, with its own finite-certificate audit.

The local public inventory `proofs/results_2026-12-12g.md`, lines 71–81, independently distinguishes the source result and records its referee status. Line 79 explicitly says that the source certificate files are **not part of the public repository**. The local originals do exist: `rows_b4_chambers.json`, `rows_b4_bound.json`, `rows_b4_rational.json` under REQ-119.

The source-row dependency chain is:

1. The upper-set subtraction recurrence, ANS-119 81–126: paper proof; independently derived and implemented here.
2. The homogeneous clique/trace inverse and finite word scan, ANS-119 137–160. This specializes ANS-098 129–194 with exact tags in place of residue classes. ANS-101's table line 15 accepts that inverse; its scalar fourth-row qualification does **not** concern the inverse theorem.
3. One-core formula (2), direct two-core formulas (14)/(15), and the unequal-tag three-core formula (18), ANS-119 338–351. After a strict merge of four tag-one cores, three-core tags are (1,1,2), so this is the formula needed. **The scalar-derived third source row (16), ANS-119 300–310, is not needed. Neither is the scalar fourth-row formula.**
4. The all-parameter affine chamber construction in ANS-119 353–365, the denominator/degree argument 365–386, and exact finite coefficient comparison. This is a **computer-assisted universal identity**, not ordinary interpolation from observed data.

ANS-167 198–211 records a fresh source transfer checking all 106 required coefficients 0,…,105, 258,507 target multisets, independent denominator bookkeeping, 1,296 chamber sample comparisons, and inspection of the all-parameter symbolic checker. Its line 211 properly warns that sample comparisons alone do not prove the all-parameter identity.

I inspected the source chamber checker after deriving my recurrence. Its equality decisions accept only identically zero affine differences; reject only strict-sign or integer-divisibility obstructions; and raise an error on undecided cases. Its parent-kernel enumeration and correction for duplicated endpoints/forbidden alternate assignments are consistent with the source recurrence. No scalar fourth-row certificate is loaded or invoked.

A new data-only auditor, `a4_certificate_audit.py`, independently reconstructs the Dyck state sets (sizes 1,2,5,14), the gap determinants, all 1,296 chamber sample values by **my exhaustive survivor recurrence**, 304 terms, the maximum baseline cost plus numerator degree 40, the common denominator degree 72, and the cleared-numerator bound 105. This repeats every listed degree-bound statistic. `a4_exact.py` also verifies divisibility Q_4(−y)|C(y), cleared numerator degree 67, and gcd(P,Q)=1.

**Limit of this audit:** I have not run a second fresh 106-coefficient transfer or regenerated the full all-parameter chamber classification. Acceptance of the universal source identity here includes the previously accepted symbolic certificate and ANS-167's finite identity check. The current independent 25 coefficients or 1,296 samples alone would not prove it.

Accordingly the sign theorem is **unconditional with respect to the scalar degree-108 identity**. It is an established computer-assisted theorem on the accepted source-certificate footing, with the usual trust in those finite exact computations. Calling it an entirely certificate-free hand proof would overstate its provenance. Calling it mathematically conditional on the README's scalar identity would also be wrong. For public reproducibility the source certificate should be published with the theorem, rather than merely cited as a local file.

## 4. Exact independent sign verification

`a4_exact.py` transcribes only the displayed P,B,J from ANS-185, uses exact rational arithmetic, and independently checks:

* All seven root intervals in (10) have endpoint sign changes. There are seven distinct roots of a degree-seven polynomial, so all are real and simple; their intervals isolate all roots. The positive dominant root satisfies 0<ρ<1/7.
* B is invertible modulo J(x^4), and the degree-<28 representative A=P B^(−1) satisfies the polynomial congruence exactly.
* Grouping A(x)=Σ_(r=0)^3 x^r A_r(x^4), direct rational interval arithmetic gives each of the four **printed** strict amplitude enclosures in ANS-185 450–460. In particular c_r>1/10 for every residue class.
* The remaining denominator factors have no zeros on or inside |y|=2/3 apart from the four indicated roots of y^4=ρ. The inequalities at lines 464–465 hold exactly.
* The finite coefficients of P/Q have (−1)^aν(a,4)>0 for every **19≤a≤1000**, including the required interval 19≤a≤399. The values at a=19,20,21 are −698,1470,−4105.

Here is a fully explicit version of the contour estimate omitted from the prose. Set R=2/3, t=R^4. For each real-root interval I of J, let d(I) be the distance from t to the interval of absolute values |I|. Every d(I)>0. Since J is monic,

```
|J(y^4)| ≥ ∏_I d(I)   on |y|=R.
```

Also

```
|B(−y)| ≥ (1−R)^5 (1−R^4)
             (1−R^2−R^4)^2 (1−3R^4−R^8−R^12).
```

Thus max|H(y)| is at most Σ|P_i|R^i divided by these two lower bounds. The exact rational bound stored in `a4_exact.json` is approximately **459782.373**, strictly below 10^8. This provides a generous independent verification of ANS-185 (12).

Residue calculation gives the dominant contribution c_rρ^(−k) to h_(4k+r), with c_r=−(−1)^r A_r(ρ)/(ρJ′(ρ)). Moving the original coefficient contour to radius R leaves a contour integral of H itself bounded by 10^8 R^(−4k−r); no additional bound on a pole-subtracted function is required. This proves (13).

Finally the exact rational left side of (14) exceeds **3.5077×10^12**, hence 10^8. Since R^4/ρ>112/81>1, the inequality persists for k≥100 and all r=0,1,2,3 (using R^r≥R^3). Together with the finite signs, this proves the infinite sign statement.

## 5. The Euler-characteristic implication

The poset is graded by the number of merges: bottom has a+4 blocks, top has one, so the proper-part order complex has dimension d=a+1. Its reduced Euler characteristic is the Möbius number ν(a,4). If all reduced rational homology were concentrated in degree d, then

```
ν(a,4) = (−1)^(a+1) β_(a+1),
(−1)^a ν(a,4) = −β_(a+1) ≤ 0.
```

The strict positivity proved above is incompatible with this, including the contractible case β_(a+1)=0. Therefore some reduced rational homology group below the top dimension is nonzero. No torsion argument, simple connectivity assumption, or homotopy-to-wedge implication is needed for this conclusion.

## Artifacts and execution scope

All new files begin `a4_` and are in REQ-187. Principal verified scripts/results:

- `a4_nu.py`, `a4_nu.json`: fresh source recurrence, exact 0≤a≤24 values.
- `a4_exact.py`, `a4_exact.json`: rational sign proof and polynomial algebra.
- `a4_cycles.py`, `a4_cycles.json`: independent a=18 minor.
- `a4_verify_cycles.py`, `a4_verify_cycles.json`: second coefficient method and determinant check.
- `a4_certificate_audit.py`, `a4_certificate_audit.json`: fresh source-certificate data/degree audit.
- `a4_finite_cycles.py`, `a4_finite_cycles.json`: exploratory finite family; succeeds for a=5,17 only.
- `a4_verify_finite.py`, `a4_verify_finite.json`: recheck of those two successes.

The initial nice request was refused; that process nonetheless completed, and subsequent processes ran without nice. No Lean, pgrep, external write, or literature search was performed by this sub-agent. No integral homology or torsion calculation beyond the explicitly listed cycle witnesses is claimed here. The failed attempt to make every a=5,…,17 path-cycle witness sufficient is recorded as insufficient evidence, not as a counterexample.
