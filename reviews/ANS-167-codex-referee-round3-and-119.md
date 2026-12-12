# Referee report (ANS-167)

This report covers §§1–3 of `ANS-162-codex-b3-round3.md` and the fixed-row rationality, growth, and rows 1–4 claims in `ANS-119.md`. Line references refer to those files.

## Document 1: `ANS-162-codex-b3-round3.md`, §§1–3

**Verdict: ACCEPT.**

### Numbered list of errors

1. **None found in the requested sections.** The flag exceptions, deletion sequences, lower links, exceptional case, and integral residue-surjectivity argument are correct, using the stated established inputs.

### Proof audit — PROVED

| Location | Verdict | Verification |
|---|---|---|
| §1, lines 30–55 | **CORRECT** | The notation and support-poset conventions are consistent with the supplied earlier results. Inadmissible triples and repetitions must be omitted as stated. |
| §2.1, lines 61–76 | **CORRECT** | The mixed-pair closure stays inside the punctured interval: its only top-producing input is \(c\). Its image has the mixed-pair atom as minimum. Singleton cancellation identifies \(L(c)\) with \(\bar V_{k,2}\), giving the claimed suspension. |
| §2.2, lines 113–121 | **CORRECT** | For a \(J\)-element, flag failure gives exactly \(c,d,e\). For triples, both slacks must be at most one. When \(l\ge k\), assigning a largest entry to the one-blue slot is feasible whenever any assignment is feasible. This produces precisely the four candidate families. |
| Equation (2.3), lines 96–128 | **CORRECT** | At \(l=k+1\), precisely \(N_0\) acquires an alternative assignment with slack two. At \(l=k\), precisely \(N_1\) does, and \(V_0=U_0\). Inadmissibility accounts for the stated omissions at small parameters. No further adjustment is needed. |
| Lines 130–134 | **CORRECT** | \(W\) is an upper set. Its complement is preserved by adding a red pair, and the closure image has the red-pair atom as minimum. |
| §2.3, lines 138–150 | **CORRECT** | After removing \(c\), the strict upper set of \(e\) has minimum \(d\). Each deleted \(V_i\) then has minimum upper element \(Z_i\); after those deletions, each deleted \(N_i\) has minimum upper element \(U_i\). Retaining \(V_0=U_0\) when \(l=k\) is essential and correct. |
| Equation (2.5), lines 153–162 | **CORRECT** | The only previously deleted vertices below \(d\) are \(e\) and the indicated \(N_i\). Each additional \(N_i\)-deletion is also an upper-beat deletion within the punctured lower interval of \(d\). The induction decreases \(k\) and cannot encounter \((3,3)\), since its new parameters satisfy \(l>k-1\). |
| §2.4, lines 168–188 | **CORRECT** | After deleting \(v\), the stated \(n'\)- and \(n\)-deletions have the claimed minimum upper elements. The remaining lower link of \(u\) is exactly \(L(p,q-1,r)\setminus\{n\}\). When \(p=q\), the prescribed omission avoids treating the same sorted configuration incorrectly. |
| §2.5, lines 192–201 | **CORRECT** | Decreasing \(i\) is the correct order: it removes the competing \(Z_{i+1}\) before deleting \(U_i\). The removed vertices in the lower link of \(Z_i\) are exactly the applicable members of (2.6). The stated generic cases satisfy the required largest-coordinate gap. |
| Boundary links, lines 205–231 | **CORRECT** | The \(i=1,l=k,k\ge4\) link is the stated punctured \(R(1,k-1)\); its extra deletion is an upper-beat deletion. Both final \(i=0\) links are exactly the two-blue flag complements. |
| Lines 233–247 | **CORRECT** | The surviving poset is \(B\), so the punctured interval is contractible. Reattaching \(c\) gives the suspension. The argument establishes contractibility, rather than merely homology vanishing. |
| §2.6, lines 251–298 | **CORRECT** | The exceptional list and all four beat-point deletions are valid. The two remaining links are contractible as claimed. The two-coatom attachment gives \(\Sigma Q_{3,2}\vee\Sigma L(0,3,3)\simeq\bigvee_4S^5\); adding only \(z_0\) gives the punctured \(S^5\). |
| §3, lines 308–324 | **CORRECT** | The generic case is the suspension residue isomorphism. The two-blue, unique-mixed-pair, and adjacent-recursion cases give integral surjections, not just rational surjections. |
| §3, lines 326–350 | **CORRECT** | In the **support poset**, \((v,t)\) has exactly the three intermediate elements \(w,A,C\). The chain-cycle relation therefore gives (3.2), with orientation-dependent unit signs. |
| Lines 353–359 | **CORRECT** | Flag suspension identifies the \(A\)-to-\(v\) residue with the already covered largest-coordinate residue. The direct-sum residue isomorphism permits prescribing the \(A\)-component while setting the \(C\)-component to zero. Composing with the inverse diagonal residue proves integral surjectivity. |

The qualification “in the support poset” at line 340 matters. The corresponding full-\(V\) interval can contain additional intermediate elements; this does not invalidate the stated argument.

### Independent computer verification — NUMERICAL, EXACT

All programs were newly written for this report. The poset computations did not use the authors’ poset code or their conjectural recursions.

#### Actual posets and integral homology

The calculation enumerated the **1,914 elements of \(V_{12,3}\)** directly from vector partitions. Splitting one block into two generated the actual cover relations; transitive closure supplied the order.

Integral homology was computed inductively using the rank filtration. Each previously needed lower interval was verified before its homology was used in a subsequent chain group. Integer row and column operations retained integral kernel bases and transformed adjacent differentials consistently. Every nonzero pivot encountered was \(\pm1\); there was no unresolved nonunit block.

The calculation covered:

- All **78** pairs \(k\ge0,\ l\ge1,\ k+l\le12\), for both \(Q_{k,l}\) and \(Q_{k,l}\setminus\{J(k,l-1)\}\).
- All **72** admissible non-bottom triples \(p\le q\le r\) with \(p+q+r\le11\), for the residue map (3.1).
- A separate calculation on the **328-element support poset**, agreeing with the full-poset results.
- A direct order-complex boundary-matrix cross-check for all \(k+l\le4,\ l\ge1\): **20 full or punctured intervals**, all agreeing.

For the punctured intervals, the complete list of nonzero reduced integral homology groups in the computed range is below. Each listed entry means
\[
\widetilde H_{k+l-1}\!\left(Q_{k,l}\setminus\{J(k,l-1)\};\mathbb Z\right)
\cong\mathbb Z^\beta.
\]
All other degrees vanish, and there is no torsion.

| \(k+l\) | Nonzero cases \((k,l):\beta\) |
|---:|---|
| 1–4 | None |
| 5 | \((3,2):1\) |
| 6 | \((3,3):1,\ (4,2):2\) |
| 7 | \((4,3):2,\ (5,2):3\) |
| 8 | \((5,3):3,\ (6,2):4\) |
| 9 | \((5,4):2,\ (6,3):4,\ (7,2):6\) |
| 10 | \((6,4):4,\ (7,3):7,\ (8,2):8\) |
| 11 | \((7,4):9,\ (8,3):10,\ (9,2):12\) |
| 12 | \((7,5):8,\ (8,4):14,\ (9,3):14,\ (10,2):16\) |

Every unlisted punctured interval in this range has zero reduced integral homology. In particular, the computations confirm the claimed regimes and the unique exception \((3,3)\) within \(l\ge k\). They also give
\[
\widetilde H_4(Q_{3,2})=\mathbb Z^3,\qquad
\widetilde H_5(Q_{3,3})=\mathbb Z^4.
\]

These finite homology calculations do not, by themselves, establish contractibility; that conclusion comes from the audited hand proofs.

#### Flag lists, beat points, and links

A separate implementation generated the full merge order and then restricted it to the support. For ambient red totals \(1\le a\le12\), it checked:

- Equation (2.3) in all **16** cases \(3\le k\le l,\ k+l\le12\).
- **194** asserted beat-point operations, checking the entire current strict upper set.
- **58** lower-link identifications in the dominant-regime sequences.
- **59** generic configurations from §2.4.
- The mixed-pair closure for \(0\le k\le11\).

All assertions passed.

#### Integral residues and equation (3.2)

All **72** computed maps (3.1) have zero integral cokernel. Representative source and target ranks are:

| \(w\) | Source rank | Target rank |
|---|---:|---:|
| \((2,2,2)\) | 3 | 1 |
| \((2,3,3)\) | 8 | 3 |
| \((2,4,4)\) | 13 | 5 |
| \((3,3,3)\) | 6 | 1 |
| \((3,4,4)\) | 24 | 10 |

For the diagonal argument, the support intervals at \(p=2,3\) have exactly the stated three intermediate elements. In the computed integral bases, the three compositions through \(w,A,C\) are:

| \(p\) | Through \(w\) | Through \(A\) | Through \(C\) |
|---:|---|---|---|
| 2 | \((0,-1,0)\) | \((0,1,1)\) | \((0,0,-1)\) |
| 3 | \((0,0,-1,0,0,-1)\) | \((0,0,1,0,0,0)\) | \((0,0,0,0,0,1)\) |

Each row sums exactly to zero. The \(w\)-to-\(v\) residue is respectively \([-1]\) and \([1]\), confirming the required integral isomorphism.

Reproducibility files: `structural/check_posets.py`, `structural/results.json`, and the programs and result files in `homology/`, especially `integral.py`, `results-a12.json`, and `diagonal-results.json`.

## Document 2: `ANS-119.md`

**Verdict: ACCEPT for the requested scope.**

### Numbered list of errors

1. **None found in the fixed-row rationality proof, the growth bound, or the stated rates for rows 1–4.**

Two editorial clarifications would improve auditability without changing the mathematics:

- At lines 336–386, identify the certificate files explicitly: `rows_b4_chambers.json`, `rows_b4_bound.json`, and `rows_b4_rational.json`, which belong to the ANS-119 computation.
- At line 439, explain that total transfer cost telescopes to the first coordinate of the final singleton output, which is one of the counted position variables. This directly justifies the asserted cost-slope bound \(R_b\).

### Proof audit — PROVED

| Location | Verdict | Verification |
|---|---|---|
| Exact transfer, lines 81–126 | **CORRECT** | Subtracting the two upper-set Möbius identities removes exactly the endpoints permitting two original \(U\)'s in one bin. Deduplication and alternative-assignment testing correctly count endpoints once. The adjacent-boundary exchange proves the same-length survivor criterion. |
| Homogeneous inverse, lines 137–160 | **CORRECT** | The clique/trace inversion and reduced-word scan correctly encode particle availability and exclusion of repeated boundary runs. The adjacency masks are the required compatibility data. |
| Rationality, lines 179–212 | **CORRECT** | Fixing the finite combinatorial and interface data leaves affine integer constraints. Cost bounds all intermediate coordinates, so every nonzero recession ray has positive cost. The semigroup sums in (7) are rational matrix geometric series. Their ray matrices commute componentwise. This also handles lower-dimensional cells. |
| Uniform scan bound, lines 216–240 | **CORRECT** | The number of marked sites is bounded independently of their positions. Empty-gap matrix estimates give a uniform \(C_{j,S}S^h\) bound. Sorted displacements give the stated composition bound on targets; strict merges have uniformly bounded branching. Thus induction applies uniformly over starting cores. |
| Universal estimate, lines 246–258 | **CORRECT** | For a preceding right mask of size \(m\), there are at most \(2^{c-1-m}\) compatible left masks. Summing the weights of all right masks gives \((3/2)^{c-1}\). The two masks determine a Dyck word’s alternating runs uniquely, so no additional factor is needed. |
| Rows 1–2, lines 265–298 | **CORRECT** | The one-core formula and two-core recurrence give the displayed functions. Coefficient termination supplies uniqueness. |
| Row 3, lines 300–310 | **CORRECT** | An independent finite transfer derivation reproduces (16), without using the cited scalar boundary identity. |
| Row 4 certificate, lines 336–386 | **CORRECT** | The certificate mechanism, denominator bookkeeping, and degree bound are sound. The certificate data exist; independent checks described below reproduce their counts and bounds. |
| Rates, lines 447–458 | **CORRECT** | The independently reconstructed matrices are primitive. The displayed row functions are reduced, so their relevant dominant poles do not cancel. The claimed rates follow. |

Consequently, for every fixed \(b\ge1\),
\[
\limsup_{a\to\infty}|\nu(a,b)|^{1/a}
\le \Gamma_b\le3^{\,1-1/b}<3.
\]
The \(b=0\) row is polynomial. No uniform amplitude bound in both parameters follows from this argument, and the document correctly leaves that separate issue open.

### Independent computer verification

#### Definition-level Möbius values — NUMERICAL, EXACT

A fresh implementation enumerated distinct coarsenings and applied the defining upper-interval Möbius recurrence. All **36 values** with \(0\le a\le8,\ 1\le b\le4\) agree with the displayed row functions.

| \(b\) | \(\nu(0,b),\ldots,\nu(8,b)\) |
|---:|---|
| 1 | \(1,-1,1,-1,1,-1,1,-1,1\) |
| 2 | \(-1,1,-1,2,-3,4,-5,7,-9\) |
| 3 | \(0,-1,2,-3,5,-8,13,-20,29\) |
| 4 | \(0,1,-3,5,-8,13,-22,37,-60\) |

#### Independent rates — exact algebra with certified numerical enclosures

Direct generation of Dyck words gave matrices of sizes \(1,2,5,14\), with
\[
\begin{aligned}
\det(I-zT_1)&=1-z,\\
\det(I-zT_2)&=1-z-z^2,\\
\det(I-zT_3)&=(1+z)(1-3z-z^2+z^3),\\
\det(I-zT_4)&=(1+z)J(z),
\end{aligned}
\]
where
\[
J(z)=1-5z-16z^2+7z^3+17z^4-8z^5-2z^6+z^7.
\]

The calculation verified \(T_c^2>0\) entrywise, the weighted inequality used in the universal bound, and coprimality of each displayed row numerator and denominator.

Exact rational Collatz bounds obtained from \(T_c^{120}\mathbf1\) certify:

| Row | Exact exponential rate | Certified enclosure |
|---:|---|---|
| 1 | \(1\) | \([1,1]\) |
| 2 | \(\sqrt{\varphi}\), \(\varphi=(1+\sqrt5)/2\) | \([1.272019649514068,\ 1.272019649514069]\) |
| 3 | \(\rho_3^{-1/3}\) | \([1.475807428212617,\ 1.475807428212618]\) |
| 4 | \(\rho_4^{-1/4}\) | \([1.631004417671781,\ 1.631004417671782]\) |

Here \(\rho_3\) is the smallest positive root of \(1-3z-z^2+z^3\), and \(\rho_4\) is the smallest positive root of \(J\). The enclosure endpoints were checked by exact rational inequalities.

#### Row-three identity — PROVED by exact finite algebra

An independent **18-cell transfer** reproduces the complete rational function (16).

The calculation derives the strict forcing by counting distinct occupied sites and their adjacencies, then splits the initial position into \(0\) or \(1+n\), and each subsequent gap into \(0,1,\) or \(2+n\). Summing the resulting geometric matrix expressions gives symbolic equality with the printed function. This verification does not depend on the scalar comparison cited at line 310.

#### Row-four function and certificate

A fresh transfer implementation explicitly enumerated alternative assignments and independently generated the legal scan words. It scanned **258,507 target multisets** and checked all **106 coefficients \(0\le a\le105\)** against \(P_4/Q_4\), with no discrepancies.

The supplied chamber data were separately audited:

- **256 chambers** and **304 terms**.
- **1,296 exact polynomial sample comparisons**, covering every chamber and every free-parameter choice \(n_i\in\{0,1,2\}\).
- Independently reconstructed maximum baseline cost plus numerator degree: **40**.
- Independently reconstructed common-denominator degree: **72**.
- Resulting cleared-numerator degree bound: **105**.
- Exact verification that \(Q_4(-y)\mid C(y)\), with proposed cleared numerator of degree **67**.

After the independent calculations, the original symbolic checker was inspected, without reusing or executing it. Its complete-parent-kernel calculation and corrections for shared endpoints and forbidden assignments are sound.

The chamber samples alone do **not** prove the identities for arbitrary parameters. Acceptance of the all-parameter row-four certificate rests on the audited symbolic mechanism and degree argument, supplemented by the independent finite checks—not on coefficient interpolation.

Reproducibility files are `independent_check.py`, `derive_row3.py`, `transfer_check.py`, `audit_chamber_data.py`, and their JSON outputs.

## Scope and execution limitations

- No heuristic extrapolation is used in either verdict.
- The finite computations do not settle the unrestricted lemmas left open in ANS-162.
- Rows 5–6 were not independently expanded or assigned exact source growth rates.
- The computations ran within fixed resource limits.
- A larger direct order-complex cross-check was stopped to limit computation; the completed direct cross-check range is \(k+l\le4\). The separate exact rank-filtration calculation completed through \(k+l\le12\).

---

*Editorial note (added on publication; not part of the report; lines 1, 37, 124, 213 and 220 were neutralized: task numbers, working folders and resource settings).* Source version sha256 b2945f0ecda0a130a66b554db4fe72ca42984549f1de09b2fe8825ff2230a0f3 (220 lines). This referee report is by OpenAI Codex, **the same model as the author of both documents it referees** (ANS-162 and ANS-119, by Codex), run in a separate session; it is not a referee by an independent model, it is not itself refereed, and it is not a peer review. "`ANS-162-codex-b3-round3.md`" is `reviews/ANS-162-codex-b3-round3.md`; "`ANS-119.md`" is the completed ANS-119, published as `reviews/ANS-119-codex-rows.md` (not the earlier unfinished draft `reviews/ANS-119-codex-rows-draft.md`); its line numbers refer to those versions. The programs, data and logs named in the report are not part of this repository. See `proofs/results_2026-12-12g.md` §§1 and 5. No human has checked this report.
