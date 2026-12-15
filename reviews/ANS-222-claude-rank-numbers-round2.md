# ANS-222: rank numbers of multiset partitions, round 2 — uniform results at the ends of the row, and wider certification

> **Status.** Written by an AI system and refereed by an AI system of the same family (ANS-224: no WRONG item, one GAP, fixed below). **No human has checked it.** No Lean verification. A uniform proof of Conjecture 4 of ANS-218 (kernel preservation for every core \(\beta\)) and the middle positions of the rows remain **open**. No novelty claim is made beyond "not found in the sources searched" (no new literature search was made in this round).
>
> The referee recomputed with code written from scratch: all coefficients \(M_m(c)\), \(m\le3\), by a different route (identical); the Theorem B engine with a different exact formula for \(W_k\) (identical thresholds, type counts, directly checked shapes and exceptions); and 14 cores of Theorem E (identical prefix counts), together with the coverage of all certificate files.

| Item | Result | Status |
|---|---|---|
| A. Top of the row | \(W_{n-2}^2\ge W_{n-1}W_{n-3}\) for **every** shape. \(W_{n-3}^2\ge W_{n-2}W_{n-4}\) for every shape with \(d\ge2\) colours; for one colour it holds iff \(n\le7\). | **COMPUTER-ASSISTED PROOF** (finite exact algebra) |
| B. Bottom of the row | \(W_3^2\ge W_2W_4\) for every shape except \((4)\); \(W_4^2\ge W_3W_5\) except \((5)\); \(W_5^2\ge W_4W_6\) except \((6),(8)\); \(W_6^2\ge W_5W_7\) except \((7),(9),(11),(13)\). | **COMPUTER-ASSISTED PROOF** (rational case analysis) |
| C. Fixed position, many colours | For every \(k\ge2\), \(W_k^2\ge W_{k-1}W_{k+1}\) for every shape with \(d\ge d_0(k)=\lceil\max\{(k+1)\ln((k+1)!),\ k^2\ln16\}\rceil\) colours. | **PROVED** (no computer) |
| D. Reduction | Singleton colours compose: \(K_{(\beta',1^s)}=K_{\beta'}K_{(1)}^s\). Hence only cores with all parts \(\ge2\) need certification. | **PROVED** |
| E. Wider certification | (WY), hence kernel preservation and LC of \((\beta,1^j)\) for all \(j\ge1\), for **every core of mass \(\le22\)** and every one-colour core \((a)\), \(a\le120\). | **COMPUTER-ASSISTED PROOF** |
| F. Uniform proof of Conjecture 4 | Not obtained. Obstructions identified: (i) the composition in D fails for repeated colours; (ii) for \((a)\) the kernel is a \(q\)-series coefficient with no closed form in \(a\). | **NO PROGRESS on the uniform statement** |
| G. Doubled / tripled colours | No LC or unimodality failure in \((a,2^l)\), \((a,b,2^l)\), \((a,2^l,1^j)\), \((a,3^l)\), \((a,b,1^j)\) (ranges in §7). The kernel method of ANS-218 does not extend directly to adding a doubled colour (§6). | **COMPUTATION** |

Conventions as in ANS-191/201/218. \(d\) is the number of colours (coordinates \(a_i\ge1\)), \(n=|\lambda|\).

---

## 1. Top positions (Theorem A)

**Lemma 1 (PROVED).** For every \(m\ge0\),
\[
W_{n-m}(\lambda)=\sum_{\gamma\le\lambda}g_m(\gamma),
\]
where \(g_m(\gamma)\) is the number of multiset partitions of \(\gamma\) into blocks of size \(\ge2\) with excess \(|\gamma|-\#\text{blocks}=m\). Indeed, every partition with \(n-m\) blocks has total excess \(m\); its non-singleton blocks form such a partition of some \(\gamma\le\lambda\), and the remaining atoms are singleton blocks, uniquely determined.

Since \(|\gamma|\le2m\), only \(\min(\lambda_i,2m)\) matters. For \(T\ge2m\), let \(e_v\) (\(1\le v\le T\)) be the number of colours with \(\min(\lambda_i,T)=v\). Choosing which colours carry the non-singleton blocks gives the **binomial-basis expansion**
\[
W_{n-m}(\lambda)=\sum_{c}N_m(c)\prod_{v=1}^{T}\binom{e_v}{c_v},
\]
where \(N_m(c)\ge0\) counts the structures on a fixed labelled set of \(|c|\) colours (\(c_v\) of capacity \(v\)) that use every one of these colours. Products are re-expanded exactly in the same basis by \(\binom ea\binom eb=\sum_c\binom ca\binom a{a+b-c}\binom ec\). Hence, for \(T=2m+2\),
\[
\Delta_m(\lambda):=W_{n-m}^2-W_{n-m-1}W_{n-m+1}=\sum_cM_m(c)\prod_v\binom{e_v}{c_v}
\]
with explicitly computable integers \(M_m(c)\).

**Computation (exact integers).**

| \(m\) | nonzero \(M_m(c)\) | negative \(M_m(c)\) |
|---:|---:|---|
| 1 | 67 | one: \(M_1(u_4)=-1\) (one colour of capacity \(\ge4\)) |
| 2 | 2,999 | **none** |
| 3 | 125,963 | one: \(M_3(u_8)=-1\) (one colour of capacity \(\ge8\)) |

(\(u_v\) is the unit vector of class \(v\).) For \(m=3\), every pair coefficient containing a class-8 colour is positive: \(M_3(u_v+u_8)=2,2,29,66,65,57,39\) for \(v=1,\dots,7\) and \(M_3(2u_8)=31\).

**Theorem A.**
1. \(W_{n-2}^2\ge W_{n-1}W_{n-3}\) for every shape. (All \(M_2(c)\ge0\).)
2. \(W_{n-3}^2\ge W_{n-2}W_{n-4}\) for every shape with \(d\ge2\). For \(d=1\) it fails exactly when \(n\ge8\).

*Proof of 2.* All terms except \(-e_8\) are nonnegative. If \(e_8=0\) there is nothing to prove. If \(e_8\ge1\) and some colour has class \(v\ne8\), the pair terms contribute at least \(2e_8e_v\ge2e_8\). If all \(d\ge2\) colours are in class 8, they contribute \(31\binom{e_8}{2}\ge\frac{31}{2}e_8\). For \(d=1\), \(\Delta_3=M_3(u_v)\), which is \(-1\) exactly for \(v=8\), i.e. \(n\ge8\). ∎

The case \(m=1\) recovers formula (1) of ANS-191: only one negative coefficient, and the pair coefficient \(M_1(2u_4)=1\) is too small to compensate, which is exactly the \((a,b)\), \(a,b\ge4\) family.

*Checks.* The expansion of \(W_{n-m}\), \(m\le3\), and the identity for \(\Delta_m\) were compared with directly computed rows for all 914 shapes of mass \(\le16\) (2,742 comparisons; no mismatch). The product expansion was compared with direct evaluation of \(W_{n-m}^2-W_{n-m-1}W_{n-m+1}\) from the \(N\)-expansions at 300 random class vectors per \(m\), up to 48 colours (no mismatch). For \(m=1\) the single negative coefficient matches the known penultimate formula.

*Limit.* \(m=4\) needs coefficients for up to 20 colours in 10 classes (about \(3\times10^7\) basis elements). That was not attempted. The table suggests the pattern "\(M_m(c)<0\) only for \(c=u_{2m+2}\), with value \(p(m)^2-p(m-1)p(m+1)\)" (**CONJECTURE**, checked for \(m\le3\)). It would give LC at \(k=n-m\) for every \(m\) and every \(d\ge2\), given pair compensation.

## 2. Bottom positions (Theorem B)

Slot-Burnside (ANS-201, checked in ANS-212): with \(f_\mu(a)=[x^a]\prod_r(1-x^r)^{-m_r(\mu)}\),
\[
H_q=\sum_{\mu\vdash q}z_\mu^{-1}\prod_if_\mu(a_i),\qquad W_q=H_q-H_{q-1}.
\]
Put \(m_q(a)=f_{1^q}(a)=\binom{a+q-1}{q-1}\), \(M_q=\prod_im_q(a_i)\), \(b_\mu=f_\mu/m_q\). Then
\[
\frac{W_q}{M_q}\in\Bigl[\tfrac1{q!}-\sum_{\mu\vdash q-1}\tfrac{\prod_ib_\mu(a_i)}{z_\mu},\ \ \tfrac1{q!}+\sum_{\mu\vdash q,\mu\ne1^q}\tfrac{\prod_ib_\mu(a_i)}{z_\mu}\Bigr]
\]
(in the lower bound, \(H_{q-1}\) is normalised by \(m_q\)). Moreover
\[
\frac{W_k^2-W_{k-1}W_{k+1}}{M_k^2}=\Bigl(\frac{W_k}{M_k}\Bigr)^2-P\,\frac{W_{k-1}}{M_{k-1}}\frac{W_{k+1}}{M_{k+1}},\qquad
P=\prod_i\rho_k(a_i),\quad \rho_k(a)=\frac{(a+k)(k-1)}{(a+k-1)k},
\]
where \(\rho_k\) decreases in \(a\).

**Tail majorant (PROVED).** \(1/(1-x^r)\le1/(1-x)\) coefficientwise, so \(f_\mu(a)\le\binom{a+c-1}{c-1}\) with \(c=\ell(\mu)\). Hence, for \(c<q\),
\[
b_\mu(a)\le\prod_{j=c}^{q-1}\frac{j}{a+j},
\]
which decreases in \(a\) and is at most \(c/q\) for \(a\ge1\).

**Engine.** A *type* is a list of coordinates that are either exact values or "\(\ge M\)". For each type, the engine bounds the expression above in exact rationals, using exact \(b_\mu\) for the exact coordinates and the majorant at \(M\) for the others. If the bound fails, one coordinate "\(\ge M\)" is split into "\(=M\)" and "\(\ge M+1\)". All-exact types that fail the bound are specific shapes; they are checked by the exact Burnside formula. For \(d\ge d_0^{\rm eng}\), a uniform bound with \(\sup_{a\ge1}b_\mu\) (exact for \(a<60\), majorant beyond) settles all shapes at once. All quantities in that bound are monotone in \(d\). *Correction after referee ANS-224:* in the first version of `bottomk.py` the suprema of \(f_\mu/m_q\) (upper bounds) and of \(f_\mu/m_{q+1}\) (lower bound) shared a dictionary key, so the upper bound for \(W_{k-1}\) was evaluated with the smaller normalisation, which is unsound in general. The defect was found by the referee. It is fixed (two separate tables), and the re-run gives the same thresholds \(6,10,14,18\), type counts, directly checked shapes and exceptions as in the table below, so the conclusion is unchanged.

| \(k\) | uniform for \(d\ge\) | types | shapes checked directly | shapes failing |
|---:|---:|---:|---:|---|
| 3 | 6 | 281 | 82 | \((4)\) |
| 4 | 10 | 2,059 | 624 | \((5)\) |
| 5 | 14 | 12,021 | 3,653 | \((6),(8)\) |
| 6 | 18 | 59,849 | 18,246 | \((7),(9),(11),(13)\) |

**Theorem B.** For \(k=3,4,5,6\), \(W_k^2\ge W_{k-1}W_{k+1}\) for every shape except those listed. The exceptions are one-colour rows at the known odd defects of ANS-191: \(n-k\in\{1,3,5,7\}\).

For \(k=3\), an independent hand-tailored version (`bottom3.py`) is also given. It uses \(W_2\le A/2\), \(W_3\ge B/6-A/2\), \(W_4\le F/24+G/4+H/8+J/3+K/4-B/6\) and the quadratic in \(X=B/A\). It is uniform for \(d\ge4\), with per-coordinate suprema \(8/9,4/9,1/6,2/9,1/45\). It reaches the same conclusion with 31 directly checked shapes. The Burnside formulas for \(W_2,W_3,W_4\) were compared with direct rows for all 507 shapes of mass \(\le14\) (no mismatch).

Together with \(W_2^2\ge W_1W_3\) (ANS-201) and Theorem A, the first five and the last three interior inequalities are settled for all shapes, with the following exceptions: at \(k=n-1\), one colour with \(n\ge4\) and two colours \((a,b)\) with \(a,b\ge4\) (ANS-191, formula (1)); at \(k=n-3\), one colour with \(n\ge8\) (Theorem A); at \(k=3,\dots,6\), the one-colour shapes listed in Theorem B. \(k=n-2\) has no exception.

## 3. Many colours at a fixed position (Theorem C, PROVED)

**Theorem C.** Let \(k\ge2\) and \(d\ge\max\{(k+1)\ln((k+1)!),\ k^2\ln16\}\). Then \(W_k^2\ge W_{k-1}W_{k+1}\) for every shape with \(d\) colours.

*Proof.* By the tail majorant, every \(b_\mu\) in the bounds is at most \((q-1)/q\) for \(a\ge1\). Since \(\sum_{\mu\vdash q}z_\mu^{-1}=1\),
\[
\frac{W_k}{M_k}\ge\frac1{k!}-\Bigl(\frac{k-1}{k}\Bigr)^d,\qquad
\frac{W_q}{M_q}\le\frac1{q!}+\Bigl(\frac{q-1}{q}\Bigr)^d,\qquad
P\le\rho_k(1)^d=\Bigl(1-\frac1{k^2}\Bigr)^d\le e^{-d/k^2}.
\]
The hypothesis gives:

- \((\frac{k-1}{k})^d\le e^{-d/k}\le\frac1{2k!}\);
- \((\frac{k-2}{k-1})^d\le\frac1{(k-1)!}\);
- \((\frac{k}{k+1})^d\le\frac1{(k+1)!}\);
- \(P\le\frac1{16}\).

Hence the normalised difference is at least
\[
\frac1{4k!^2}-\frac1{16}\cdot\frac{2}{(k-1)!}\cdot\frac{2}{(k+1)!}
=\frac1{4k!^2}-\frac1{4(k-1)!(k+1)!}\ge0,
\]
because \((k-1)!(k+1)!\ge k!^2\). ∎

Explicitly, \(d_0(k)=12,25,45,70,100\) for \(k=2,\dots,6\); the engine of §2 gives much smaller thresholds (table above). Theorem C is uniform in the shape but not in \(k\). It does not give LC of whole rows.

## 4. Composition of singleton colours (Theorem D, PROVED)

\(W_\bullet(\beta',1^{j+1})=\sum_sS(j+1,s)K_{\beta'}(\cdot,s)\) and \(S(j+1,s)=\sum_rK_{(1)}(s,r)S(j,r)\), where \(K_{(1)}(s,r)=r[s=r]+[s=r+1]\). Hence \(\sum_r(K_{\beta'}K_{(1)})(k,r)S(j,r)=\sum_rK_{(\beta',1)}(k,r)S(j,r)\) for all \(j\ge1\). The matrix \((S(j,r))_{j,r\ge1}\) is unitriangular, so \(K_{(\beta',1)}=K_{\beta'}K_{(1)}\) (also checked numerically for \((2,1)\)). Preservation of "LC with interval support on positive indices" is closed under composition, and \(K_{(1)}\) has it. Therefore \(\mathrm{KP}(\beta')\) implies \(\mathrm{KP}(\beta',1^s)\) for all \(s\).

**The same composition fails for repeated colours.** For example \(K_{(2,2)}(\cdot,1)=(1,8,11,5,1)\) but \((K_{(2)}K_{(2)})(\cdot,1)=(1,8,13,6,1)\). The composite treats the blocks of an intermediate partition as distinguishable, while equal pure blocks such as \(\{c\},\{c\}\) are not. This is the precise reason a colour-by-colour factorisation (suggestion (b) of the request) does not reduce Conjecture 4 to one-colour cores.

## 5. Wider certification (Theorem E, COMPUTER-ASSISTED PROOF)

A new integer-only certifier (`fastcert.py`) replaces the sympy code of ANS-218. All sub-vector rank rows come from one Euler-product dynamic programme. The \(Q_i\) are scaled by \(L=\prod\beta_j!\) to integer polynomials, and Taylor-shifted to \(h=k-b-2\). Each centre-outward prefix must have nonnegative integer coefficients, and (WY) is checked in integers for \(2\le k\le b+4\). For all 299 cores of ANS-218 it reproduces the prefix counts of both the author's and the referee's records exactly, with no failure.

**Theorem E.** (WY) holds for every core with all parts \(\ge2\) and mass \(13\le|\beta|\le22\) (925 cores: 24, 34, 41, 55, 66, 88, 105, 137, 165, 210 per mass), and for every one-colour core \((a)\), \(41\le a\le120\). Every certificate again succeeded at the minimal shift \(k_0=b+2\). With ANS-218 and Theorem D: **kernel preservation holds for every core of mass \(\le22\) and for \((a)\), \(a\le120\); hence \((\beta,1^j)\) is LC for all \(j\ge1\) for these \(\beta\).**

## 6. On a uniform proof (no progress, recorded precisely)

- **One colour.** \(K_a(r+i,r)=[x^{a-i}]\,(1-x)^{-r}/(x;x)_i\) (PROVED from the finite-core generating function; checked for \(a\le13\), \(r\le5\)). For \(a\ge2e\), the top coefficients stabilise: \(K_a(r+a-e,r)=[x^e](1-x)^{-(r+1)}\prod_{l\ge2}(1-x^l)^{-1}\), independent of \(a\). The bottom coefficients (\(i\) small) are quasi-polynomials in \(a\) of period \(\operatorname{lcm}(1..i)\). Every (WY) window mixes all \(i\in[0,a]\), so neither regime alone controls the partial sums. I did not find a \(q\)-series or injective argument for the centre-outward sums.
- **Coarser criteria.** (WY) forces every column \(K_\beta(\cdot,r)\) to be LC, since the innermost even-\(m\) term is \(C_k(r,r)\). In particular it requires LC of \((\beta,1)\) itself, so no criterion weaker than "LC of all columns" can work. Column LC is in fact necessary for kernel preservation itself, not only for (WY): the point mass \(x=e_r\) is an admissible input and its image is the column \(K_\beta(\cdot,r)\). I did not find a coarser input-independent criterion that is still true.
- **Doubled colours.** For \((\beta,2^l)\), the blocks of the \((2^l)\)-part can coincide. Hence the construction of ANS-218 (distribute the core among \(r\) distinguishable blocks) does not carry over: an intermediate partition of the \((2^l)\)-part is not determined by its number of blocks up to the needed symmetry. So the method of ANS-218 does not extend directly. I do **not** claim that no linear representation exists. One indexed by a richer statistic than the number of blocks is not excluded.

## 7. Computations for doubled colours (Goal (c)) — exact, slot-Burnside engine of REQ-218

| Family (exact) | Shapes | Max mass | Unimodality failures | LC failures |
|---|---:|---:|---:|---:|
| \((a,2^l)\), \(3\le a\le12,\ 1\le l\le12\) | 120 | 36 | 0 | 0 |
| \((a,2^l)\), \(3\le a\le12,\ 13\le l\le25\) | 130 | 62 | 0 | 0 |
| \((a,b,2^l)\), \(4\le b\le a\le8,\ l\le8\) | 120 | 32 | 0 | 0 |
| \((a,b,2^l)\), \(4\le b\le a\le11\) (and \(a=12,\ b\le9\)), \(l\le15\), beyond the previous row | 510 | 52 | 0 | 0 |
| \((a,2^l,1^j)\), \(4\le a\le8,\ l,j\le6\) | 180 | 26 | 0 | 0 |
| \((a,b,1^j)\), \(4\le b\le a\le10,\ j\le8\) | 224 | 28 | 0 | 0 |
| \((a,b,1^j)\), \(4\le b\le a\le15\) (and part of \(a=16\)), \(j\le15\), beyond the previous row | 1,059 | 45 | 0 | 0 |
| \((a,3^l)\), \(4\le a\le15,\ l\le15\), except \((15,3^{15})\) | 179 | 59 | 0 | 0 |

The rows marked "beyond" were stopped at the 15-minute cap; the ranges given are exactly those completed. The \((a,b,1^j)\) rows with \(a+b\le22\) are in any case covered by Theorem E. Adding a doubled or tripled colour to \((a)\) or \((a,b)\) with \(a,b\ge4\) always produced an LC row in these ranges, consistent with conjecture (LC) of ANS-191 (three or more colours suffice). No proof.

## 8. Status summary

- **PROVED:** Lemma 1 and the binomial-basis expansion; the tail majorant; Theorem C; Theorem D; the one-colour \(q\)-series identity.
- **COMPUTER-ASSISTED PROOF:** Theorem A (\(m=2,3\)); Theorem B (\(k=3,\dots,6\)); Theorem E.
- **CONJECTURE:** sign pattern of \(M_m(c)\) for all \(m\) (§1); Conjecture 4 of ANS-218 (all cores).
- **Holes:** no uniform proof for all cores; middle positions of rows for general shapes are untouched except by computation; Theorem C's threshold grows with \(k\).

## 9. Reproduction

Scripts in the REQ-222 working folder (Python 3.9, numpy; exact integers and rationals throughout):

| Script | Purpose |
|---|---|
| `top.py m` | binomial-basis coefficients \(M_m(c)\) (writes `D_m*.json`); `validate_top.py 16`, `validate_mul.py` are the checks |
| `bottom3.py` | hand-tailored \(k=3\) proof with formula validation |
| `bottomk.py k` | generic engine of §2 (writes `bottomk_k.json` with all directly checked shapes) |
| `fastcert.py mass LO HI out` / `one LO HI out` / `list JSON out` | Theorem E certificates (`cert_mass_*.jsonl`, `cert_one_*.jsonl`); `recheck.jsonl` is the re-run of the 299 ANS-218 cores |
| `fam2.py FAMILY out` | §7 families |
