# REQ-341: Side avoidance, partial fibre rigidity, and a minimal remaining configuration

**PROVED:** Foreign moved small cores can be eliminated from a side realization while preserving its side status. For \(d=m,z=0\), this also preserves the literal member containing \(xe\), resolving the initial admissibility problem.

**PROVED:** Under a mark-moving presentation isomorphism, (M) holds at every fibre whose evaluation has rank at most two. Several additional families of mixed coincidences are excluded in every rank.

**COMPUTER-ASSISTED:** Observation S passes the complete supplied rank-five catalogue, the specified rank-six sample, and all valid unprotected points in the previous rank-eight-through-eleven collection. That collection contains **413 valid pointed presentations**, correcting the previous count of 421.

**UNRESOLVED:** I do not prove (TW′), general (M), or general (9). The remaining configuration below has presentation rank seven and a mixed fibre of evaluation rank three—the smallest possible evaluation rank for a mixed fibre involving the actual marked class. I therefore do not claim a proof of (A) or Conjecture 9.39.

## 1. Verification of Observation S

### 1.1 Method and results

The checker reconstructs realizations and literal refinements using the earlier independent REQ-339 engine. It does not import `iv` or use catalogue orbit fields.

For each pointed presentation and each nonmarked outer atom, it computes:

- the coordinate fibres of \(E\);
- their three labels;
- the intersection of every side-branch image with \(U_t\);
- existence of an automorphism fixing \(t\) and carrying \(m\) to the specified atom.

For the largest higher-rank cases, unequal rank-two upper degrees certify orbit exclusion. These degrees are computed by direct merging and exact packing into \(y\).

**COMPUTER-ASSISTED.** In this table, all pairs in the “both hold” column are in the pointed orbit; all remaining pairs are outside it.

| Range | Points | Pairs | (M) and (9) | (M), not (9) | (9), not (M) | Neither | S exceptions |
|---|---:|---:|---:|---:|---:|---:|---:|
| Complete supplied rank five | 235 | 470 | 202 | 244 | 17 | 7 | 0 |
| Rank-six sample | 194 | 388 | 58 | 321 | 2 | 7 | 0 |
| Previous ranks 8–11 collection, corrected | 413 | 826 | 42 | 775 | 4 | 5 | 0 |

The rank-six sample consists of unprotected rows numbered
\[
0,97,194,\ldots
\]
in the original filtered order. I did **not** independently repeat the complete 37,458-pair rank-six calculation.

The higher-rank collection contains 410 distinct presentations, with valid pointed counts

\[
48,\quad79,\quad101,\quad185
\]
in ranks \(8,9,10,11\), respectively.

Testing only the actual atoms instead of the full moving stratum gives a different answer in 60 rank-five pairs and 104 sampled rank-six pairs.

### 1.2 Correction to the previous higher-rank manifest

**WRONG:** The statement in ANS-339, Section 2.3, that the manifest contains 421 unprotected pointed presentations.

Eight entries specify midpoint triples that do not realize a \(\Delta\) element at all. Their manifest indices are

\[
373,375,377,379,381,383,385,387.
\]

They all use
\[
(c,x,e)=
(89448085,\ 86902838,\ 91993332)\cdot10^{12}.
\]

Although \(x+e=2c\), neither required core realization occurs. In the same presentations, the valid core instead uses

\[
(c,x,e)=
(89448085,\ 18886669,\ 160009501)\cdot10^{12}.
\]

The cause is the fallback core inference in `compare339.py`: it selected a midpoint triple without verifying that its small and large representatives occur. The subsequently added valid cores remain in the manifest.

Removing the eight invalid points leaves **413 valid points in all 410 presentations**. Observation S was checked on this corrected collection.

### 1.3 Referee findings on the supplied reduction

| Location | Verdict |
|---|---|
| `TWIST.md:47–49`, the sufficient criterion using (M) and (9) | **CORRECT**, by ANS-340’s descent and cover argument. |
| `TWIST.md:51–52`, Observation S | **COMPUTER-ASSISTED**, in the independently checked ranges above. |
| `TWIST.md:53`, “\(z=\mathrm{top}\)” for the actual atoms | **WRONG terminology.** The code uses \(z=W_0=0_{P_0}\), the residual bottom. |
| `TWIST.md:54`, the asserted all-rank equivalence | **GAP.** The formal implication is \((\mathrm{TW}')\Rightarrow(\mathrm{TW})\). The reverse implication needs an additional necessity theorem; finite Observation S does not establish it in every rank. |
| `TWIST.md:55`, transport of both conditions by equivariance and BL | **CORRECT for the fibre condition; GAP for unrestricted side-branch avoidance.** BL directly transports admissible branches. Nonadmissible side branches require a further argument. |
| `side9.py:33`, testing literal core members | **CORRECT under unprotectedness**, by the literal-member property. |
| `side9.py:37`, the orbit comparison | It reads the supplied orbit. My checker computes orbit membership independently. |

## 2. PROVED: eliminating foreign small cores from side realizations

Write
\[
A_t=\{ccc,xe\},\qquad B_t=\{cc,cxe\}.
\]

Let \(\mathcal S\) be any set of unprotected cores. In the application, \(\mathcal S\) is the set of cores whose marks are moved by \(\beta\).

### Lemma 2.1 — Side status survives elimination

Suppose \(R\) is a side realization for \(t\), and \(A_s\preceq R\) for some \(s\in\mathcal S\). Replace the selected literal members \(A_s\) by \(B_s\), obtaining \(R^*\).

Then \(R^*\) remains side for \(t\).

**Proof.** Unprotectedness makes both members of \(A_s\) literal. The replacement preserves content and member sums, so \(R^*\) is a realization.

A newly occurring \(A_t\) would require a new literal cube or a new literal distinct-entry pair. The replacement creates a square and a square-free triple, so neither is possible.

A newly occurring \(B_t\) must use a newly created member.

If its new triple is \(cxe\), the new square-free triple of \(s\) has the same three values as \(t\). Their midpoint is unique, hence \(s=t\), impossible because \(R\) is side.

Otherwise the new member is \(cc\), so \(c_s=c\), and \(cxe\) was already an unchanged member of \(R\). But \(R\) also contained the removed cube \(ccc\). Thus \(A_t\) packed into \(R\), contradicting side status. ∎

Every replacement decreases the number of literal pure-cube members. Consequently the process terminates at a realization \(\widehat R\) satisfying
\[
A_s\npreceq\widehat R\qquad(s\in\mathcal S).
\]

Thus:

> **PROVED:** Every side realization can be replaced by a \(\beta\)-admissible side realization with the same content and output sums.

This statement alone does not preserve an arbitrary side-branch witness.

### Lemma 2.2 — The marked pair survives literally

Suppose \(G\in R\) contains \(xe\). During the preceding elimination process, \(G\) remains an unchanged literal member.

**Proof.** It cannot be a removed pure cube because \(x\ne e\). If it were a removed distinct-entry pair, it would equal \(xe\), whose midpoint is \(c\); the eliminated core would then be \(t\). That is impossible in a side realization. ∎

Therefore:

> **PROVED:** If \(xe\) packs into a side realization, it packs into a \(\beta\)-admissible side realization. If \(xe\) was itself a literal member, it remains literal.

This resolves the nonadmissibility issue at the requested starting case \(d=m,z=0\).

The analogous packing statement holds at \(z=0\) for
\[
d\in\{m,km,b,kb\}.
\]
For the two-pair states, a pair contained in a removed cube survives in the new square. A distinct-entry pair contained in the removed pair survives inside the new triple. The only potentially conflicting use of both removed members would force the eliminated core to be \(t\).

### 2.3 The exact limitation for general \(z\)

Inside a selected small core, its branch has six evaluated states:
\[
0,\ k_s,\ h_s,\ m_s,\ k_sm_s,\ s.
\]

Replacing \(A_s\) by \(B_s\) preserves all these branch values except
\[
h_s=\langle c_s^3\rangle.
\]

Hence a chosen witness survives the replacement whenever its restriction to this small core is not the isolated cube state \(h_s\). The cube state can genuinely disappear from the branch.

This is the remaining obstruction to extending Lemma 2.2 directly to arbitrary \(z\). Nor does induction on the number of moved marks automatically remove it: correcting another mark first requires an available correcting twist for that mark.

**COMPUTER-ASSISTED:** The side-preservation and pair-packing assertions passed all 72 applicable eliminations among 851 side-realization instances in the rank-five catalogue and rank-six sample. The six-state/ten-state core comparison loses exactly \(h_s\).

### 2.4 Why output transfer still does not finish the argument

After obtaining an admissible side realization, BL supplies its lift. It does not by itself make the lifted marked pair a literal member.

For example, the principal family posets of
\[
\{aa,ab\}\qquad\text{and}\qquad\{aab\}
\]
are both Boolean squares. A pair member on one side can therefore correspond to an atom inside a larger member on the other.

ANS-340 proves admissibility preservation **after** the output transfer
\[
\{CXE,J\}\longmapsto\{CX,EJ\}.
\]
It does not establish that the lifted side realization supplies the literal \(CX\) needed to obtain the residual output \(C+X\).

That remains a gap even in the case \(d=m,z=0\).

## 3. PROVED: partial mixed-fibre rigidity

Let \(\Sigma(F)=(C(F),S(F))\) denote content and member-sum multisets. I use the established facts that equal signatures give equal evaluations, and that a fitting family with the same evaluation as a residual family belongs to \(D_0\).

### 3.1 Forbidden coincidences involving the actual marked class

For every unprotected core, the following coincidences are impossible, for arbitrary residual coordinates:
\[
\begin{array}{lll}
E(m,z)=E(0,w),&
E(m,z)=E(v,w),&
E(m,z)=E(t,w),\\
E(km,z)=E(0,w),&
E(km,z)=E(k,w),&
E(km,z)=E(t,w).
\end{array}                                                    \tag{1}
\]

Here \(v=\langle cxe\rangle\).

**Proof for \(m\) versus \(0\).** Let residual representatives be \(F,G\). Equality gives
\[
\Sigma(\{xe\}\uplus F)=\Sigma(G).
\]
The left family consequently belongs to \(D_0\). This puts \(xe\) in a residual group, contrary to U3.

The same argument excludes \(km\) versus \(0\), using \(\{cc,xe\}\uplus F\).

**Proof for \(m\) versus \(v\).** Signature equality gives
\[
C(F)=C(G)\uplus\{c\},\qquad
S(F)\uplus\{2c\}=S(G)\uplus\{3c\}.
\]
Thus \(q_0(G)\) has an unused \(c\) and a member sum \(2c\), and
\[
q_0(F)=q_0(G)-\{c,2c\}+\{3c\}.
\]

In \(E(t,q_0G)\), merge the distinguished core output \(2c\) with that unused residual \(c\). The resulting value is \(E(t,q_0F)\): the residual \(2c\) supplies the retained \(2c\) entry. The endpoint lies below \(y\).

This constructs an attachment of a distinguished core output above \(t\), contrary to U2.

**Proof for \(m\) versus \(t\).** Cancelling their common \(xe\) and \(2c\) signatures gives
\[
\Sigma(F)=\Sigma(G\uplus\{ccc\}).
\]
Hence a residual family contains a cube \(ccc\), contrary to the established prohibition on residual groups properly containing \(cc\).

Finally, cancelling the common central-pair signature reduces \(km\) versus \(k\) to \(m\) versus \(0\), and \(km\) versus \(t\) to \(m\) versus \(v\). ∎

### Consequence for a mark-moving isomorphism

Suppose \(\beta_\Delta(b)=m'\). Equivariance transports any of the following coincidences to one forbidden by (1):
\[
(b,0),\quad(b,v),\quad(b,t),\quad
(kb,0),\quad(kb,k),\quad(kb,t).                                 \tag{2}
\]

> **PROVED:** Every coincidence of a type in (2), with arbitrary residual coordinates, forbids moving the mark to \(b\).

In particular, this handles the observed \(0\)–\(b\), \(k\)–\(kb\), \(b\)–\(v\), and \(kb\)–\(t\) schemas in every rank.

### 3.2 Complete exclusion at evaluation ranks at most two

> **PROVED:** In any unprotected presentation, a fibre of evaluation rank at most two cannot mix the actual class \(\{m,km\}\) with another core label.

At rank one, the only additional possibility is a residual marked pair, excluded by U3.

At rank two, first consider a coordinate \(m\) together with a residual pair \(J\). Its content has size four.

- A competing core-\(0\) coordinate is excluded by (1).
- Against core \(k\), content equality forces the other residual pair to be \(xe\).
- Against core \(\langle cx\rangle\), content equality makes the residual pairs
  \[
  J=cu,\qquad J'=eu.
  \]
  Equality of sum multisets gives
  \[
  \{2c,c+u\}=\{c+x,e+u\}.
  \]
  Since \(2c\ne c+x\), this forces \(u=x\), so \(J'=xe\), again forbidden.
- The other outer atom is symmetric.
- The core states \(h,v\) have content size three.
- The other two-pair core states require three copies of \(c\), whereas \(xe\uplus J\) can supply at most two.

Now consider \(km\) with residual bottom. Core \(0\) is excluded by (1); core \(k\) requires a residual \(xe\). A competing nonmarked outer atom requires its complementary outer pair, producing sums \(c+x,c+e\), not \(2c,2c\). The remaining rank-two core contents differ.

This exhausts the coordinates of evaluation rank at most two.

Applying equivariance in the target presentation gives:

> **PROVED:** For every mark-moving \(\beta\), condition (M) holds on all fibres of evaluation rank at most two.

This is not a classification of all higher-rank minimal mixed fibres.

## 4. A remaining configuration with minimal mixed evaluation rank

The following example shows why the preceding result cannot be extended merely by assuming that fibres involving the actual marked class are always monochromatic.

Set
\[
c=1000,\quad x=900,\quad e=1100,
\]
and
\[
u=2500,\quad v=2400,\quad a=7251,\quad b=7151.
\]

Take
\[
W=c^5x^2e^2uvab,\qquad
y=(2000,3000,3400,3500,8151,8251).                              \tag{3}
\]

The presentation rank is \(13-6=7\).

Define
\[
\begin{aligned}
F&=\{cu,cv\},&G&=\{xu,ev\},\\
H&=\{xa,eb\},&J&=\{ca,cb\}.
\end{aligned}
\]
Their output multisets satisfy
\[
S(F)=S(G)=\{3400,3500\},\qquad
S(H)=S(J)=\{8151,8251\}.                                       \tag{4}
\]

### 4.1 PROVED: all six realizations

The complete realization list is
\[
\begin{array}{ll}
A_t\uplus F\uplus H,&B_t\uplus F\uplus H,\\
A_t\uplus G\uplus J,&B_t\uplus G\uplus J,\\
S_+=\{cxe,xe\}\uplus F\uplus J,&
S_-=\{ccc,cc\}\uplus G\uplus H.
\end{array}                                                    \tag{5}
\]

To see completeness:

- Each output ending in \(51\) must contain \(a\) or \(b\), since every other input is divisible by \(100\).
- Such a class must be a pair: adding two further inputs already exceeds the largest output.
- The possibilities for \(8151,8251\) are exactly \(H\) or \(J\).
- The possibilities for \(3400,3500\) are exactly \(F\) or \(G\).
- Output \(2000\) is \(cc\) or \(xe\), and output \(3000\) is \(ccc\) or \(cxe\).

Matching the multiplicities of \(c,x,e\) gives precisely (5).

The residual presentation has exactly the two realizations
\[
F\uplus H,\qquad G\uplus J.                                    \tag{6}
\]

### 4.2 PROVED: reduced, sum-free, and unprotected

The input and output value sets are disjoint.

Every realization member is a pair or one of \(ccc,cxe\). The proper nontrivial subgroup sums of these triples are \(1900,2000,2100\), none of which is an input value. Thus the presentation is sum-free.

U1 holds because no realization member has four occurrences.

For U2, consider a realization above \(t\). A distinguished output \(2000\) or \(3000\) cannot enter either large output: that class must also contain \(a\) or \(b\), making its sum too large. The distinguished \(3000\) cannot enter \(3400\) or \(3500\), since the required attachment sums \(400,500\) are unavailable. It is therefore fixed at output \(3000\). The distinguished \(2000\) cannot enter \(3400\) or \(3500\), since \(1400,1500\) are unavailable residual subset sums; it also cannot use the already occupied \(3000\).

Hence both distinguished outputs are frozen.

Finally, the residual realizations (6) consist entirely of pairs whose sums differ from \(2000\). This proves U3.

Thus \(t\) is unprotected. It is also the only arithmetic \(\Delta\) core: only \(c\) occurs at least three times, and \(xe\) is the only distinct-entry input pair summing to \(2c\).

### 4.3 PROVED: an actual-mark mixed fibre at evaluation rank three

The families
\[
f=\{xe,cu,cv\},\qquad
g=\{cc,xu,ev\}
\]
have the same content and the same member-sum multiset:
\[
C(f)=C(g)=c^2xeuv,
\qquad
S(f)=S(g)=\{2000,3400,3500\}.
\]

Consequently,
\[
\boxed{
E(m,q_0F)=E(k,q_0G).
}                                                              \tag{7}
\]

The labels are different: \(m\in L_m\), whereas \(k\in L_0\). Thus (M) fails for either proposed mark-moving transposition.

Both families have rank three. By Section 3.2, this is the **smallest possible evaluation rank** for a mixed fibre involving the actual marked class. I do not claim that presentation rank seven is globally minimal.

Moreover, \(S_+\) is side and contains \(xe\) literally, so (9) already fails at
\[
d=m,\qquad z=0.
\]

This configuration combines the initial side obstruction with a genuinely new minimal mixed-fibre type \(m\)–\(k\).

### 4.4 COMPUTER-ASSISTED verification and the remaining gap

Two independent family engines agree on the entire example:

| Object | Count |
|---|---:|
| Interval elements | 432 |
| Families | 540 |
| Realizations | 6 |
| Covers | 1,760 |
| \(E\)-coordinates | 330 |
| Distinct \(E\)-values | 326 |

For each nonmarked outer atom, the checker finds:

- no pointed automorphism carrying \(m\) to that atom;
- failure of (M);
- failure of (9);
- exactly two mixed fibres, both of core type \(m\)–\(k\).

Thus this is **not a counterexample to Observation S or (TW′)**.

What remains unproved is:

> Every isomorphism from (3) to an arbitrary arithmetic presentation preserves this core’s mark.

Here the side realization is already safe, and there is only one core. Foreign-core normalization and induction on the number of moved marks therefore do not resolve the case. The missing step is controlling literal members in the lifted realization sufficiently to perform output transfer and obtain the inverse-BL contradiction.

In particular, the unique occurrence of output \(2c\) would give the desired contradiction if the inverse realization contained literal members \(cc\) and \(xe\). Their literalness is the unproved assertion.

## 5. The separate difficulty at general residual coordinates

The following rank-five identity illustrates why \(z=0\) does not cover general side avoidance.

Take
\[
W=(6,8,9^2,10^3,11,12),\qquad
y=(17,18,20,30),
\]
with core \((10,9,11)\). Its residual presentation is
\[
[(6,8,9,12),(17,18)].
\]

There is a signature identity
\[
\{9\,11,\ 8\,9,\ 6\,12\}
\approx
\{6\,11,\ 8\,12,\ 9\,9\}.                                     \tag{8}
\]

The left side represents \(E(m,1_{P_0})\). The right side refines the safe side realization
\[
\{6\,11,\ 8\,10\,12,\ 9\,9,\ 10\,10\}.
\]

Nevertheless, the marked pair \(9\,11\) does not pack into that realization. Therefore the literal-pair argument at residual bottom cannot simply be applied to every witness \(E(m,z)\).

**COMPUTER-ASSISTED:** This interval has 91 elements, \(E\) is injective, and the side-branch intersections in (8) violate (9) while both actual atom tests pass.

## 6. Status of the requested proof

The following implications are established:

\[
(\mathrm{TW}')
\Longrightarrow
\text{correcting transposition twists}
\Longrightarrow
(A)
\Longrightarrow
\text{Conjecture 9.39},
\]
using ANS-340, T′, and the previously established marked reconstruction dependencies.

The first assertion remains unproved. Specifically:

1. Side normalization resolves admissibility at \(z=0\), but not literal-member control after BL.
2. General \(z\) introduces branch witnesses without a literal marked pair.
3. Mixed fibres have the all-rank exclusions proved above, but their complete minimal classification is missing. The rank-three \(m\)–\(k\) trade (7) must be included in such a classification.

Accordingly, there is no full proof of (A) or Conjecture 9.39 in this answer.

## 7. Verification artifacts and limits

The working folder contains:

| File | Purpose |
|---|---|
| `check341.py` | Independent Observation S checker |
| `manifest_audit.json`, `valid_manifest.json` | Eight invalid core labels and corrected higher-rank input |
| `tail341.py`, `higher_summary.json` | Completion of the corrected higher-rank checks |
| `normalization341.py`, `normalization.json` | Foreign-small-core elimination checks |
| `mixed_rank7.json`, `mixed_rank7_check.json` | The rank-seven mixed-fibre example |
| `examples341.py`, `examples.json` | Additional explicit examples |
| `verify341.py`, `verification.json` | Coverage audit and independent node/cover comparison |

Final verification returned **PASS**. The recorded verification time was **2026-12-23 11:34:53 JST**.

No network search was performed, as requested. No global novelty claim is made. The environment rejected `nice`’s priority adjustment; the invoked programs nevertheless completed. No Lean run was used.