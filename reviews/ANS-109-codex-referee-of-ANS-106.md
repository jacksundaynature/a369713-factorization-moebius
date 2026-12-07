VERDICT: errors found: one minor missing boundary qualification in the gcd-one example; all requested main PROVED claims are correct.

The example at ANS-106, lines 201–205, needs \(b\ge2\): when \(b=1\), the displayed core is \((5)\), whose gcd is \(5\). This does not affect the rescaling theorem, kernel construction, mixed-core correction, or intersection defect.

All line references below refer to **ANS-106.md**.

## Verdict table

| Claim or step | Lines | Verdict | Finding |
|---|---:|---|---|
| Dilation preserves the upper interval | 67–72 | **CORRECT** | Dividing every part by \(s\) gives the inverse order isomorphism. |
| Exact rescaling identities (2)–(3), for \(s\ge2\), \(r>0\), \(s\nmid r\) | 30–113 | **CORRECT** | The survivor enumeration is bijective, including when \(r>s\) or \(\gcd(r,s)>1\). |
| No binomial multiplicities; subexponentially many bump choices | 65, 126–159 | **CORRECT** | Choices are submultisets, counted by \(\prod_k(m_k+1)\le(j+1)e^{2\sqrt{2j}}\). |
| Equal-core specialization and positive-degree inequality | 163–191 | **CORRECT** | The values \(c_1=1,c_2=-1,c_b=0\) for \(b\ge3\) and equations (10)–(12) follow. |
| Positive-degree terms retain the original mass | 193–199 | **CORRECT** | Every summand has mass \(ra+s|\lambda|\). |
| “At \(h(e)=1\) has gcd one” | 201–205 | **WRONG as written; locally repairable** | For \(b=1\), \(Q_{3,2}(1^b,e)=(5)\). Insert “for \(b\ge2\).” |
| Kernel perturbation for every \(a,b\ge3\) | 221–287 | **CORRECT** | All incident rows cancel; smaller masses and every right-hand scalar remain unchanged. |
| Obstruction to determining the target from this finite identity system | 289–293 | **CORRECT** | The target varies along a nonzero homogeneous kernel. This does not assert nonuniqueness of the genuine Möbius function. |
| Mixed-core preconditioning and correction at \((3,3,5)\) | 311–364 | **CORRECT** | \(P_1=\delta_{(3,3,7)}+\delta_{(3,5,5)}-\delta_{(5,8)}\), giving \(\mu(2,3,3,5)=-3\). |
| General intersection-defect identity | 368–401 | **CORRECT** | Inclusion–exclusion gives \(\sum_E\mu=\sum_D\mu\). |
| Exact defect at \((2^2,3^2,5)\) | 405–429 | **CORRECT** | \(D=\{(7,8)\}\), and \(\sum_E\mu=-1\). |
| Failure of the unchanged matching identity with an existing \(5\) | 431–436 | **CORRECT** | \(\mu(2,3,5)+\mu(5,5)=2-1=1\). |
| Sample of \(|m(a,b)|\le3^{a+b}\) | 10, 571 | **NUMERICALLY CONFIRMED within the range below** | All 69 independently computed points pass, including 48 with both multiplicities positive. |

## Proof audit

### 1. Exact rescaling identity

**PROVED.** Let \(\lambda\) be nonempty, \(s\ge2\), and \(s\nmid r\). For transfer degree \(u\ge2\), subtract the upper-set sums for
\[
(s\lambda,r^u)
\quad\text{and}\quad
(s\lambda,2r,r^{u-2}).
\]
Both sums vanish because their lower endpoints have at least two parts.

An endpoint outside the second upper set admits no allocation placing two original \(r\)'s in the same bin. Its nonsingleton bins therefore have the form
\[
s\nu_i+r\varepsilon_i,\qquad \varepsilon_i\in\{0,1\},
\]
where \(\nu\ge\lambda\).

Conversely, every endpoint of this form survives. A bin of size \(r\) must contain precisely one original \(r\): a bin containing only scaled-core parts has size divisible by \(s\), and positive additional parts cannot accompany an \(r\) in a bin of size \(r\).

For another allocation of a nonsingleton bin, write
\[
s\nu_i+r\varepsilon_i=sk_i+rt_i.
\]
With \(g=\gcd(r,s)\),
\[
t_i\equiv\varepsilon_i\pmod{s/g}.
\]
Because \(s/g\ge2\), this implies \(t_i\ge\varepsilon_i\). The singleton \(r\)-bins are already forced, and the remaining total number of \(r\)'s equals \(\sum_i\varepsilon_i\). Hence every inequality is an equality. No alternative allocation can contain two \(r\)'s in a bin.

Residues modulo \(s\) distinguish bumped from unbumped bins. Subtracting the bumps and dividing by \(s\) recovers \(\nu\) and the multiplicity choices uniquely. Thus distinct endpoints have coefficient one.

At degrees zero and one, the corresponding enumeration is the complete upper-set enumeration. Consequently,
\[
\sum_{\nu\ge\lambda}G_\nu(x)
=\mathbf1_{\{\lambda=(|\lambda|)\}},
\]
where
\[
G_\nu(x)=\sum_e x^{h(e)}F_{Q_{s,r}(\nu,e)}^{(r)}(x).
\]
Finite Möbius inversion on the ordinary integer-partition poset gives
\[
G_\lambda(x)=\mu(\lambda),
\]
which proves (2) and (3) as formal power-series identities.

### 2. Counting choices and preserving mass

**PROVED.** For \(\lambda=(1^{m_1}2^{m_2}\cdots)\), the number of bump choices is
\[
N(\lambda)=\prod_k(m_k+1).
\]
Each choice is a submultiset of \(\lambda\), hence a partition of some \(t\le j=|\lambda|\). Therefore
\[
N(\lambda)\le\sum_{t=0}^{j}p(t).
\]

The stated elementary estimate is valid:
\[
p(t)\le
\exp\!\left(\alpha t+
\sum_{m\ge1}\frac1{m(e^{\alpha m}-1)}\right)
\le \exp(\alpha t+2/\alpha).
\]
Taking \(\alpha=\sqrt{2/t}\) yields
\[
N(\lambda)\le(j+1)e^{2\sqrt{2j}}.
\]
This is subexponential in \(j\).

Every coefficient term in (3) has mass
\[
r(u-h(e))+s|\lambda|+rh(e)=ru+s|\lambda|.
\]
Thus the smaller scalar \(\mu(\lambda)\) does not provide smaller-mass control of the positive-degree terms.

The sole local correction is to the sentence at lines 201–205:

> “at \(h(e)=1\) has gcd one.”

For \(b=1\), the core is \((5)\), with gcd \(5\). For every \(b\ge2\), it contains both \(3\) and \(5\), so the intended gcd-one example is valid.

### 3. Kernel perturbation for every \(a,b\ge3\)

**PROVED.** The published mass-\(15\) perturbation is
\[
\begin{array}{c|c|r}
i&p_i&\Delta(p_i)\\ \hline
1&(1^9,2^3)&-1\\
2&(1^8,2^2,3)&+1\\
3&(1^7,2^2,4)&+1\\
4&(1^6,2^2,5)&-1\\
5&(1^3,2^6)&+1\\
6&(1^3,2^4,4)&-1\\
7&(2^3,3^3)&-1\\
8&(2^2,3^2,5)&+1
\end{array}
\]
and zero elsewhere.

Exactly these six positive-degree rows meet its support:
\[
\begin{array}{c|c|c|c|c}
r&s&\lambda&u&\text{support indices}\\ \hline
1&2&1^3&9&1,2\\
1&2&(1^2,2)&7&3,4\\
1&2&1^6&3&5,7\\
1&2&(1^4,2)&3&6,8\\
2&3&1^3&3&7,8\\
3&2&1^3&3&7,8
\end{array}
\]
Each row contains one positive and one negative contribution.

Completeness follows directly from the part sizes. A support partition containing a \(1\) forces \(r=1\); its \(2\)'s then force \(s=2\). For the final two support partitions, the simultaneous presence of \(2\) and \(3\) permits only
\[
(r,s)=(1,2),(2,3),(3,2).
\]
Residues recover the source row uniquely. No degree-zero row meets the support, since each support partition has gcd one.

Now append \(i\) twos and \(j\) threes to every support partition. The first four rows acquire \(i+j\) additional ones in \(\lambda\) and increase \(u\) by \(j\). The remaining rows become
\[
(2,3,1^{3+j},3+i),
\qquad
(3,2,1^{3+i},3+j).
\]
The same pairs cancel, and the same completeness argument applies for every \(i,j\ge0\).

The perturbation is supported entirely at
\[
N=15+2i+3j.
\]
Every right-hand scalar in an identity of mass at most \(N\) has mass at most \(N/2\). Therefore both those scalars and all smaller-mass left sides remain fixed. Adding \(t\Delta_{i,j}\) changes
\[
m(3+i,3+j)
\]
by \(-t\), while preserving every identity through mass \(N\).

This proves the claimed obstruction for all \(a,b\ge3\). It concerns precisely the rescaling identities and smaller-mass values; adding other constraints, such as the full Möbius recurrence, changes the system.

### 4. Mixed-core correction

**PROVED.** The upper interval of \(p=(3,3,5)\) is
\[
p,\ (3,8),\ (5,6),\ (11),
\]
with inverse-zeta row
\[
1,-1,-1,1.
\]

At bump cost one, exclusion by an allocation containing two repeated parts is impossible. The endpoint sets obtained by grouping the core and adding one \(2\) are
\[
\begin{aligned}
S(p)&=\{(3,3,7),(3,5,5),(5,8),(3,10),(6,7),(13)\},\\
S(3,8)&=\{(5,8),(3,10),(13)\},\\
S(5,6)&=\{(5,8),(6,7),(13)\},\\
S(11)&=\{(13)\}.
\end{aligned}
\]
Their signed combination gives
\[
P_1(p,\cdot)
=\delta_{(3,3,7)}+\delta_{(3,5,5)}-\delta_{(5,8)}.
\]

Definition-based Möbius computation gives
\[
\mu(3,3,7)=1,\qquad
\mu(3,5,5)=1,\qquad
\mu(5,8)=-1.
\]
Hence
\[
\mu(2,3,3,5)=-(1+1-(-1))=-3.
\]
Omitting the strict-merge correction incorrectly gives \(-2\).

### 5. Intersection defect

**PROVED.** All four lower endpoints \(X,A,B,C\) in Theorem 3 have at least two parts. Since
\[
U(A),U(B)\subseteq U(X),
\qquad
U(C)\subseteq U(A)\cap U(B),
\]
inclusion–exclusion and the vanishing upper-set sums give
\[
\sum_E\mu
=\sum_{U(A)\cap U(B)}\mu
=\sum_D\mu.
\]

For the specified example, independent enumeration gives
\[
U(A)\cap U(B)
=\{(4,5,6),(4,11),(5,10),(6,9),(7,8),(15)\},
\]
whereas
\[
U(C)=\{(4,5,6),(4,11),(5,10),(6,9),(15)\}.
\]
Therefore
\[
D=\{(7,8)\},\qquad \sum_E\mu=\mu(7,8)=-1.
\]

## Independent numerical checks

**NUMERICAL, exact integer arithmetic.** My program generates distinct coarsenings by recursively merging pairs of parts and deduplicating the resulting partitions. It then uses
\[
\mu(p)=-\sum_{q>p}\mu(q),
\qquad \mu((n))=1.
\]
No inherited Möbius table or author code was used.

| Check | Independently checked range | Cases | Result |
|---|---|---:|---|
| Möbius computation | All partitions of masses \(1\)–\(20\) | 2,713 | Computed from the definition |
| Möbius computation | All no-ones partitions of masses \(2\)–\(26\) | 2,435 | Computed from the definition; overlaps preceding row |
| Positive-degree rescaling | \(r=1\), \(s\ge2\), total mass \(\le20\) | 1,008 | All zero |
| Positive-degree rescaling | \(r,s\ge2\), \(s\nmid r\), total mass \(\le26\) | 2,651 | All zero |
| Degree-zero dilation | \(s|\lambda|\le26\), \(s\ge2\), \(\lambda\ne\varnothing\) | 536 | All agree |
| Published translated kernels | \(0\le i,j\le20\), masses \(15\)–\(115\) | 441 perturbations; 2,646 incident rows | All cancel |
| Intersection-defect identity | \((2^a,3^b,5^c)\), \(a,b\ge2\), \(c\ge0\), mass \(\le30\) | 91 | All agree |
| Candidate bound | \(a,b\ge0\), \(0<2a+3b\le26\) | 69 | All satisfy \(|m(a,b)|\le3^{a+b}\) |

The positive-degree rescaling checks include exactly **1,854 cases through mass \(20\)** when both \(r=1\) and \(r\ge2\) are included.

The bound sample contains **48 points with \(a,b>0\)** and **16 points with \(a,b\ge3\)**. Representative values are:

| \((a,b)\) | \(m(a,b)\) |
|---|---:|
| \((3,3)\) | \(-3\) |
| \((4,4)\) | \(-8\) |
| \((5,5)\) | \(-18\) |
| \((4,6)\) | \(-22\) |
| \((7,4)\) | \(37\) |
| \((10,2)\) | \(-15\) |

These are finite checks, not an infinite-range proof.

Reproducibility artifacts in the designated working folder:

- Definition-based checker (`referee_check.py`, retained working artifact) and results (`independent_results.json`, retained working artifact).
- Independent kernel search (`kernel_independent.py`, retained working artifact) and result (`independent_kernel.json`, retained working artifact).
- Published-kernel and defect audit (`kernel_audit.py`, retained working artifact) and results (`kernel_audit_results.json`, retained working artifact).

## What I did not verify

- I did not reproduce the full mass-\(60\) identity checks, inherited tables, all 741 reported two-size points, long rows, or diagonal through \(20\).
- I did not independently verify the cited earlier fixed-core bounds, the provenance of the mass-\(15\) perturbation, or the literature-search record.
- I did not establish the conjectural infinite mixed-core norm estimate or any infinite-range exponential bound.
- I did not read `private project summary` or the prohibited author’s working folder, and did not run Lean.
- The requested priority adjustment with `nice` was denied. The numerical command nevertheless completed at ordinary priority; subsequent computations used ordinary priority under the request’s explicit exception.
- No outward writes or novelty claims were made.