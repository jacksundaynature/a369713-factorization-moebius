PROVED: For every fixed integer \(E\ge1\), there is an effectively computable constant \(C_E\) such that \(a(n)\le C_E n^2/\Omega(n)\) whenever \(n>1\) and all prime exponents of \(n\) are at most \(E\). If all exponents are at most \(2\), one can take \(C_2=1\).

- **PROVED:** For every \(n>1\), writing \(K=\Omega(n)\), one has \(a(n)\le K!(K-1)!\).
- **PROVED:** A coefficient-free version for bounded exponents is \(a(n)\le n^{\,2+2\log_2 E}/K\).
- **PROVED:** In particular, \(a((p_1\cdots p_r)^2)\le(p_1\cdots p_r)^4/(2r)\) for arbitrarily many distinct primes.
- **PROVED:** The entire assembly scheme extends by deleting copies of **one fixed prime**, retaining all other prime factors in the cores. Allowed bumps are characterized by consecutive exponents within the same transverse-vector class.
- **PROVED:** For these walks, the weighted bound remains \(\sum_y|W(\nu,y)|6^{-h(\nu,y)}\le14^{d(\nu)}\), with the same constant and no additional dimension factor.
- **PROVED:** Deleting all prime singletons simultaneously does not support the scalar survivor classification. Explicit counterexamples appear below.
- **NUMERICAL:** Independent computations covered 14 exponent patterns and 212 poset elements, including \((4,2),(3,3),(2,2,2)\). All stated packing, assembly, and walk checks passed.
- **CONJECTURE:** A suitable unrestricted bound is \(a(n)\le C^{\Omega(n)}H(n)\), equivalently, up to changing \(C\), an exponential times the multinomial number of prime-factor orderings.
- **EXACT REMAINING GAP:** For unbounded exponents, polynomial bounds for the directional merge corrections and terminal values remain unproved. Neither all \(p^a q^2\) nor all \((pq)^a\) is settled here.
- **COMPUTATIONAL LIMITATION:** The prescribed `nice -n 15` invocation reported a permission error. The planned bulk enumeration was abandoned; only the explicitly listed lightweight checks were subsequently performed.

Throughout, **PROVED** means a complete mathematical argument is supplied below. No Lean verification was performed.

**Notation.** Let
\[
n=\prod_{i=1}^r p_i^{e_i},\qquad K=\sum_i e_i.
\]
Write \(V(e)\) for the multisets of nonzero vectors in \(\mathbb N^r\) summing to \(e\), ordered by grouping vectors and adding within groups. Its top is \(\{e\}\). Thus
\[
\mu_e(x)=\mu_{V(e)}(x,\{e\}),\qquad
a(n)=\sum_{x\in V(e)}|\mu_e(x)|.
\]
The value depends only on the exponent pattern. Set \(a(1)=1\).

For a multiset \(\nu\), let \(\ell(\nu)\) denote its number of vectors and \(d(\nu)\) its number of distinct vectors. Let \(H(n)\) count ordered factorizations into factors greater than one, with \(H(1)=1\).

For source comparisons, **U** denotes `proofs/upper_bounds.md`, and **W** denotes `proofs/walk_bound.md` in the supplied public repository.

**Theorem 1 — A universal chain bound.** For every \(n>1\),
\[
\boxed{a(n)\le K!(K-1)!.}                                      \tag{1}
\]

*Proof.* Label the \(K\) prime-factor occurrences individually, retaining their colors. A set partition of these occurrences determines a vector partition by recording each block’s color-count vector.

Every strict chain in \(V(e)\) ending at its top lifts to a strict chain in the set-partition lattice \(\Pi_K\). Indeed, choose a labeled realization of its first element. At each subsequent step, a grouping witnessing the vector coarsening tells us which current labeled blocks to unite. Strictness is preserved because a strict coarsening reduces the number of blocks.

The chain formula for the Möbius function gives
\[
|\mu_e(x)|\le
\#\{\text{strict chains from }x\text{ to }\{e\}\}.
\]
Summing over \(x\), including the one-element chain at the top, bounds \(a(n)\) by the number of chains in \(\Pi_K\) ending at the top.

There are
\[
\prod_{j=2}^K\binom j2
=\frac{K!(K-1)!}{2^{K-1}}
\]
maximal chains in \(\Pi_K\). Each contains \(2^{K-1}\) subchains containing the top. Every chain ending at the top is one of these subchains, possibly more than once. Consequently their number is at most \(K!(K-1)!\). ∎

The lift is used only to count chains. It does **not** assert that Möbius values survive passage from labeled partitions to vector partitions.

**Theorem 2 — All bounded-exponent families satisfy a polynomial bound.** Fix \(E\ge1\). If \(e_i\le E\) for every \(i\), then
\[
\boxed{
a(n)\le \frac{E^{2K}n^2}{K}
\le \frac{n^{\,2+2\log_2 E}}K.
}                                                               \tag{2}
\]
Moreover, there is an effectively computable \(C_E\), independent of \(n,r,K\), such that
\[
\boxed{a(n)\le C_E\,\frac{n^2}{K}.}                               \tag{3}
\]

*Proof of (2).* List the prime factors with multiplicity:
\[
q_1\le q_2\le\cdots\le q_K.
\]
Because each prime occurs at most \(E\) times, \(j\le E q_j\). Therefore
\[
K!\le E^K\prod_{j=1}^K q_j=E^K n.
\]
Apply (1) in the form \(a(n)\le(K!)^2/K\). Finally, \(2^K\le n\). ∎

*Proof of (3), with an explicit construction of the constant.* We first establish an elementary sparsity estimate for primes.

Choose a finite set \(S\) of primes such that
\[
\delta:=\prod_{p\in S}(1-p^{-1})<\frac1{2E}.
\]
Such a set can be found effectively: take all primes at most \(M=2^{4E}\). The reciprocal finite Euler product includes every term of \(\sum_{m\le M}1/m\), and
\[
\sum_{m\le 2^{4E}}\frac1m\ge1+2E>2E.
\]
Thus this choice has the required property.

Put
\[
Q=\prod_{p\in S}p,\qquad A=|S|+Q,\qquad T=2EA.
\]
Counting integers coprime to \(Q\) in complete blocks of length \(Q\) gives
\[
\pi(x)\le |S|+\delta x+Q\le A+\frac{x}{2E}.
\]
If \(p_j\) denotes the \(j\)-th prime, then
\[
p_j\ge2E(j-A)\ge Ej\qquad(j\ge2A).
\]

The multiplicity restriction implies
\[
q_t\ge p_{\lceil t/E\rceil}.
\]
Hence \(q_t\ge t\) whenever \(t\ge T\). It follows that
\[
\frac{K!}{n}
=\prod_{t=1}^K\frac{t}{q_t}
\le (T-1)!.
\]
Consequently (3) holds with the explicit, although extremely large, constant
\[
C_E=((T-1)!)^2.
\]
No prime number theorem is used. ∎

**Theorem 3 — An explicit quadratic bound for cube-free integers.** If \(n>1\) and every prime exponent is at most two, then
\[
\boxed{a(n)\le \frac{n^2}{\Omega(n)}.}                            \tag{4}
\]

*Proof.* It suffices to prove \(K!\le n\).

Among products of \(K\) primes with each prime used at most twice, the smallest is the product of the first \(K\) entries of
\[
2,2,3,3,5,5,7,7,11,11,\ldots.
\]
Let \(P_s=\prod_{j=1}^s p_j\). We claim
\[
P_s^2\ge(2s)!.
\]
For \(s=0,1,2,3,4\), this follows respectively from
\[
1\ge1,\quad4\ge2,\quad36\ge24,\quad900\ge720,\quad44100\ge40320.
\]
For \(s\ge5\), there are at most \(s-1\) primes at most \(2s\): the candidates are \(2\) and the odd integers from \(3\) to \(2s-1\), and \(9\) is composite. Hence \(p_s\ge2s+1\), so
\[
\frac{P_s^2}{(2s)!}
=
\frac{P_{s-1}^2}{(2s-2)!}
\frac{p_s^2}{(2s-1)(2s)}
\]
preserves the inequality.

For odd \(K=2s+1\), use \(p_{s+1}\ge2s+1\) to obtain
\[
P_s^2p_{s+1}\ge(2s+1)!.
\]
Thus \(n\ge K!\) for every \(K\), and (1) proves (4). ∎

The genuinely additional family here includes
\[
n=p_1^2\cdots p_r^2,\qquad r\ge2,
\]
which has no simple prime factor and is not a prime power. More generally, Theorem 2 covers every family with \(2\le e_i\le E\), with unbounded \(r\).

**The vector core construction.** Two different deletions must be distinguished.

Deleting **all** unit vectors does give a valid packing model. Its cores have no vector of total degree one; their total vector is componentwise at most \(e\). Their missing coordinates determine the deleted units. A grouping of old core vectors into new core bins is feasible precisely when the unused capacities can be filled with those units.

This order identification is **CORRECT**. The scalar classification of its survivors, however, is false; counterexamples are given below.

The useful extension instead fixes a coordinate \(i\), with unit vector \(u_i\), and deletes **only copies of \(u_i\)**.

An \(i\)-core \(\nu\) contains no \(u_i\) and satisfies
\[
\sum_{v\in\nu}v_j=e_j\quad(j\ne i),\qquad
s_i(\nu):=\sum_{v\in\nu}v_i\le e_i.
\]
Define
\[
m_i(\nu)=e_i-s_i(\nu),\qquad
c_{e,i}(\nu)=\mu_e\bigl(\nu\sqcup u_i^{m_i(\nu)}\bigr).
\]
Deleting \(u_i\)'s is an order isomorphism onto these cores under coordinatewise packing. Equality of the total transverse coordinates forces every bin’s transverse capacity to be filled exactly.

In the following assembly statements assume \(r\ge2\). Then every \(i\)-core is nonempty, avoiding the scalar empty-core exception.

Write a vector as \((a,b)\), where \(a\) is its \(i\)-th coordinate and \(b\) is its vector of remaining coordinates. Call the vectors with the same \(b\) a **fiber**. In the pure fiber \(b=0\), core values satisfy \(a\ge2\); other fibers allow \(a=0\).

**Lemma 4 — Directional survivors and the allowed rule.** A directional unit bump replaces a nonempty selection of core vectors \(v\) by \(v+u_i\), using at most the available \(m_i(\nu)\) units. Within identical-vector blocks, select a canonical suffix.

For such a bump \(\nu\to z\),
\[
\boxed{
\nu\sqcup\{2u_i\}\le^*z
\iff
\text{two bumped vectors have the same }b
\text{ and consecutive }a\text{-values}.
}                                                               \tag{5}
\]
Call the bump **allowed** when the right-hand condition does not occur.

Moreover, if \(m_i(\nu)\ge2\), every strict coarsening surviving the auxiliary element
\[
A_i(\nu)=\nu\sqcup\{2u_i\}
\]
has at most \(\ell(\nu)\) core vectors. Those with exactly \(\ell(\nu)\) vectors are precisely the allowed directional unit bumps.

*Proof of the survivor classification.* A target core bin receiving no original core vector consists only of added \(u_i\)'s. Since it is a core bin, it contains at least two, and therefore accommodates the extra \(2u_i\). Such a target lies above \(A_i(\nu)\).

A survivor consequently has at most \(\ell(\nu)\) bins. In the equal-length case each bin receives exactly one original core vector. If any receives two added units, it again accommodates \(2u_i\). Thus every increment is zero or one.

*Proof of (5).* First consider a nonpure fiber. In any packing into \(z\), every nonpure bin must receive a nonpure original vector. The numbers of nonpure bins and original nonpure vectors are equal, so each such bin receives exactly one. Exact transverse filling then forces that vector to belong to the same fiber as the bin.

Inside one fiber, sort the original \(i\)-coordinates:
\[
a_1\le\cdots\le a_l.
\]
The bumped capacities are \(r_j=a_j+\epsilon_j\), still sorted.

A bijective matching of these items into these bins has a bin with slack at least two **if and only if** consecutive original values were both bumped. For necessity, suppose item \(a_s\) is assigned to bin \(r_t\ge a_s+2\). Then \(t>s\). For every \(s<j\le t\), one must have
\[
a_j\le r_{j-1};
\]
otherwise the items indexed \(j,\ldots,l\) require all bins indexed \(j,\ldots,l\), one of which is already occupied by \(a_s\). Thus the run from \(a_s\) to \(r_t\) crosses two successive integer levels, and each crossing requires a bumped original value. These are consecutive values. Conversely, for bumped values \(a,a+1\), interchange their destinations: put the \(a+1\) item into the \(a+1\) bin and the \(a\) item into the \(a+2\) bin, creating slack two.

Therefore, if no fiber contains consecutive bumped values, no nonpure bin can receive either \(2u_i\) or any original pure core vector, since both have \(i\)-coordinate at least two.

The remaining pure items must pack into the pure bins. Here all original sizes are at least two, and the scalar argument applies: a largest item \(L\) occupies its bin alone because capacities are at most \(L+1\). Remove a corresponding bumped or unbumped \(L\)-item and bin. The only exceptional case requires bumped values \(L-1,L\), which are forbidden by assumption. Repetition reduces to equal items of size two, where an extra two cannot fit.

Conversely, consecutive bumped values in any fiber permit the interchange described above, with \(2u_i\) occupying the resulting slack. ∎

Thus “consecutive sizes” becomes **consecutive exponents within a fixed transverse fiber**, not consecutive total degrees.

**Lemma 5 — Directional assembly.** Call an \(i\)-core terminal if \(m_i(\nu)\le1\). For a nonterminal core define the signed merge correction
\[
M_{e,i}(\nu)=
\sum_{\substack{\nu<^*z<^*\{e\}\\
A_i(\nu)\not\le^*z\\
\ell(z)<\ell(\nu)}}c_{e,i}(z).
\]
Then
\[
c_{e,i}(\nu)
=
-\sum_{\nu\to z\ {\rm allowed}}c_{e,i}(z)-M_{e,i}(\nu).           \tag{6}
\]

Let \(W_{e,i}(\nu,y)\) be the signed sum \(\sum(-1)^t\) over allowed bump walks from \(\nu\) to \(y\), with every nonfinal state nonterminal. The empty walk contributes one. Then
\[
\boxed{
c_{e,i}(\nu)=
-\sum_{y\ {\rm nonterminal}}W_{e,i}(\nu,y)M_{e,i}(y)
+\sum_{z\ {\rm terminal}}W_{e,i}(\nu,z)c_{e,i}(z).
}                                                               \tag{7}
\]

*Proof.* For nonterminal \(\nu\),
\[
\nu<^*A_i(\nu)<^*\{e\}.
\]
Subtract the upper Möbius-column identities at \(\nu\) and \(A_i(\nu)\). Lemma 4 classifies the surviving terms, giving (6). Every bump strictly increases \(s_i\), so recursively substituting (6) terminates and gives (7). ∎

This is the precise vector analogue of U:175–193.

**Theorem 6 — The same weighted walk bound.** Put
\[
C_x=1+\frac1{x-1}+x^2,\qquad x>1.
\]
For \(R>C_x\), every directional core \(\nu\) satisfies
\[
\boxed{
\sum_y |W_{e,i}(\nu,y)|
 R^{-\left(s_i(y)-s_i(\nu)\right)}
\le
\left(\frac{x(R+1)}{R-C_x}\right)^{d(\nu)}.
}                                                               \tag{8}
\]
In particular,
\[
\boxed{
\sum_y |W_{e,i}(\nu,y)|6^{-\left(s_i(y)-s_i(\nu)\right)}
\le14^{d(\nu)}.
}                                                               \tag{9}
\]

*Proof.* Order the fibers arbitrarily but keep each fiber contiguous; within each fiber order particles by their \(i\)-coordinates. Bumps preserve this order.

First remove the terminal restriction. On walks apply the following first-available-operation rule:

1. Split a nonsingleton step \(E\) into \(\{\max E\}\), followed by \(E\setminus\{\max E\}\).
2. Merge consecutive steps \(\{j\},E\), where \(j>\max E\), if their union is allowed.

Splitting preserves the canonical suffix condition and allowedness. Merging reverses splitting.

The only possible interference after a split is with the preceding singleton \(j'\). If its union with the old \(E\) was forbidden, some \(i'\in E\) belongs to the same fiber as \(j'\) and has value one smaller. If \(j'>\max E\), contiguity of fibers forces \(i=\max E\) into that same fiber. Its value lies between those of \(i'\) and \(j'\). Either it equals the value at \(i'\), making \(\{j',i\}\) forbidden, or it equals the value at \(j'\), making \(E\) itself forbidden. Thus no earlier operation appears.

After a merge, any newly available preceding merge would imply that the preceding pair of singleton steps was already mergeable. This also contradicts the first-operation rule. Hence the rule is a sign-reversing involution.

The surviving walks have only singleton steps. A descent \(j\to i<j\) can survive only when the particles lie in the same fiber and their values before the \(j\)-move are consecutive. The descending target is the unique eligible block top in that fiber.

Let \(b\) count the block tops above the previously moved index, initially \(b=d(\nu)\), and give a state weight \(x^b\). A repeat preserves \(b\); ascent to the \(t\)-th higher block top changes it to \(b-t\); the unique possible descent increases it by at most two. Consequently
\[
\sum_{\text{next states}}x^{b'}
\le
\left(1+\sum_{t\ge1}x^{-t}+x^2\right)x^b
=C_xx^b.
\]
If \(A_h\) is the sum of the absolute unrestricted walk coefficients after total increase \(h\), then
\[
A_h\le x^{d(\nu)}C_x^h.                                        \tag{10}
\]

Set \(H=m_i(\nu)\). Below final increase \(H\), terminal truncation changes nothing. At increase \(H\), the excluded walks are exactly those passing through increase \(H-1\) and then making a singleton step. Therefore
\[
W_{e,i}(\nu,z)
=
W_\infty(\nu,z)
+\sum_{\substack{s_i(u)=e_i-1\\u\to z\ {\rm singleton}}}
 W_\infty(\nu,u).                                               \tag{11}
\]
There are at most \(d(\nu)+h\) distinct vectors after increase \(h\).

For \(H\ge2\), writing \(d=d(\nu)\) and \(q=C_x/R<1\), equations (10)–(11) give
\[
\sum_y|W_{e,i}(\nu,y)|R^{-h}
\le
x^d\left[
\frac1{1-q}+
\frac1R\left(d+\frac q{1-q}\right)
\right].
\]
Here we used \(h q^h\le q/(1-q)\). The bracket is \(a+bd\), with \(a\ge1\), \(b=1/R\), and
\[
a+b=\frac{R+1}{R-C_x}.
\]
For integer \(d\ge1\), \(a+bd\le(a+b)^d\), proving (8). If \(H\le1\), only the empty walk remains. An empty core also has only its empty walk.

Taking \(x=3/2\), \(C_x=21/4\), and \(R=6\) gives (9). ∎

This extends W:36–40 and its repaired involution proof. The necessary additional ordering rule is that each transverse fiber occupy a contiguous interval of particle indices.

**Exact counterexamples to other extensions.**

**WRONG: simultaneous deletion preserves the scalar survivor classification.** Take
\[
u=(1,0),\quad v=(0,1),\quad e=2u+v.
\]
The all-unit core of \(x=\{u,u,v\}\) is empty. Choose the auxiliary factorization
\[
A=\{2u,v\}.
\]
The strict coarsening
\[
z=\{u,u+v\}
\]
does not lie above \(A\), although its all-unit core has one part. Moreover, \(\mu_e(z)=-1\), so this is a nonzero surviving contribution.

The exact failing line is U:32, specifically “then \(y\ge A\)”: a newly formed bin containing differently colored units need not accommodate the selected pair \(2u\). Consequently U:33 and the fewer-core-parts interpretation of the merge correction do not extend under simultaneous deletion.

**WRONG: one auxiliary pair bounds all coordinate increments by one.** Let the all-unit core be \(\nu=\{u+v\}\), with total vector \(e=3u+4v\). The core
\[
z=\{u+4v\}
\]
is a coarsening after filling its three additional \(v\)-units, but
\[
\nu\sqcup\{2u\}\not\le^*z.
\]
It has the same core length and an increment of three in the other coordinate. Thus it is neither a unit bump nor a fewer-part correction.

**WRONG: consecutive total degrees characterize forbidden directional bumps.** For bumps in direction \(u\), take
\[
\nu=\{2u,3v\},\qquad z=\{3u,u+3v\}.
\]
The two bumped total degrees are consecutive, \(2,3\), yet
\[
\nu\sqcup\{2u\}\not\le^*z.
\]
The bump is allowed because the two vectors belong to different transverse fibers.

**WRONG: arbitrary global ordering preserves the involution.** Order
\[
v,\quad 2v,\quad u+v
\]
by total degree, with the indicated tie order. Consider steps
\[
\{3\},\quad\{1,2\}.
\]
Both are allowed. Their union is forbidden because particles \(1,3\) are consecutive in the same fiber. Splitting the second step at its maximum produces
\[
\{3\},\quad\{2\},\quad\{1\},
\]
after which the first two steps can merge. The first available position has changed, so the rule is not an involution with this ordering. Contiguous fiber ordering repairs exactly this problem.

**CORRECT:** the abstract A-trick and finite unrolling remain valid in any finite poset. What fails in the examples is the proposed identification of its edges and residual terms.

**The appropriate conjectural scale.** Define the prime-color shuffle count
\[
\operatorname{Sh}(e)=\frac{K!}{e_1!\cdots e_r!}.
\]
Then
\[
\boxed{
\operatorname{Sh}(e)\le H(n)\le2^{K-1}\operatorname{Sh}(e).
}                                                               \tag{12}
\]

The first inequality counts ordered factorizations entirely into primes. For the second, every ordered factorization can be obtained by taking a word of the prime factors and cutting at some subset of its \(K-1\) gaps.

Thus the following two assertions are equivalent after changing the exponential constant:
\[
\exists C\ge1\quad a(n)\le C^K H(n),                             \tag{13}
\]
\[
\exists D\ge1\quad a(n)\le D^K\operatorname{Sh}(e).               \tag{14}
\]
These are **CONJECTURES**, not consequences of the walk theorem.

They retain the required color cost. A dimension-independent \(C^K\), or any fixed power of \(\tau(n)\), is impossible: for squarefree \(n\), the bottom Möbius value is \((r-1)!\), whereas \(K=r\) and \(\tau(n)=2^r\).

For completeness, let \(\rho>1\) be the root of \(\zeta(\rho)=2\). The ordered-factorization recurrence proves
\[
H(n)\le n^\rho:
\]
assuming the estimate for proper divisors,
\[
H(n)
=\sum_{\substack{d\mid n\\d<n}}H(d)
\le n^\rho\sum_{\substack{j\mid n\\j>1}}j^{-\rho}
\le n^\rho.
\]
Hence (13) would imply
\[
a(n)\le n^{\,\rho+\log_2 C}.
\]

The earlier color-transfer proposal remains a concrete sufficient statement:
\[
\boxed{
a(n)\le\operatorname{Sh}(e)\,S(K).
}                                                               \tag{CT}
\]
It is unproved here. Together with \(S(K)\le B^K\), it would give exponent \(\rho+\log_2 B\).

An explicitly product-shaped alternative is
\[
\boxed{
\exists D\ge1\quad
a(n)\le D^K\operatorname{Sh}(e)\prod_i S(e_i)
\quad\text{for all }e.
}                                                               \tag{PT}
\]
If (PT) and \(S(k)\le B^k\) hold, then
\[
a(n)\le (DB)^K H(n)\le n^{\,\rho+\log_2(DB)}.
\]
This implication is **PROVED**; (PT) itself is **CONJECTURAL**.

The version of (PT) with \(D=1\) is **WRONG**. For five distinct primes,
\[
a(n)=\sum_{\ell=1}^5
\left\{\!\!\begin{matrix}5\\\ell\end{matrix}\!\!\right\}(\ell-1)!
=1+15+50+60+24=150,
\]
whereas \(\operatorname{Sh}(e)\prod_iS(e_i)=5!=120\).

**Numerical verification from the definition.** The fresh computations used no supplied Möbius tables or author code.

The enumerator generates vector partitions. For each partition \(x\), it generates every distinct partition obtained by merging a pair of parts. Processing by increasing number of parts gives the strict upper set
\[
U(x)=\bigcup_{y\text{ a pair merge of }x}\bigl(\{y\}\cup U(y)\bigr).
\]
It then computes
\[
\mu_e(\{e\})=1,\qquad
\mu_e(x)=-\sum_{y\in U(x)}\mu_e(y).
\]
An independent recursive bin-packing routine checks the order comparisons directly.

| Exponent pattern \(e\) | \(|V(e)|\) | \(a(n)\) | \(H(n)\) | Bottom Möbius value |
|---|---:|---:|---:|---:|
| \((1)\) | 1 | 1 | 1 | 1 |
| \((2)\) | 2 | 2 | 2 | \(-1\) |
| \((3)\) | 3 | 2 | 4 | 0 |
| \((4)\) | 5 | 4 | 8 | 0 |
| \((5)\) | 7 | 6 | 16 | 0 |
| \((6)\) | 11 | 10 | 32 | 0 |
| \((1,1)\) | 2 | 2 | 3 | \(-1\) |
| \((2,1)\) | 4 | 4 | 8 | 1 |
| \((2,2)\) | 9 | 10 | 26 | \(-1\) |
| \((3,2)\) | 16 | 24 | 76 | 2 |
| \((4,2)\) | 29 | 56 | 208 | \(-3\) |
| \((3,3)\) | 31 | 66 | 252 | \(-3\) |
| \((2,2,1)\) | 26 | 52 | 176 | 6 |
| \((2,2,2)\) | 66 | 202 | 818 | \(-16\) |

Across exactly these patterns:

- 3,594 direct order comparisons agreed with pair-merge reachability.
- 473 bump-packing tests agreed with the fiber criterion (5).
- 82 nonempty, nonterminal core recurrences satisfied (6).
- 481 nonempty core/coordinate cases satisfied both assembly (7) and the weighted bound (9), using exact rational arithmetic.
- The largest normalized walk quantity was \(223/2592<1\).
- The chain bound and (CT) held for all 14 patterns.

The simple-prime checks include \(a(p^2q)=4=2H(p^2)\) and
\[
a(p^2q^2r)=52=2H(p^2q^2).
\]
These are checks of a known formula, not new theorems.

For a compact hand-auditable example, the nine values for \(e=(2,2)\) are:

| Vector partition | \(\mu_e\) |
|---|---:|
| \(\{(2,2)\}\) | 1 |
| \(\{(1,0),(1,2)\}\) | \(-1\) |
| \(\{(2,0),(0,2)\}\) | \(-1\) |
| \(\{(0,1),(2,1)\}\) | \(-1\) |
| \(\{(1,1),(1,1)\}\) | \(-1\) |
| \(\{(1,0),(1,0),(0,2)\}\) | 1 |
| \(\{(1,0),(0,1),(1,1)\}\) | 2 |
| \(\{(2,0),(0,1),(0,1)\}\) | 1 |
| \(\{(1,0),(1,0),(0,1),(0,1)\}\) | \(-1\) |

Their absolute sum is \(10\).

Reproduction files in the assigned working folder are `vector_check.py`, `check_lemmas.py`, and `small_checks.json`. The intended bulk sweep through \(K=9\) was not completed: `nice` reported `setpriority: Operation not permitted`. A separate Python 3.9 compatibility error involving `int.bit_count()` was repaired. The bulk job was not rerun; the numerical claims above concern only the listed lightweight calculations.

**The exact remaining assembly gap.** For \(r\ge2\), define
\[
B_{e,i}=
\max\left(
\max_{\nu\ {\rm nonterminal}}|M_{e,i}(\nu)|,\ 
\max_{\nu\ {\rm terminal}}|c_{e,i}(\nu)|
\right).
\]
The top contributes one, so \(B_{e,i}\ge1\). Assembly and (9) imply
\[
|c_{e,i}(\nu)|
\le14^{d(\nu)}6^{m_i(\nu)}B_{e,i}.
\]
Every distinct core vector consumes at least one prime occurrence. Therefore
\[
d(\nu)+m_i(\nu)\le K,
\]
and hence
\[
\boxed{
B_{e,i}\le a(n)\le H(n)\,14^K B_{e,i}
\le n^{\,\rho+\log_2 14}B_{e,i}.
}                                                               \tag{15}
\]
The first inequality follows because a merge correction is a signed sum over a subset of the same Möbius column.

Consequently, for integers with at least two distinct prime factors, the following residual assertion is necessary and sufficient for a uniform polynomial bound:
\[
\boxed{
\exists b\ge0\ \forall n\text{ with }\omega(n)\ge2:
\quad \min_{1\le i\le r}B_{e,i}\le n^b.
}                                                               \tag{R}
\]
Necessity follows from \(B_{e,i}\le a(n)\); sufficiency follows from (15).

The exact unsupported step would be asserting (R), or asserting (CT)/(PT), without a new cancellation argument. The walk bound supplies none of these estimates. Terminal cores already include every factorization with no singleton copy of the chosen prime, so they retain a substantial portion of the original problem.

Theorem 2 proves (R) on every bounded-exponent family. It does not give a uniform exponent as \(E\to\infty\). Thus the remaining unrestricted problem includes prime powers and mixed patterns with unbounded exponents.

**Prior-work and scope audit.** The search audit was completed on **2026-12-06 at 20:21:23 JST**, using the system clock.

- Read the requested scalar assembly and walk proofs, ANS-073, and the specified referee report. The directional construction retains the repaired involution argument.
- Read [Mirzavaziri–Yaqubi, *The Möbius function of factorizations with a simple prime factor*](https://arxiv.org/html/2611.18194v1). Its simple-prime formula and listed bottom values are prior work.
- Searched GitHub pull requests for `a369713` in `lefttosolve2/open-math-agents`; found the statement registration and reductions [R1](https://github.com/lefttosolve2/open-math-agents/pull/142845) and [R2](https://github.com/lefttosolve2/open-math-agents/pull/152491). Inspected the relevant declarations from the local `upstream/main` versions.
- Searched `the-omega-institute/trureturing` for `A369713`; that query returned no matches.
- Searched for `A369713 bounded exponents`, `A369713 cube-free`, and related multiset-partition chain bounds. No matching bounded-exponent theorem was found in those searches. Direct retrieval of the OEIS entry failed.

These limited searches do not establish worldwide novelty. The bounded-exponent results and directional walk extension are proved independently in this document. The prohibited state file and terminal-values task material were not read, and no outward writes were made.