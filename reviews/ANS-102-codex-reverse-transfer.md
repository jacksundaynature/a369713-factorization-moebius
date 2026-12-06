PROVED: The third-row symmetry \(m(a,3)=m(3,a)\), a reverse transfer, and exponential bounds in the regions \(\min(a,b)^2\le\max(a,b)\); the uniform amplitude bound and \(T_0(n)\le D^n\) remain unresolved.

- **PROVED:** The transfer construction extends from a repeated minimum part to any indecomposable generator of the additive semigroup containing the parts.
- **PROVED:** For \(r<s\), \(r\nmid s\), and \(a,b\ge1\),
  \[
  |\mu(r^a,s^b)|\le\min\{D_b(R)R^a,D_a(R)R^b\}\qquad(R>3),
  \]
  with the same explicitly defined constants in both directions.
- **PROVED:** The third-row symmetry is a genuine transfer identity, valid for every \(a\ge0\).
- **NUMERICAL, exact:** General transposition symmetry is false:
  \[
  m(5,8)=50,\qquad m(8,5)=47.
  \]
- **PROVED:** The existing amplitude majorant satisfies
  \[
  D_j(R)\le 2^{j-1}(j!)^2
  \left(\frac{R+1}{R-3}\right)^{(j(j+1)-2)/2}.
  \]
  Consequently,
  \[
  |\mu(p,r^a)|\le4^j(j!)^2(4j+3)^a
  \]
  for an admissible \(j\)-part core.
- **PROVED:** In particular, \(|m(a,b)|\le40^{a+b}\) whenever \(\min(a,b)^2\le\max(a,b)\).
- **PROVED:** Mass-preserving Möbius inversion has only two nonzero entries in its row at an equal core. Its cancellation produces the two-size identity, but leaves mixed cores of the same length.
- **PROVED:** A uniform exponential bound depending only on arbitrary core length is impossible: suitable \(j\)-part cores have Möbius value \((-1)^{j-1}(j-1)!\).
- **NUMERICAL:** Independently computed all \(966,466\) partitions without ones of masses \(2\) through \(60\), including all \(330\) two-size points in that range. All \(308\) comparisons with inherited data agree.
- **NUMERICAL:** The general two-size cancellation identity passed \(6,299\) definition-based checks. Reverse-transfer and same-length tests passed \(3,082\) and \(9,482\) checks, respectively.
- **EXACT REMAINING GAP:** No estimate exponential in \(b\) is obtained for the signed strict-merge amplitudes at the initial core \(3^b\). The bounds below remain superexponential on the diagonal. No extension proving the general terminal bound is claimed.

---

**1. Definitions and the exact amplitude recursion**

For a nonempty integer partition \(p\), let
\[
\mu(p)=\mu_{P_{|p|}}\bigl(p,(|p|)\bigr),
\]
where \(P_n\) is ordered by grouping parts and replacing each group by its sum. Thus
\[
\mu((n))=1,\qquad
\mu(p)=-\sum_{q>p}\mu(q).
\tag{1}
\]
Every distinct endpoint partition is counted once.

Write
\[
m(a,b)=\mu(2^a,3^b).
\]
Only for generating functions, set \(m(0,0)=0\).

The appropriate general setting for the transfer is the following. Let \(\mathcal S\) be an additive semigroup of positive integers, and let \(u\in\mathcal S\) be **indecomposable**: it is not a sum of two elements of \(\mathcal S\). For a nonempty core \(p\) with entries in \(\mathcal S\setminus\{u\}\), define
\[
F_p^{(u)}(x)=\sum_{a\ge0}\mu(p,u^a)x^a.
\]

Construct \(\mathcal R_u(p)\) by:

1. Grouping the core occurrences into nonempty blocks.
2. Adding zero or one \(u\) to each block sum.
3. Deduplicating the resulting pairs \((q,h)\), where \(h\) is the number of additions.
4. Removing \((q,h)\) if an alternative assignment of the original cores to the bins of \(q\), allowing empty bins, leaves nonnegative multiples of \(u\), with at least one residual at least \(2u\).

Then
\[
\boxed{\sum_{(q,h)\in\mathcal R_u(p)}x^hF_q^{(u)}(x)
=\mathbf1_{\{\ell(p)=1\}}.}
\tag{2}
\]

**Proof.** For \(a\ge2\), subtract the upper-ideal identities for
\[
(p,u^a),\qquad (p,2u,u^{a-2}).
\]
A surviving endpoint cannot admit a grouping with two original \(u\)'s in one bin. Every bin of size \(u\) must be a singleton original \(u\), by indecomposability. Every other bin therefore contains core occurrences and at most one original \(u\). Membership in the removed upper ideal is precisely the alternative-assignment test above.

At \(a=0,1\), the same expression is the complete upper-ideal sum, giving the stated boundary term. Grouping or bumping cores cannot produce \(u\), so the state class is closed. ∎

For a singleton core, (2) gives
\[
F_{(v)}^{(u)}+xF_{(v+u)}^{(u)}=1.
\]
Induction on the coefficient index yields
\[
F_{(v)}^{(u)}=\frac1{1+x}.
\tag{3}
\]

Let \(F_j\) denote the vector indexed by all admissible cores of length \(j\). Separate (2) into the same-length operator \(K_j\) and strict-merge operators \(M_{j\ell}\):
\[
K_jF_j=-\sum_{\ell<j}M_{j\ell}F_\ell,\qquad j\ge2.
\tag{4}
\]
An entry of \(M_{j\ell}\) is \(x^h\) for a retained endpoint of bump cost \(h\), and zero otherwise. Deduplication is part of this definition.

Putting \(H_j=K_j^{-1}\), the exact amplitude recursion is
\[
\boxed{
F_j=-H_j\sum_{\ell<j}M_{j\ell}F_\ell.
}
\tag{5}
\]
Equivalently, for \(b\ge2\),
\[
F_b=
\sum_{b=j_0>j_1>\cdots>j_k=1}
(-1)^k
H_{j_0}M_{j_0j_1}H_{j_1}\cdots
M_{j_{k-1}1}F_1.
\tag{6}
\]
This is finite in the sequence of core lengths and coefficientwise finite in the positions. It records exactly where cancellation between different merge histories is needed.

---

**2. The reverse transfer**

The hypothesis “every core exceeds the repeated part” in ANS-098 can be weakened to the semigroup hypothesis used above.

The same-length survival criterion also extends:

> Within each residue class modulo \(u\), the occupied bump sites must contain no two consecutive sites.

Here sites are quotient coordinates in that residue class.

**Proof of the extension.** A same-length candidate has the same number of nonzero-residue bins as the source has nonzero-residue cores. Every such bin needs a nonzero-residue core. Hence each receives exactly one, of matching residue, and none remain available for zero-residue bins.

Within a residue class, the number crossing each site boundary is determined by the source and target occupancies. Nonconsecutive crossed boundaries force every assigned displacement to be at most one site. Consequently a nonzero-residue bin has residual at most \(u\), too small to receive a zero-residue core: every such core is at least \(2u\), since the core \(u\) is excluded.

For the remaining zero-residue subsystem, divide by \(u\). All cores are at least two. Cut at unbumped boundaries and process components from largest to smallest. A component contains one site or two adjacent sites. If its smallest site is \(s\), its capacities are at most \(s+1<2s\), forcing its input cores into distinct bins. This proves bijectivity and excludes a residual of two sites.

Conversely, bumps at consecutive sites permit exchanging two recipients, producing displacements \(2,0\). Such a candidate fails the alternative-assignment test. ∎

The homogeneous inverse theorem of ANS-098, Theorems 3–4, therefore applies unchanged:
\[
H_j(p,q)=(-x)^hN(p,q),\qquad
N(p,q)\ge0,\qquad N(p,q)\le3^h,
\tag{7}
\]
where \(h=(|q|-|p|)/u\). In particular,
\[
\sum_{\substack{q\\\text{cost}=h}}N(p,q)
\le3^h\binom{h+j-1}{j-1},
\]
and
\[
\boxed{
\sum_{h,q}N(p,q)R^{-h}\le(1-3/R)^{-j}\qquad(R>3).
}
\tag{8}
\]
The extension above checks the additional hypotheses needed for using that established homogeneous theorem when some cores are smaller than \(u\).

Define
\[
D_1(R)=1,\qquad
D_j(R)=(1-3/R)^{-j}
\sum_{\ell=1}^{j-1}S(j,\ell)(1+R^{-1})^\ell D_\ell(R),
\tag{9}
\]
where \(S(j,\ell)\) is a Stirling number of the second kind.

A strict \(j\)-to-\(\ell\) merge with \(t\) bumps has at most
\[
S(j,\ell)\binom{\ell}{t}
\]
candidate endpoints. Applying induction in \(\ell\), followed by (8), proves
\[
\boxed{|\mu(p,u^a)|\le D_j(R)R^a.}
\tag{10}
\]

Now take \(\mathcal S=\langle r,s\rangle\), \(r<s\). The smaller generator \(r\) is indecomposable. The larger generator \(s\) is indecomposable exactly when \(r\nmid s\). Thus, when \(r\nmid s\),
\[
\boxed{
|\mu(r^a,s^b)|
\le\min\{D_b(R)R^a,D_a(R)R^b\},
\qquad a,b\ge1.
}
\tag{11}
\]

In particular, this supplies the requested reverse transfer for \((2,3)\). When \(r\mid s\), the forward bound remains valid, but this proof does not supply the reverse one.

Pure boundaries require no \(D_0\):
\[
\mu(u)=1,\quad \mu(u^2)=-1,\quad \mu(u^k)=0\quad(k\ge3).
\tag{12}
\]
For the last assertion, every strict coarsening of \(u^k\) lies above the unique atom \((2u,u^{k-2})\), whose upper-ideal sum is zero.

---

**3. The third-row symmetry is exact; general symmetry is false**

**Theorem.**
\[
\boxed{m(a,3)=m(3,a)\qquad(a\ge0).}
\tag{13}
\]

**Proof.** Compare the systems
\[
(c,u)=(3,2),\qquad(c,u)=(2,3),
\]
starting from three cores equal to \(c\). During same-length transfer, identify the corresponding states
\[
(c+uk_1,c+uk_2,c+uk_3),
\qquad 0\le k_1\le k_2\le k_3.
\]
Their homogeneous operators coincide by the capacity-boundary criterion.

Put \(K=k_1+k_2+k_3\). Every strict two-core candidate comes from selecting a singleton index \(i\) and bits \(\varepsilon,\delta\in\{0,1\}\):
\[
\bigl(c+u(k_i+\varepsilon),\;
2c+u(K-k_i+\delta)\bigr).
\tag{14}
\]
In both systems, \(c\) and \(2c\) have distinct residues modulo \(u\). Consequently the pair
\[
(k_i+\varepsilon,\;K-k_i+\delta)
\]
determines the endpoint, with identical deduplication in the two systems.

An alternative assignment with singleton index \(\ell\) has residuals, measured in units of \(u\),
\[
k_i+\varepsilon-k_\ell,\qquad
k_\ell-k_i+\delta.
\tag{15}
\]
Its legality and the existence of a residual at least two are therefore identical in the two systems.

These are all possible assignments. Putting all three cores into the pair bin is excluded by residues. Putting all three into the singleton bin is excluded by capacity: the other two input cores total at least \(2c>u\), whereas that bin received at most one additional \(u\). Empty-bin alternatives are thereby covered as well.

For two cores in distinct residue classes, the homogeneous operator is
\[
(I+xT_1)(I+xT_2),
\]
and the one-core contribution is \(1\). Hence coefficient induction gives
\[
F_{\text{two distinct residues}}=-\frac1{(1+x)^2}.
\tag{16}
\]
Every retained two-core endpoint in (14) therefore has the same generating function in both systems. The strict one-core contribution is also identical, namely
\[
(1+x)\frac1{1+x}=1.
\]
Thus the complete forcing vectors agree. Inverting the identical homogeneous operators proves equality of the initial three-core series. ∎

The correspondence breaks at four cores. A three-core block and a singleton have equal residues in the repeated-two system, but different residues in the repeated-three system.

**Exact numerical counterexamples:**
\[
\begin{array}{c|r|r}
(a,b)&m(a,b)&m(b,a)\\ \hline
(5,8)&50&47\\
(4,12)&-244&-242
\end{array}
\tag{17}
\]
Both were independently recomputed by upper-interval inversion with arbitrary-precision integers. The respective interval sizes are \(1226,1064,3559,2650\).

The complete independent check of positive unequal pairs with \(a+b\le13\) finds its first failure at \((5,8)\). The broader identity suggested in the reverse-transfer request, line 21, therefore needs a nonzero correction. No correction formula with an exponentially controlled remainder is established here.

---

**4. Exact mass-preserving cancellation**

Write the complete operator in (2) as
\[
A(x)=Z+B(x),
\]
where \(Z=A(0)\). At zero bump cost, the endpoints are exactly the ordinary coarsenings of the core. Therefore
\[
Z(p,q)=\mathbf1_{\{p\le q\}},
\]
and, on each finite fixed-mass block,
\[
U:=Z^{-1},\qquad U(p,q)=\mu_{P_{|p|}}(p,q).
\]

The full equation becomes
\[
\boxed{F=c-UBF,\qquad c(p)=\mu(p).}
\tag{18}
\]
Indeed, \(c=Ue\), where \(e\) is the indicator of singleton cores.

Writing
\[
UB(x)=\sum_{h\ge1}x^hP_h,\qquad
f_a(p)=\mu(p,u^a),
\]
gives the exact positive-cost recursion
\[
\boxed{
f_0=c,\qquad
f_a=-\sum_{h=1}^aP_hf_{a-h}\quad(a\ge1).
}
\tag{19}
\]
Explicitly,
\[
P_h(p,q)=
\sum_{z\ge p}\mu_{P_{|p|}}(p,z)\,
\mathbf1_{\{(q,h)\in\mathcal R_u(z)\}}.
\tag{20}
\]
All sums are coefficientwise finite: at coefficient \(a\), no mass exceeds \(|p|+ua\).

**Sparse equal-core row.** For \(p=s^b\), \(b\ge2\), put
\[
v=(2s,s^{b-2}).
\]
Then
\[
\boxed{
U(p,p)=1,\quad U(p,v)=-1,\quad
U(p,q)=0\text{ otherwise}.
}
\tag{21}
\]

**Proof.** Every strict coarsening of \(p\) has a group containing two original \(s\)'s, so it lies above \(v\). The displayed row has cumulative sum one at \(p\), and zero at every strict coarsening. This characterizes the inverse-zeta row. ∎

Thus the first mass-preserving inversion at an equal core is harmless. The problem begins after positive-cost transitions create nonuniform cores.

For \((u,s)=(2,3)\), subtracting the survivor equations at \(3^b\) and \((6,3^{b-2})\) gives
\[
\boxed{
\sum_{h=0}^b x^h
F_{(3^{b-h},5^h)}^{(2)}(x)=c_b,
}
\tag{22}
\]
where
\[
c_1=1,\qquad c_2=-1,\qquad c_b=0\quad(b\ge3).
\]

Here is the endpoint cancellation explicitly. A candidate from \(3^b\) has bins
\[
3k_i+2\varepsilon_i,\qquad k_i\ge1,\quad
\varepsilon_i\in\{0,1\}.
\]
In an alternative assignment,
\[
3k_i+2\varepsilon_i=3k_i'+2t_i
\]
forces \(t_i\equiv\varepsilon_i\pmod3\), hence \(t_i\ge\varepsilon_i\). Since their totals agree, equality holds in every bin. All these candidates survive.

The candidates from \((6,3^{b-2})\) are precisely those with some \(k_i\ge2\). They cancel, leaving only \(k_i=1\) for every bin, which gives (22).

The remaining endpoints \((3^{b-h},5^h)\) still have **\(b\) cores**. Therefore this cancellation does not yield an induction reducing \(b\).

---

**5. The two-size identity for arbitrary distinct sizes**

For all distinct positive integers \(r,s\) and all \(a,b\ge1\),
\[
\boxed{
\sum_{t=0}^{\min(a,b)}
\mu(r^{a-t},s^{b-t},(r+s)^t)=0.
}
\tag{23}
\]

**Proof.** Assume \(r<s\), and write \(g=\gcd(r,s)\), \(r'=r/g\), \(s'=s/g\), so \(s'\ge2\).

A representation of an endpoint \(q=(q_i)\) above \((r^a,s^b)\) consists of
\[
rx_i+sy_i=q_i,\qquad
\sum_i x_i=a,\quad \sum_i y_i=b.
\]
If one representation has \(x_i\le1\) for every \(i\), it is unique. Any other representation satisfies
\[
x_i'=x_i+s'k_i,\qquad y_i'=y_i-r'k_i,\qquad \sum_i k_i=0.
\]
Nonnegativity and \(x_i\le1<s'\) force all \(k_i\ge0\), hence all \(k_i=0\).

When defined, let
\[
A=(2r,r^{a-2},s^b),\qquad
B=(r^a,2s,s^{b-2}),
\]
and
\[
C=(2r,r^{a-2},2s,s^{b-2}).
\]
Then
\[
[A,\hat1]\cap[B,\hat1]=[C,\hat1].
\tag{24}
\]
To prove the nontrivial inclusion, choose a representation witnessing \(q\ge B\). Since \(q\ge A\), that representation must also contain two \(r\)'s in some bin: otherwise the uniqueness argument would contradict the existence of an \(A\)-representation. The two selected pairs can be merged simultaneously, even if they occupy the same bin.

The endpoints outside the \(A\) and \(B\) upper ideals have at most one \(r\) and one \(s\) in each bin. They are exactly
\[
(r^{a-t},s^{b-t},(r+s)^t).
\]
Conversely, their displayed representations are unique by the preceding argument, so they lie outside those ideals.

Every defined lower endpoint of these ideals is strictly below the top. Inclusion–exclusion of their zero upper-ideal sums proves (23). If \(a=1\) or \(b=1\), omit the corresponding nonexistent ideal. ∎

This establishes the cancellation without a coprimality or nondivisibility assumption. It replaces a two-size value by three-size values of the **same mass**; it does not bound those values.

---

**6. A sharper explicit amplitude majorant and an exponential region**

Let
\[
\alpha=(1-3/R)^{-1},\quad
\beta=1+R^{-1},\quad
t=\alpha\beta=\frac{R+1}{R-3},
\]
and
\[
E_j=\frac{j(j+1)-2}{2}.
\]

**Theorem.**
\[
\boxed{D_j(R)\le2^{j-1}(j!)^2t^{E_j}.}
\tag{25}
\]

**Proof.** For \(1\le\ell<j\), put \(d=j-\ell\). Choosing the minimum element of each block as its root gives
\[
S(j,\ell)\le\binom j\ell\,\ell^{j-\ell}.
\]
Consequently,
\[
S(j,\ell)\left(\frac{\ell!}{j!}\right)^2
\le\frac{\ell^d\ell!}{d!\,j!}
\le\frac1{d!}.
\tag{26}
\]

The case \(j=1\) of (25) is equality. In (9), use
\[
\alpha^j\beta^\ell\le t^j,\qquad E_j-E_\ell\ge j.
\]
After inserting the induction hypothesis and dividing by the proposed bound, the resulting expression is at most
\[
\sum_{\ell<j}
S(j,\ell)\left(\frac{\ell!}{j!}\right)^2 2^{\ell-j}
\le\sum_{d\ge1}\frac{2^{-d}}{d!}
=e^{1/2}-1<1.
\]
This proves the induction. ∎

Choose \(R=4j+3\). Then \(t=1+1/j\), and
\[
2^{j-1}t^{E_j}
\le2^{j-1}e^{(j+1)/2}\le4^j.
\]
Therefore
\[
\boxed{
|\mu(p,u^a)|\le4^j(j!)^2(4j+3)^a.
}
\tag{27}
\]

For \((2,3)\), applying this in both directions gives
\[
\boxed{
|m(a,b)|\le
\min\left\{
4^b(b!)^2(4b+3)^a,\;
4^a(a!)^2(4a+3)^b
\right\}.
}
\tag{28}
\]
This improves the displayed balanced-parameter majorant from \(\exp(O((a+b)^2))\) to \(\exp(O((a+b)\log(a+b)))\). It does not give \(C^{a+b}\).

There is nevertheless a uniform exponential consequence. At \(R=4\), (25), together with
\[
j!\le2^{j(j-1)/2},\qquad E_j\le j^2,
\]
gives
\[
D_j(4)\le10^{j^2}.
\tag{29}
\]
Set \(k=\min(a,b)\), \(M=\max(a,b)\). By the reverse transfer,
\[
|m(a,b)|\le10^{k^2}4^M.
\]
Thus
\[
\boxed{k^2\le M\quad\Longrightarrow\quad
|m(a,b)|\le40^M\le40^{a+b}.}
\tag{30}
\]
More generally, \(k^2\le\kappa M\) gives the fixed base \(4\cdot10^\kappa\).

These statements also hold for \((r,s)\) with \(r\nmid s\). Without that assumption, the forward region \(b^2\le a\) remains covered.

---

**7. The exact obstruction and the missing estimate**

The majorant in ANS-098, equation (17), is **CORRECT**. It cannot itself become exponential in \(j\) at fixed \(R\).

Indeed, retaining only \(\ell=j-1\) in (9) yields
\[
D_j(R)\ge
\alpha^j\binom j2\beta^{j-1}D_{j-1}(R).
\tag{31}
\]
The attempted inductive closing line
\[
\alpha^j\sum_{\ell<j}S(j,\ell)\beta^\ell A^\ell
\le A^j
\tag{32}
\]
fails for every fixed \(A\) and \(R>3\): its \(\ell=j-1\) term, divided by \(A^j\), is
\[
\frac{\alpha^j\beta^{j-1}}{A}\binom j2\longrightarrow\infty.
\]
This is an obstruction to that absolute-value majorant, not evidence against the desired bound on \(m\).

A stronger obstruction rules out replacing the core amplitudes by a bound depending only exponentially on arbitrary core length.

Take
\[
p=(6,12,24,\ldots,3\cdot2^j).
\]
Distinct subsets have distinct sums. Sending a set partition of the \(j\) occurrences to its multiset of block sums therefore gives an order isomorphism
\[
[p,(|p|)]\cong\Pi_j,
\]
the ordinary set-partition lattice. Hence
\[
\boxed{\mu(p)=(-1)^{j-1}(j-1)!.}
\tag{33}
\]

For completeness, the partition-lattice formula follows by interpreting
\[
\prod_{B\in\pi}(-1)^{|B|-1}(|B|-1)!
\]
as the signed number of permutations with cycle supports \(\pi\). Summing over \(\pi\) gives the sum of signs of all permutations, zero for \(j\ge2\) by composition with a fixed transposition. This verifies the Möbius recurrence.

Thus no bound \(C^{a+j}\) can hold uniformly for all admissible \(j\)-part cores at \(a=0\). A successful weight must account for core values or their creation budget.

Mass-preserving preconditioning does not remove this issue:
\[
F=c-UBF,\qquad c(p)=\mu(p).
\]
At arbitrary cores, bounding \(c\) by an exponential in core mass would already assume the terminal problem being sought. This is the same circularity identified in ANS-075, equation (5.9).

The smallest scalar analytic statement still needed for the two-size problem can be written in the normalization used for the numerical data:
\[
\boxed{
\exists R>3,\ A\ge1\quad
\forall b\ge1:\quad
\mathcal A_b(R):=
\sum_{a\ge0}|m(a,b)|R^{-a}\le A^b.
}
\tag{34}
\]
This is equivalent, after changing constants, to the requested coefficient bound:

- From (34), \(|m(a,b)|\le A^bR^a\).
- Conversely, if \(|m(a,b)|\le C^{a+b}\), choose \(R>\max(3,C)\). Then
  \[
  \mathcal A_b(R)\le\frac{C^b}{1-C/R},
  \]
  and the fixed factor can be absorbed into \(A^b\).

An operational sufficient condition would be a weight \(W\) controlling \(c\) and the signed operator \(UB\), with \(W(3^b)\le A^b\), such that
\[
|c(p)|\le W(p),\qquad
\sum_q\|(UB)_{p,q}\|_R\,W(q)\le\theta W(p),
\quad \theta<1,
\tag{35}
\]
where \(\|\cdot\|_R\) is the absolute coefficient norm. Then (18) would give a bounded inverse by a geometric series.

**No such weight, or substitute cancellation bound proving (34), is established here.** In particular, the balanced region remains unresolved.

---

**8. Three sizes and the precise budget in the number of distinct sizes**

For \(r<s<t\), the proved forward estimate gives
\[
\boxed{
|\mu(r^a,s^b,t^c)|
\le4^{b+c}((b+c)!)^2(4(b+c)+3)^a.
}
\tag{36}
\]
Other directions are available when the chosen repeated size is indecomposable in \(\langle r,s,t\rangle\). This does not control all multiplicities exponentially.

Moreover, strict merges do not preserve the number of distinct sizes: new sums appear. Therefore a two-size theorem alone would not automatically close an induction on the number of distinct sizes.

Here is exactly what growth such an induction could afford. Let
\[
p=(s_1^{m_1},\ldots,s_d^{m_d}),
\qquad 2\le s_1<\cdots<s_d,\quad m_i\ge1,
\]
and let \(\ell=\sum_i m_i\), \(n=|p|\). Then
\[
\ell\le n/2,\qquad
s_i\ge i+1,\qquad
n\ge\frac{d(d+3)}2.
\tag{37}
\]

Consequently:

1. **A single prefactor exponential in \(d^2\) is affordable.** If absolute constants \(C,A\ge1\) satisfy
   \[
   |\mu(p)|\le C^\ell A^{d^2},
   \]
   then
   \[
   |\mu(p)|\le(\sqrt C\,A^2)^n.
   \tag{38}
   \]

2. **Repeated costs must be accumulated.** A factor \(A^k\) at stage \(k\) produces
   \[
   A^{\sum_{k=1}^d k}=A^{d(d+1)/2},
   \]
   which is affordable. A factor \(A^{k^2}\) at every stage produces \(\exp(\Theta(d^3))\), which is not controlled by the minimum mass \(\Theta(d^2)\).

3. **A multiplicity base may grow with size rank if charged correctly.** For example,
   \[
   |\mu(p)|\le C^{\sum_i i m_i}A^{d(d+1)/2}
   \]
   implies
   \[
   |\mu(p)|\le(CA)^n.
   \tag{39}
   \]
   Here \(\sum_i i m_i\le n\). In contrast, a base \(C_d\) applied to every occurrence of the smallest size is not uniformly affordable merely from \(n\ge d(d+3)/2\).

The present method delivers none of these uniform distinct-size estimates. Its constants depend on the **number of core occurrences**, already causing difficulty with two distinct sizes.

---

**9. Numerical amplitudes, diagonal growth, and mass-line maxima**

All decimal entries below are approximations to exact integers or rational numbers stored in the work folder.

Define the truncated norms
\[
S_b(A;4)=\sum_{a=0}^A\frac{|m(a,b)|}{4^a},
\qquad
M_b(A;4)=\max_{0\le a\le A}\frac{|m(a,b)|}{4^a}.
\tag{40}
\]

The common cutoff \(A=16\) permits comparable ratios:

| \(b\) | \(S_b(16;4)\) | \(M_b(16;4)\) | Maximizing \(a\) | \(S_b/S_{b-1}\) |
|---:|---:|---:|:---:|---:|
| 1 | 1.333333333 | 1.000000000 | 0 | — |
| 2 | 1.361227329 | 1.000000000 | 0 | 1.020920 |
| 3 | 0.454305081 | 0.250000000 | 1 | 0.333747 |
| 4 | 0.568653478 | 0.250000000 | 1 | 1.251700 |
| 5 | 0.701950335 | 0.250000000 | 1, 2 | 1.234408 |
| 6 | 0.884421211 | 0.312500000 | 2 | 1.259948 |
| 7 | 1.241205554 | 0.437500000 | 2 | 1.403410 |
| 8 | 1.754640016 | 0.562500000 | 2 | 1.413658 |
| 9 | 2.573267371 | 0.750000000 | 2 | 1.466550 |
| 10 | 3.765780626 | 0.937500000 | 2, 3 | 1.463424 |
| 11 | 5.629275640 | 1.328125000 | 3 | 1.494850 |
| 12 | 9.064925563 | 1.953125000 | 3 | 1.610318 |
| 13 | 16.871799216 | 2.828125000 | 3 | 1.861218 |
| 14 | 35.661945072 | 4.031250000 | 3 | 2.113701 |
| 15 | 88.864478606 | 11.820855334 | 13 | 2.491857 |
| 16 | 223.975289437 | 34.060060140 | 14 | 2.520414 |

The complete common-cutoff data for \(b\le9\) are freshly recomputed. Later rows combine fresh and inherited entries, with provenance recorded individually. These are lower bounds on the infinite norms.

**A rigorous fourth-row tail certificate.** Using the inherited coefficients through \(a=270\), take \(R_*=3099/1000\) in (10). Then
\[
\sum_{a>270}\frac{|m(a,4)|}{4^a}
\le
D_4(R_*)\frac{(R_*/4)^{271}}{1-R_*/4}
<1.134\times10^{-14}.
\tag{41}
\]
Exact rational arithmetic therefore certifies
\[
\boxed{
0.56865349833866
\le\mathcal A_4(4)
\le0.56865349833868.
}
\tag{42}
\]
The certificate uses the proved majorant for the entire omitted tail.

For row five, the inherited finite sum is
\[
S_5(110;4)=0.7019533545350124\ldots.
\]
No comparably useful tail certificate is claimed for it.

**Heuristic interpretation.** At this normalization, the largest observed summand moves from small \(a\) to near-diagonal \(a\) around \(b=15\). The displayed ratios do not establish an asymptotic ratio or exponential upper bound.

The diagonal data are:

| \(k\) | \(m(k,k)\) | \(m(k,k)/m(k-1,k-1)\) |
|---:|---:|---:|
| 10 | 103,457 | 5.259367 |
| 11 | 580,829 | 5.614207 |
| 12 | 5,417,043 | 9.326399 |
| 13 | 74,240,130 | 13.704918 |
| 14 | 974,672,629 | 13.128649 |
| 15 | 10,814,602,406 | 11.095625 |
| 16 | 100,931,773,390 | 9.332916 |
| 17 | 800,881,939,230 | 7.934884 |
| 18 | 5,643,246,706,242 | 7.046290 |
| 19 | 39,750,165,391,562 | 7.043847 |
| 20 | 302,011,977,998,222 | 7.597754 |

The diagonal through \(12\) is fresh; \(13\) through \(20\) is inherited. In particular, the inherited value at \(20\) requires
\[
C\ge302011977998222^{1/40}
=2.301445019\ldots
\]
for a bound of the exact form \(C^{a+b}\).

Selected near-diagonal values are:

| \(k\) | \(m(k-1,k)\) | \(m(k,k)\) | \(m(k+1,k)\) |
|---:|---:|---:|---:|
| 10 | \(-43,329\) | \(103,457\) | \(-215,319\) |
| 12 | \(-1,519,908\) | \(5,417,043\) | \(-18,186,029\) |
| 14 | \(-258,718,046\) | \(974,672,629\) | \(-3,208,635,146\) |
| 15 | \(-3,155,335,593\) | \(10,814,602,406\) | \(-33,056,089,319\) |
| 16 | \(-32,295,697,795\) | \(100,931,773,390\) | unavailable |

The \(k=10\) entries and the first two \(k=12\) entries are fresh. The remaining displayed entries are inherited.

For a fixed mass \(n\), maximizing \(|m(a,b)|^{1/n}\) is equivalent to maximizing \(|m(a,b)|\). Every line through \(n=60\) was searched completely:

| \(n\) | Maximizing \((a,b)\) | Maximum \(|m(a,b)|\) | \(n\)-th root |
|---:|:---:|---:|---:|
| 50 | \((10,10)\) | 103,457 | 1.259781416 |
| 51 | \((12,9)\) | 110,982 | 1.255817471 |
| 52 | \((11,10)\) | 215,319 | 1.266366100 |
| 53 | \((10,11)\) | 222,301 | 1.261495446 |
| 54 | \((12,10)\) | 381,018 | 1.268676345 |
| 55 | \((11,11)\) | 580,829 | 1.272919320 |
| 56 | \((19,6)\) | 671,117 | 1.270720302 |
| 57 | \((12,11)\) | 1,471,265 | 1.282936330 |
| 58 | \((11,12)\) | 1,519,908 | 1.278153627 |
| 59 | \((13,11)\) | 3,613,067 | 1.291666633 |
| 60 | \((12,12)\) | 5,417,043 | 1.294879548 |

The excursion to \((19,6)\) at mass \(56\) rules out a simple claim that these maxima always sit immediately next to the diagonal.

---

**10. Definition-based verification and retained files**

The fresh computation enumerates partitions without ones, forms every distinct binary-merge endpoint, and computes upper sets by Boolean union. Binary merges generate exactly the grouping order. Processing by increasing number of parts therefore implements (1), with no grouping multiplicities.

The C++ implementation uses signed 128-bit accumulators and checks every conversion to stored signed 64-bit integers. An independent Python implementation uses all labeled pairs of positions, Python sets, and arbitrary-precision integers.

| Check | Range | Cases | Result |
|---|---|---:|---|
| Fresh Möbius columns | All no-ones partitions, mass \(2\)–\(60\) | 966,466 | Completed |
| Independent Python comparison | All no-ones partitions, mass \(\le24\) | 1,574 | All agree |
| Comparison with inherited CSVs | Overlap with four source files | 308 | All agree |
| General identity (23) | \(r\ge2,\ s>r,\ a,b\ge1,\ ra+sb\le60\) | 6,299 | All zero |
| Additional identity (23) checks | \(1\le r\le4,\ r<s\le6,\ 1\le a,b\le4\) | 224 | All zero |
| Equal-core identity, including \(a=0\) | \(2a+3b\le60,\ b\ge1\) | 300 | All agree |
| Survivor recurrence | Repeated twos, total mass \(\le20\) | 616 | All agree |
| Preconditioned recurrence (18) | Same range | 616 | All agree |
| Sparse inverse row (21) | Equal cores \(s\ge3,\ sb\le20\) | 18 | All agree |
| Reverse survivor recurrence | Cores containing \(2\), excluding \(3\), length \(\le5\), total mass \(\le32\) | 3,082 | All agree |
| Reverse same-length criterion | Same source restrictions, maximum core \(\le11\); all bump candidates | 9,482 | All agree |
| Third-row symmetry | Both masses \(\le60\), \(0\le a\le18\) | 19 | All agree |
| Majorant (25) | \(j\le20,\ R\in\{4,6,11,83\}\) | 80 | All pass |
| Bound (29) | \(j\le80\) | 80 | All pass |
| Fourth-row infinite-norm enclosure | Exact rational tail calculation | 1 | Certified |

The largest fresh column has \(134,647\) vertices. Its reachability matrix occupies \(2,266,378,304\) bytes. The complete run contains \(12,135,975\) distinct binary-merge edges and \(5,103,566,909\) strict comparable pairs.

Principal retained artifacts, relative to this answer’s review directory:

- Exact partition values (`numeric_definition.tsv`, retained working artifact), definition-based implementation (`numeric_definition.cpp`, retained working artifact), and enumeration statistics (`numeric_definition_stats.csv`, retained working artifact).
- Combined two-size data with provenance (`numeric_mab.csv`, retained working artifact), containing \(708\) distinct fresh or inherited points.
- Common-cutoff amplitude norms (`numeric_amplitude_common_A16_R4.csv`, retained working artifact), all available amplitude data (`numeric_amplitude_R4.csv`, retained working artifact), and fourth-row tail certificate (`amplitude_tail.json`, retained working artifact).
- Complete mass-line maxima (`numeric_mass_line_maxima.csv`, retained working artifact), near-diagonal data (`numeric_near_diagonal.csv`, retained working artifact), and diagonal ratios (`numeric_selected_diagonal_ratios.csv`, retained working artifact).
- Preconditioning verification (`amplitude_verification.json`, retained working artifact), reverse-transfer verification (`duality_reverse_verification.json`, retained working artifact), independent Python checks (`numeric_crosscheck.json`, retained working artifact), and majorant and mass-budget audit (`budget_audit.json`, retained working artifact).
- Numerical summary (`numeric_summary.json`, retained working artifact) and source-data hashes (`numeric_artifact_sha256.json`, retained working artifact).

`nice -n 15` was refused. The computation continued normally under the request’s explicit exception. No Lean process was run.

---

**11. Prior-work check and final status**

The scoped prior-work search began at **2026-12-06 22:06:59 JST**, read using the prescribed clock command. It searched A369713, integer-partition refinement and Möbius bounds, arXiv, `the-omega-institute/trureturing`, and the Left to Solve pull requests. The exact queries and access limitations are recorded in search_record.json (`search_record.json`, retained working artifact).

The inspected simple-prime paper treats a different family and supplies no amplitude bound for the present integer-partition intervals. The inspected related issue concerns a sign counterexample, while the reduction description retains a prime-power bound as an open hypothesis. [Mirzavaziri–Yaqubi](https://arxiv.org/html/2611.18194v1), [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640), [Left to Solve reduction 142845](https://github.com/lefttosolve2/open-math-agents/pull/142845).

Direct retrieval of the OEIS entry failed, so that part of the search remains incomplete. No literature-first claim is made.

The unresolved statements are precisely
\[
\boxed{\exists C\ge1\ \forall a,b:\quad |m(a,b)|\le C^{a+b}}
\]
and
\[
\boxed{\exists D\ge1\ \forall n\ge2:\quad T_0(n)\le D^n.}
\]
The reverse transfer, third-row duality, sparse initial cancellation, improved majorants, and certified finite computations do not close either statement.