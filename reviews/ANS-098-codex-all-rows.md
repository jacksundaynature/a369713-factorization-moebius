PROVED: The fourth row has a reduced rational generating function of denominator degree \(108\); every fixed row is rational; and all fixed-row exponential growth rates are bounded uniformly by \(3\).

- **PROVED:** The exact fourth-row growth rate is \(1.631004417671781\ldots\), characterized algebraically below.
- **PROVED:** \((-1)^a m(a,4)<0\) for \(1\le a\le18\), and \((-1)^a m(a,4)>0\) for every \(a\ge19\).
- **PROVED:** The previously missing mixed three-core family has an explicit common-denominator rational formula.
- **PROVED:** Row \(5\) has an exact transfer expression and an explicitly specified finite constant-coefficient recurrence. The latter is extremely nonminimal; its reduced scalar denominator has not been computed.
- **PROVED:** The fifth-row growth rate is at most \(1.75328751\). Equality is not established.
- **PROVED:** A positive adjacency-mask weight bounds the homogeneous transfer independently of the number of cores. Its inverse coefficients of bump cost \(h\) have absolute value at most \(3^h\).
- **PROVED:** These constructions extend to repeated minimum size \(r\), arbitrary larger fixed cores, and hence to \((r^a,s^b)\) with \(r<s\).
- **NUMERICAL:** Exact row data reach \(a=270\) for \(b=4\), and \(a=110\) for \(b=5\).
- **NUMERICAL:** The diagonal reaches
  \[
  m(20,20)=302\,011\,977\,998\,222.
  \]
  Its \(19\,256\,811\)-element interval was evaluated without storing its full reachability matrix.
- **CONJECTURE / EXACT REMAINING GAP:** The bound \(|m(a,b)|\le C^{a+b}\) remains unproved. The homogeneous transfer is controlled; the amplitudes resulting from all strict merges are not controlled exponentially in \(b\). The general bound \(T_0(n)\le D^n\) also remains open.
- The proofs below are mathematical arguments with exact-arithmetic certificates, not Lean formalizations.

---

**Definitions.** For a nonempty integer partition \(p\), write
\[
\mu(p)=\mu_{P_{|p|}}(p,(|p|)).
\]
Thus
\[
\mu((n))=1,\qquad
\mu(p)=-\sum_{q>p}\mu(q),
\tag{1}
\]
where distinct endpoint partitions, rather than their realizations as groupings, are counted.

Put
\[
m(a,b)=\mu(2^a,3^b),\qquad
F_b(x)=\sum_{a\ge0}m(a,b)x^a.
\]
For generating functions only, set \(m(0,0)=0\).

More generally, fix \(r\ge1\), and let \(p=(p_1,\ldots,p_j)\) be a nonempty core with every \(p_i>r\). Define
\[
F_p^{(r)}(x)=\sum_{a\ge0}\mu(p,r^a)x^a.
\]
The superscript is omitted when \(r=2\).

**Theorem 1: an exact recurrence, including its boundary terms.**

Construct \(\mathcal S_r(p)\) as follows.

1. Group the occurrences of \(p\) into nonempty blocks.
2. Add either zero or one \(r\) to each block sum.
3. Sort the resulting core \(q\), and record the number \(h\) of additions.
4. Deduplicate endpoints \((q,h)\).
5. Delete \((q,h)\) if the original core occurrences can be assigned to its bins, allowing empty bins, with every residual a nonnegative multiple of \(r\) and some residual at least \(2r\).

Include \((p,0)\). Then
\[
\boxed{
\sum_{(q,h)\in\mathcal S_r(p)}x^hF_q^{(r)}(x)
=\mathbf1_{\{j=1\}}.
}
\tag{2}
\]

In particular,
\[
F_{(p_1)}^{(r)}(x)=\frac1{1+x}.
\tag{3}
\]

*Proof.* For \(a\ge2\), subtract the upper-set identities for
\[
X=(p,r^a),\qquad A=(p,2r,r^{a-2}).
\]
Both are below the top. A surviving grouping cannot place two original \(r\)'s in one bin. Since every core part exceeds \(r\), a target part \(r\) must be a singleton original \(r\).

The other bins therefore arise by grouping the cores and adding at most one \(r\) per bin. Such an endpoint also lies above \(A\) exactly when the alternative assignment in step 5 exists. This proves the coefficient identity for \(a\ge2\).

At \(a=0\), the sum is the complete upper-set sum of \(p\), equal to \(1\) for a singleton and \(0\) otherwise. At \(a=1\), it is the complete upper-set sum of \((p,r)\), equal to zero. Thus there are no omitted initial correction polynomials. For one core the only two terms are the unbumped and singly bumped cores, proving (3). ∎

Every strict term either consumes a positive number of repeated parts or decreases core length. Thus (2) is an exact terminating coefficient algorithm.

Separate the same-length terms from strict merges:
\[
K_jF_j=-\sum_{l<j}M_{jl}F_l,\qquad j\ge2.
\tag{4}
\]
Here \(K_j\) includes the identity, and
\[
M_{jl}(p,q)=
\begin{cases}
x^{(|q|-|p|)/r},&q\text{ is a retained }j\to l\text{ endpoint},\\
0,&\text{otherwise}.
\end{cases}
\tag{5}
\]
These definitions specify the states, transitions, multiplicities and signs without relying on a guessed recurrence.

**Theorem 2: the capacity-boundary criterion extends to all core lengths.**

In a same-length candidate, separate core values by their residue modulo \(r\), and use quotient coordinates within each residue class. The candidate survives exactly when, in each class, its occupied bump sites contain no consecutive integers.

*Proof.* First consider a bijective assignment within one residue class. If \(b_k\) occurrences were bumped across the boundary \(k\to k+1\), then every nonnegative assignment has exactly
\[
b_k=\#\{\text{source sites}\le k\}
       -\#\{\text{target sites}\le k\}
\]
crossings of that boundary. An assigned displacement of at least two therefore requires two consecutive crossed boundaries. Conversely, bumping at both \(k\) and \(k+1\) permits exchanging their recipients, producing displacements \(2,0\).

It remains to justify bijectivity; merely quoting the preceding argument would leave a gap.

The number of nonzero-residue target bins equals the number of nonzero-residue input cores. Every such bin requires at least one nonzero-residue input. Consequently each receives exactly one, of the same residue. When bumped boundaries are nonconsecutive, its residual is at most \(r\), so it cannot also receive a zero-residue core, whose size is at least \(2r\).

Divide the remaining zero-residue subsystem by \(r\). Its cores are integers at least two. Cut the site line at unbumped boundaries. Each component is a singleton site or two adjacent sites and has equally many input cores and output bins. Process components from largest to smallest. If the smallest site in the current component is \(s\), its bin capacities are at most \(s+1<2s\). Its inputs must occupy distinct bins in that component, exhaust those bins, and leave at most one spare unit. No other core fits that spare space. Induction proves bijectivity throughout.

The converse follows from the recipient exchange within any residue class containing consecutive bumped sites. ∎

The full state must retain absolute positions. Common translation cannot generally be discarded:

| Core | Number of repeated twos | Exact \(\mu\) |
|---|---:|---:|
| \((3,3,5,7)\) | 9 | 785 |
| \((5,5,7,9)\) | 9 | 786 |
| \((3,3,3,5,11)\) | 2 | 61 |
| \((5,5,5,7,13)\) | 2 | 60 |

These are **NUMERICAL, definition-based counterexamples** to a gaps-only formulation of the full fourth and fifth rows. They do not invalidate the homogeneous gap kernel.

**Theorem 3: cancellation and a finite transfer in the size coordinate.**

Let
\[
H_j=K_j^{-1}.
\]
For fixed source and target cores \(p,q\), let
\[
h=\frac{|q|-|p|}{r}.
\]
Then
\[
\boxed{H_j(p,q)=(-x)^hN(p,q),}
\tag{6}
\]
where \(N(p,q)\) is a nonnegative integer described by the following finite transfer.

For one residue class, let \(n_i,m_i\) be source and target occupancies at site \(i\). Conservation forces the crossing counts
\[
c_i=\sum_{k\le i}(n_k-m_k),\qquad 0\le c_i\le j.
\tag{7}
\]
A negative crossing count makes the entry zero.

At site \(i\), choose a binary word \(W_i\) with \(c_{i-1}\) left letters and \(c_i\) right letters. Require:

- every prefix satisfies
  \[
  n_i+\#L-\#R\ge0;
  \tag{8}
  \]
- the right-adjacency mask of \(W_{i-1}\) is disjoint from the left-adjacency mask of \(W_i\).

An adjacency mask records which consecutive occurrences of its letter have no opposite letter between them. Use empty exterior words. Count compatible word sequences, and multiply the independent counts over residues. This gives \(N(p,q)\).

The state alphabet for a residue class with at most \(j\) particles has
\[
\boxed{
\sum_{u,v=0}^j\binom{u+v}{u}
=\binom{2j+2}{j+1}-1
}
\tag{9}
\]
words: \(251\) for \(j=4\), and \(923\) for \(j=5\).

*Proof of cancellation.* Write \(B_i\) for moving one occurrence across site boundary \(i\). Distant boundaries commute. The same-length operator is the clique sum
\[
K=\sum_{I\ \mathrm{independent}}
       \prod_{i\in I}\sum_{k\ge1}(xB_i)^k.
\tag{10}
\]

For words modulo swaps of independent letters, the sum of all traces is the inverse of the alternating clique sum. Indeed, the possible initial cliques of a nonempty trace are precisely the subsets of its nonempty set of minimal letters; their signed sum is zero.

Contract every run of equal letters that has no neighboring-site letter between its successive occurrences. The resulting reduced trace is unique, and every trace is uniquely obtained by inflating its reduced trace by positive runs. Applying this run substitution to the clique identity gives
\[
K^{-1}=\sum_{\text{reduced traces }w}(-x)^{|w|}B_w.
\tag{11}
\]
Thus every surviving contribution at fixed cost has the same sign.

There is also a direct sign-reversing involution on the original bump paths. Split a nonsingleton step at its largest canonical particle index; merge consecutive steps \(\{j\},E\) when \(j>\max E\) and their union is allowed. Apply the first available operation. The operations are inverse. An earlier merge cannot newly appear after splitting: a forbidden consecutive-site pair involving \(j\) and a member of \(E\) also involves \(j\) and \(\max E\), unless \(E\) was itself forbidden. The merge direction follows from closure under subsets. Fixed paths consist entirely of singleton moves and have sign \((-1)^h\).

For several residue classes, separate their finite supports by more than \(h+1\) empty sites. Through cost \(h\), this embeds the argument into one ordinary site line without introducing interactions between classes.

Finally, adjacent two-letter projections determine a trace uniquely. Compatible projections on a path can be glued successively, inserting the new rightmost letter around the prescribed occurrences of its left neighbor. Condition (8) is precisely availability of an input particle. The adjacency-mask condition is precisely reducedness. This proves the transfer description and (6). ∎

**Theorem 4: a uniform positive weight and growth bound \(3\).**

For every fixed endpoint of cost \(h\),
\[
\boxed{N(p,q)\le3^h.}
\tag{12}
\]
Consequently
\[
\boxed{
\sum_q N(p,q)\mathbf1_{\{\operatorname{cost}=h\}}
\le3^h\binom{h+j-1}{j-1}.
}
\tag{13}
\]
For \(R>3\),
\[
\boxed{
\sum_{h,q}N(p,q)R^{-h}\le(1-3/R)^{-j}.
}
\tag{14}
\]

*Proof.* Give a binary word \(U\) the positive weight
\[
t(U)=2^{-|\operatorname{adj}_R(U)|}.
\]
Suppose the next word has \(a\) left letters and \(b\) right letters, and the preceding word has \(m\) right adjacencies.

For \(a,b\ge1\), the left mask has at most \(2^{a-1-m}\) choices. The total weights of all right masks equal \((3/2)^{b-1}\). Both masks and the initial letter determine at most one word, because they determine its alternating runs. Therefore
\[
\sum_{\text{compatible }V}t(V)
\le2\,2^{a-1-m}(3/2)^{b-1}
\le2^a(3/2)^b t(U).
\tag{15}
\]
Dropping prefix legality only enlarges this sum. When \(a=0\) or \(b=0\), the same inequality follows from the unique one-letter word.

The scan starts and ends with the empty word, of weight one. Over all sites and residue classes,
\[
\sum a=\sum b=h.
\]
Multiplication of (15) proves (12).

Equivalently, with
\[
\omega(U)=2^{\#R(U)-|\operatorname{adj}_R(U)|},
\]
a site transition emitting \(b\) crossings satisfies
\[
\sum_V\omega(V)\le3^b\omega(U).
\tag{16}
\]
This is a uniform positive test vector: after dividing each transition by \(3^{\text{bump cost}}\), its weighted operator norm is at most one.

Within each residue class, sorted target coordinates are componentwise at least sorted source coordinates. The \(j\) nonnegative matched displacements determine the target and sum to \(h\). Stars and bars therefore bounds the number of targets by the binomial coefficient in (13). Summation proves (14). ∎

This controls the homogeneous inverse, including its exponential-in-\(j\) amplitude. The strict merges still have to be assembled.

Let \(S(j,l)\) be a Stirling number of the second kind. For \(R>3\), define
\[
D_1(R)=1,
\qquad
\boxed{
D_j(R)=(1-3/R)^{-j}
       \sum_{l=1}^{j-1}S(j,l)(1+R^{-1})^lD_l(R).
}
\tag{17}
\]
Then
\[
\boxed{
|\mu(p,r^a)|\le D_j(R)R^a
}
\tag{18}
\]
uniformly in \(r\) and in all core values \(p_i>r\).

Indeed, a \(j\to l\) strict merge with \(s\) bumps has at most
\[
S(j,l)\binom ls
\]
candidate endpoints. Apply the smaller-length bound, sum over \(s\), and then use (14) for the preceding homogeneous segment. This proves (17)–(18) by induction on \(j\).

At \(R=4\), the constants are integers:
\[
D_j(4)=\sum_{l<j}S(j,l)4^{j-l}5^lD_l(4).
\tag{19}
\]
Their first values are
\[
1,\quad20,\quad6080,\quad18\,296\,320,\quad
457\,712\,481\,280.
\]
Thus
\[
\boxed{
\limsup_{a\to\infty}
\left(\sup_{r,p:\,\ell(p)=j,\ p_i>r}|\mu(p,r^a)|\right)^{1/a}
\le3.
}
\tag{20}
\]

The loss in \(j\) is real in this particular majorant:
\[
D_j(4)\ge
2^{j-1}5^{j(j-1)/2}j!(j-1)!.
\tag{21}
\]
This follows by retaining only \(l=j-1\) in (19). Equation (21) concerns the constructed upper-bound constants, not the true Möbius values.

**A sharper fixed-length bound.** On an empty site with crossing count \(c\), the binary words are Dyck words. Let \(T_c\) be their compatibility matrix:
\[
(T_c)_{U,V}
=\mathbf1_{\{\operatorname{adj}_R(U)\cap
                    \operatorname{adj}_L(V)=\varnothing\}}.
\tag{22}
\]
Put
\[
\Gamma_j=\max_{1\le c\le j}\rho(T_c)^{1/c}.
\]
Then the right side of (20) can be replaced by \(\Gamma_j\).

To see this, fix \(S>\Gamma_j\). Powers of the finitely many matrices \(T_c\), \(c\le j\), are bounded by constants times \(S^{cL}\). A scan has at most \(2j\) marked sites and a bounded number of interfaces. Hence \(N(p,q)\le A_{j,S}S^h\), uniformly in the positions. Endpoint counting and the strict-merge induction absorb the resulting polynomial factors into any larger exponential base.

For Dyck words, the first letter is fixed and the two adjacency masks have equal cardinality. Removing the factor two in (15) gives
\[
T_ct\le3^{c-1}t.
\]
Therefore
\[
\boxed{\Gamma_j\le3^{1-1/j}<3.}
\tag{23}
\]

Exact integer Collatz bounds using the positive vectors \(T_c^{100}\mathbf1\) give
\[
\Gamma_5=\rho(T_5)^{1/5}
\in[1.75328749,\ 1.75328751].
\tag{24}
\]
Thus (24) is a certified upper bound for row \(5\), not an asserted asymptotic equality.

**Theorem 5: every fixed row is rational.**

For fixed \(r\) and fixed core \(p_i>r\),
\[
\boxed{F_p^{(r)}(x)\in\mathbb Q(x).}
\tag{25}
\]

*Proof.* Expand (4) by applying \(H_j=K_j^{-1}\). Every term has a strictly decreasing sequence of core lengths
\[
j=j_0>j_1>\cdots>j_t=1.
\]
There are finitely many such sequences, and the terminal function is \(1/(1+x)\).

For each homogeneous segment, introduce the source and target site positions. After fixing residues, multiplicities and relative orders of marked sites:

- the crossing count on every intervening gap is fixed;
- the transfer on a gap of length \(L\) is a power of a fixed integer matrix;
- candidate and forbidden merge conditions are finite Boolean combinations of affine equalities and inequalities.

The latter assertion follows by enumerating groupings and assignments of the finitely many core occurrences, including empty bins. These are endpoint predicates; multiple assignments do not multiply the summand.

Split the integer parameter domain into affine rational polyhedra. On each cell, expand the finite interface indices. A summand becomes a product of entries of fixed matrix powers,
\[
\prod_s(A_s^{L_s(z)})_{u_s,v_s},
\]
times a monomial \(x^{H(z)}\). Both the gaps \(L_s\) and total cost \(H\) are affine.

Homogenize and triangulate each polyhedron. Fundamental parallelepipeds give a finite signed decomposition into simple affine semigroups
\[
z=z_0+\sum_i n_iv_i,\qquad n_i\ge0.
\]
All gap slopes \(L_{s,\mathrm{lin}}(v_i)\) are nonnegative. Every nonzero recession ray has \(H_{\mathrm{lin}}(v_i)>0\): at fixed cost all intermediate masses, and hence all positions, are bounded.

Taking a tensor product over the gaps, the sum over such a semigroup is a matrix entry of
\[
x^{H(z_0)}
\left(\bigotimes_s A_s^{L_s(z_0)}\right)
\prod_i
\left(
I-x^{H_{\mathrm{lin}}(v_i)}
 \bigotimes_s A_s^{L_{s,\mathrm{lin}}(v_i)}
\right)^{-1}.
\tag{26}
\]
The ray factors commute. Their inverses exist formally and are rational by the adjugate formula. Summing finitely many cells and length sequences proves (25). ∎

This is a transfer in the **size coordinate**, not a claim that the original time-evolving gap set is finite.

**The mixed three-core formula needed for row \(4\).**

Let \(o\ge3\) be odd, \(d\ge0\), and \(k\ge3\). Define
\[
\Delta=1-x^2-x^4,\qquad
A=(1+x)^{-2},\qquad B=A/\Delta,
\]
\[
\mathcal U_0=
\frac{1-x^2-x^3}{(1+x)\Delta},\qquad
\mathcal U_d=A+(-x)^{d+3}B\quad(d\ge1),
\]
\[
H_0=-\frac{x}{\Delta},\qquad
H_d=\frac{(-x)^{d-1}(1+x^2)}{\Delta}\quad(d\ge1),
\]
\[
J_d=(-x)^d-x^3H_d,
\]
and
\[
C_k=
\frac{-x+x^3A}{1+x}
+\frac{x^3(-x)^{k+3}B}{1-x^2}.
\]
Then
\[
\boxed{
F_{(o,o+2d,2k)}(x)
=\frac{2\mathcal U_d-J_d}{1+x}+C_kH_d.
}
\tag{27}
\]
All these functions have denominator dividing
\[
\boxed{(1+x)^3(1-x^2)(1-x^2-x^4)^2.}
\tag{28}
\]

*Proof.* The homogeneous kernel factors as the two-odd kernel times \(I+xS_E\), where \(S_E\) increases the even core by two.

The three unbumped two-bin groupings are
\[
(o+o+2d,2k),\quad(o+2k,o+2d),\quad(o,o+2d+2k),
\]
deduplicated. Their complete individual two-core bump sums equal \(-1\). Cross-interaction occurs only when \(d=1\): the two odd pairs share one single-bump target, and both double-bump targets are forbidden by the other parent. Consequently the mixed forcing is
\[
R_d(k)=
\begin{cases}
1,&d=0,\\
2-x+x^3\mathcal U_k,&d=1,\\
2,&d\ge2.
\end{cases}
\tag{29}
\]
An empty alternative even bin is impossible here because it has size at least six while at most two twos are available.

On the gap half-line, the two-odd operator has diagonal \(1+x^2\), except for diagonal entry \(1\) at gap \(1\), and off-diagonal entries \(x\). Rank-one inversion gives its columns at \(0,1\) as \(J_d,H_d\), and its inverse applied to the constant vector as \(\mathcal U_d\). Finally, inversion of \(I+xS_E\) uses ratios \(-x\) on constants and \(x^2\) on \((-x)^k\). Substitution of (29) gives (27). ∎

**Theorem 6: the exact fourth row.**

Put
\[
J(z)=1-5z-16z^2+7z^3+17z^4-8z^5-2z^6+z^7
\]
and
\[
\boxed{
\begin{aligned}
Q_4(x)={}&(1-x)^2(1+x)^4(1+x^4)
(1-x^2-x^4)^2\\
&\cdot(1-x^4-x^8)
(1-3x^4-x^8+x^{12})
J(x^4)J(x^6).
\end{aligned}}
\tag{30}
\]
Then
\[
\boxed{F_4(x)=P_4(x)/Q_4(x),}
\tag{31}
\]
with coprime numerator and denominator of degrees \(103\) and \(108\).

For an unambiguous compact specification, the following are the coefficients of \(P_4\), in ascending order:
```text
0, 1, -1, -4, 3, -2, 4, 27, -17, -44, 27, 25, -52,
-19, 27, 113, -73, 294, -118, -1543, 1226, 1810, -1458, -941, 906, -1765,
-118, 7266, -3758, -9964, 6909, 8270, -8257, 2777, 3375, -15928, 7190, 19115, -9678,
-23180, 12070, 11083, -11148, 7246, 2635, -16615, -334, 31476, -3990, -25773, 9775, 16738,
-11470, -4539, 9773, -16806, -3300, 14756, 1054, -19766, 2475, 17517, -5780, -1523, 2248,
2038, -2544, 4682, 1987, -8131, 723, 3083, -232, -3684, 540, 886, -559, 770,
199, -500, -212, 1114, -76, -378, -16, 197, -20, -108, 69, -146, 26,
30, 5, -32, -11, 34, -2, 6, -2, -3, -1, 1, 1, -1
```

Writing \(Q_4(x)=\sum_{j=0}^{108}q_jx^j\), the exact scalar recurrence is
\[
\boxed{
m(a,4)=-\sum_{j=1}^{108}q_jm(a-j,4)
\qquad(a\ge108).
}
\tag{32}
\]
The generating function specifies its initial values. The first terms are
\[
0,1,-3,5,-8,13,-22,37,-60,91,-134,180,-242,\ldots.
\]

*Proof and finite certificate.* The essential point is a proved degree bound, rather than sequence fitting.

Write the four odd offsets as
\[
(u,\ u+d_1,\ u+d_1+d_2,\ u+d_1+d_2+d_3).
\]
Independently classify each of \(u,d_1,d_2,d_3\) as
\[
0,\quad1,\quad2,\quad3+n\ (n\ge0).
\tag{33}
\]
These are 256 disjoint orthants covering all states.

For two or three retained bins, every alternative packing must use a nonempty group of the four original cores in every bin. For two bins an empty even bin would have size at most four, whereas every even candidate bin is at least six. For three bins, an empty even bin of size \(E+2\delta\), \(E\ge6\), would require at least \(3+\delta\) twos, while only \(2+\delta\) are available.

List the distinct two- and three-bin parents. Sum each parent’s own homogeneous identity, then correct cross-parent coincidences and forbidden alternatives. The lower functions are the two-core formula and (27).

The symbolic checker represents every coordinate by its exact affine constant and slopes on an orthant. A proposed endpoint equality is:

- accepted only if its affine differences vanish identically;
- rejected only by a fixed strict sign or an impossible divisibility condition;
- otherwise reported as unresolved.

Absolute-value and exceptional-gap branches are checked similarly. All 256 orthants finish without an unresolved comparison. Thus this is exhaustive symbolic classification, not sampling.

Use \(y=-x\) and the common lower denominator
\[
L(y)=(1-y)^3(1-y^2)(1-y^2-y^4)^2,
\qquad \deg L=13.
\]
The classified forcing has 347 nonzero orthant/slope terms of the form
\[
\frac{p_s(y)y^{s\cdot n}}{L(y)}.
\]
If \(H_0\) is the bump cost at the orthant corner, exact expansion gives
\[
\max(H_0+\deg p_s)=57.
\tag{34}
\]

A free gap of type \(i=0,1,2,3\) has crossing count \(c=4-i\). Its geometric denominator is
\[
D_c(y^{c+s_i}),\qquad D_c(z)=\det(I-zT_c).
\]
The exact polynomials are
\[
\begin{array}{c|l}
c&D_c(z)\\ \hline
1&1-z\\
2&1-z-z^2\\
3&(1+z)(1-3z-z^2+z^3)\\
4&(1+z)J(z).
\end{array}
\tag{35}
\]

Each \(T_c\) factors through its right-adjacency mask, with inner dimension \(2^{c-1}=\deg D_c\) for \(c\le4\). If \(T_c=AB\),
\[
(I-zT_c)^{-1}
=I+zA\,\frac{\operatorname{adj}(I-zBA)}{D_c(z)}\,B.
\tag{36}
\]
This proves that its numerator degree is at most its denominator degree, including the singular cases \(c=3,4\).

Taking the polynomial least common multiple of the actual gap-denominator products and multiplying by \(L\) gives a denominator \(C(y)\) of degree \(134\). It can be normalized as
\[
C(y)=Q_4(-y)E(y),
\]
where
\[
\begin{aligned}
E(y)={}&(1-y)(1+y^2)(1+y^4)(1-y+y^2)\\
&\cdot(1-y^2+y^4)(1-y^2-y^4)
(1-3y^3-y^6+y^9).
\end{aligned}
\tag{37}
\]
Consequently
\[
\boxed{\deg(C(y)F_4(-y))\le134-13+57=178.}
\tag{38}
\]
The proposed numerator \(E(y)P_4(-y)\) has degree \(129\). Exact survivor computation supplies the first 179 coefficients; all agree. Equation (38) makes this a polynomial identity, proving (31). Exact polynomial arithmetic also gives \(\gcd(P_4,Q_4)=1\).

The independently rerun certificate is in `rows_b4_proof.py`; the symbolic classification is in `rows_chambers.py` and `rows_certify_bound.py`.

**Fourth-row growth and signs.** Let \(\rho\) be the smallest positive root of \(J\). Then
\[
\boxed{
\limsup_{a\to\infty}|m(a,4)|^{1/a}
=\rho^{-1/4}
=1.631004417671781\ldots,
}
\tag{39}
\]
where
\[
\rho=0.14131213260741596895\ldots.
\]

Indeed, \(T_4\) is nonnegative and \(T_4^2\) is positive: the alternating Dyck word gives a positive two-step route between every pair of states. Its Perron root therefore identifies the smallest-modulus zero of \((1+z)J(z)\). A sign test and \(J'<0\) on \([0,3/20]\) isolate \(\rho\in(7/50,3/20)\). All non-\(J\) factors in (30) are root-free on \(|x|\le2/3\), while \(J(x^6)\) has larger minimum root modulus than \(J(x^4)\). Coprimality completes the proof.

There is also the exact sign statement
\[
m(0,4)=0,\qquad
(-1)^am(a,4)
\begin{cases}
<0,&1\le a\le18,\\
>0,&a\ge19.
\end{cases}
\tag{40}
\]
For completeness, its certificate separates the four dominant poles of \(F_4(-y)\). Each residue-class amplitude exceeds \(1/25\), certified by rational interval arithmetic. Deforming the coefficient contour to \(|y|=2/3\) bounds the remaining contribution by
\[
225374008(3/2)^a.
\]
The dominant contribution wins for \(a\ge310\); exact recurrence checks cover \(0\le a\le309\). The rational arithmetic is supplied in `rows_b4_sign.py`.

**Theorem 7: an exact fifth-row expression and scalar recurrence.**

For the relevant odd-total cores of lengths \(j=4,5\), put
\[
B_j=-\mathbf1-M_{j2}F_2-M_{j3}F_3.
\tag{41}
\]
The lower functions are explicit:

- an odd/even pair has \(F_2=-(1+x)^{-2}\);
- one odd core and even cores \(E,F\) have
  \[
  F_3=\frac{2}{(1+\mathbf1_{\{E=F\}})(1+x)^3};
  \]
- three odd cores have the rational formula of ANS-093. Alternatively, without importing that formula, the completely specified transfer identity is
  \[
  F_3=H_3(M_{32}H_2\mathbf1-\mathbf1).
  \]

Every four-core target from five odd cores consists of three odd cores and one even core \(E\). Its homogeneous inverse factors as
\[
(I+xS_E)^{-1}H_3,
\]
where \(H_3\) acts on the three odd positions. Therefore
\[
\boxed{
F_5(x)=
\left[
H_5\left(
B_5-M_{54}(I+xS_E)^{-1}H_3B_4
\right)
\right]_{(3,3,3,3,3)}.
}
\tag{42}
\]
All kernels and packing predicates in this expression have been defined above. Thus (42) contains no unknown Möbius functions. It is the practical exact fifth-row generating-function expression.

The empty-even-bin alternative in \(M_{54}\) must not be omitted. It can occur only when the original pair sum is \(6\) and all three singleton odd bins are bumped. That boundary case is checked by assigning the five original odd cores to the three odd targets.

Here is also a completely explicit, though impractically large, constant-coefficient scalar recurrence.

Set
\[
\mathcal R=24!\,100^{24},\qquad
A=\operatorname{diag}(T_0,T_1,\ldots,T_5),\quad T_0=(1).
\]
The dimension of \(A\) is
\[
1+1+2+5+14+42=65.
\]
Put \(M=65^{28}\), and define the finite integer polynomial
\[
\boxed{
Q_5^*(y)=
(1-y)
\prod_{h=1}^{\mathcal R}
\prod_{(e_1,\ldots,e_{28})\in\{0,\ldots,\mathcal R\}^{28}}
\det\!\left(
I_M-y^h\bigotimes_{i=1}^{28}A^{e_i}
\right)^{24}.
}
\tag{43}
\]
Write \(Q_5^*=\sum_{j=0}^{d_*}q_jy^j\), and \(g_a=(-1)^am(a,5)\). Then
\[
\boxed{
g_a=-\sum_{j=1}^{d_*}q_jg_{a-j}
\quad\text{for }a>d_*+26\mathcal R+24\mathcal RM.
}
\tag{44}
\]

*Proof of the explicit bound.* In the longest merge sequence \(5\to4\to3\to2\to1\), the variable endpoint positions number
\[
(5+4)+(4+3)+(3+2)+(2+1)=24.
\]
There are at most \(2(5+4+3+2)=28\) variable empty intervals. Fix parities and write each size as \(2u+\epsilon\). All defining affine comparisons have coefficients and constants of absolute value at most \(100\): they involve sums of at most five sizes, sorted-position comparisons, and shifts bounded by five bumps.

After homogenization in dimension \(25\), primitive extreme-ray coordinates are bounded by \(\mathcal R\), using \(24\times24\) cofactors. A simplicial decomposition with fundamental parallelepipeds yields base coordinates at most \(26\mathcal R\) and at most 24 free rays. Total cost is \(H=u_{\rm final}-7\). Each ray has cost between \(1\) and \(\mathcal R\); each gap-exponent slope lies between \(0\) and \(\mathcal R\).

Every ray denominator in (26) therefore divides a determinant included in (43). Padding unused tensor factors by an invariant one-dimensional identity block is legitimate. Multiplicity 24 covers repeated ray factors. The adjugate degree bound gives
\[
\deg(Q_5^*(y)F_5(-y))
\le d_*+26\mathcal R+24\mathcal RM.
\]
Taking coefficients proves (44). ∎

This proves an actual finite scalar recurrence, not merely its existence. It has not been expanded or used for numerical computation. The reduced practical numerator and denominator of row \(5\) remain uncomputed.

**Exact state counts and operator sizes.**

Starting from \(b\) equal odd cores, every sorted nonnegative offset tuple is reachable by singleton bumps. Through total bump budget \(A\), the number of absolute-position states is
\[
[z^A]\frac1{1-z}\prod_{i=1}^b\frac1{1-z^i}.
\tag{45}
\]
If common translation is discarded, the corresponding homogeneous gap count is
\[
[z^A]\frac1{1-z}\prod_{i=1}^{b-1}\frac1{1-z^i}.
\tag{46}
\]
The latter quotient is not a closed state space for the full Möbius recurrence.

| \(b\) | Budget \(A\) | Normalized gap states | Absolute-position states |
|---:|---:|---:|---:|
| 4 | 20 | 358 | 717 |
| 4 | 100 | 30,787 | 214,776 |
| 4 | 200 | 234,073 | 3,095,037 |
| 5 | 20 | 717 | 1,125 |
| 5 | 100 | 214,776 | 1,016,288 |
| 5 | 200 | 3,095,037 | 27,007,575 |

For fixed \(b\), the two counts are asymptotic to
\[
\frac{A^{b-1}}{((b-1)!)^2},
\qquad
\frac{A^b}{(b!)^2},
\]
respectively.

For the raw nonempty-bump kernel, with each cost-\(h\) edge weighted \(t^h\),
\[
\boxed{\|K_b(t)-I\|_\infty=(1+t)^b-1\qquad(t\ge0).}
\tag{47}
\]
The upper bound counts subsets of labeled occurrences; equality occurs at distinct, sufficiently separated sites. The singleton kernel has norm \(b\). A weight depending only on the number of occupied blocks does not repair this: at separated sites every singleton move preserves that number.

For the empty-site matrices,
\[
\boxed{
\dim T_c=\operatorname{Cat}_c,\qquad
\|T_c\|_\infty=\operatorname{Cat}_c,\qquad
\operatorname{rank}T_c=2^{c-1}.
}
\tag{48}
\]
The alternating word gives the maximum row sum. Rows depend only on their right mask, proving the rank upper bound. For each mask \(S\), concatenate blocks \(L^kR^k\) whose internal boundaries are \(S\). Both masks equal \(S\). Their submatrix is
\[
\mathbf1_{\{S\cap T=\varnothing\}}
=\begin{pmatrix}1&1\\1&0\end{pmatrix}^{\otimes(c-1)},
\]
which is invertible. This proves the rank equality.

| \(c\) | Dyck states / raw norm | Rank |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 2 |
| 3 | 5 | 4 |
| 4 | 14 | 8 |
| 5 | 42 | 16 |

Thus the raw norms grow, while the cost-normalized weighted transfer (16) is uniformly bounded. These are different operators and should not be conflated.

**The diagonal and the improved exact algorithm.**

The computed diagonal is:

| \(a\) | \(m(a,a)\) |
|---:|---:|
| 1 | \(-1\) |
| 2 | \(-1\) |
| 3 | \(-3\) |
| 4 | \(-8\) |
| 5 | \(-18\) |
| 6 | \(-4\) |
| 7 | \(343\) |
| 8 | \(3,193\) |
| 9 | \(19,671\) |
| 10 | \(103,457\) |
| 11 | \(580,829\) |
| 12 | \(5,417,043\) |
| 13 | \(74,240,130\) |
| 14 | \(974,672,629\) |
| 15 | \(10,814,602,406\) |
| 16 | \(100,931,773,390\) |
| 17 | \(800,881,939,230\) |
| 18 | \(5,643,246,706,242\) |
| 19 | \(39,750,165,391,562\) |
| 20 | \(302,011,977,998,222\) |

In particular,
\[
|m(20,20)|^{1/40}=2.301445019\ldots.
\tag{49}
\]
This is a finite diagnostic, not an asymptotic diagonal estimate. A bound with exactly the form \(C^{a+b}\), without an extra prefactor, must have \(C\ge |m(20,20)|^{1/40}\).

For interval generation, put
\[
r(k)=2k\bmod3,\qquad s(k)=k\bmod2.
\]
A partition \(\lambda\) of \(2a+3b\), with parts at least two, lies above \((2^a,3^b)\) exactly when
\[
\sum r(\lambda_i)\le a,\qquad
\sum s(\lambda_i)\le b.
\tag{50}
\]
Indeed,
\[
k=2r(k)+3s(k)+6t(k),
\]
and each mass-six token can be spent as three twos or two threes. The mass and congruence equations give exactly the required global allocation.

Generate the interval and its distinct binary-merge edges. Instead of storing all reachability sets, compute
\[
f(v)=\mu((2^a,3^b),v)
\]
from the bottom. Give consecutive nonzero source coefficients distinct bits in a slab, propagate those bits by Boolean union along merge edges, and add each source weight once at each reached vertex. Only adjacent-rank frontiers are retained. Multiple paths and packings therefore never multiply a summand.

At each vertex, the accumulated value is precisely the sum over its strict predecessors, proving the lower Möbius recurrence. Zero sources need no bit. Rank-synchronous slabs can be processed independently and then summed.

For \(a=20\):

| Quantity | Exact value |
|---|---:|
| Interval vertices | 19,256,811 |
| Binary-merge edges | 485,359,297 |
| Nonzero lower Möbius coefficients | 6,285,528 |
| Sum of their absolute values | 11,667,338,329,683,282 |
| Peak resident memory | 4,804,018,176 bytes |
| Independent packing-audit identities | 145, all passed |

All stored integer conversions and accumulator bounds were checked. Deterministic partition keys were verified distinct throughout the generated interval; indexing therefore introduced no probabilistic correctness assumption.

The mass-100 audit independently used subset-sum packing for the top, all 49 two-bin targets, 48 triples containing a fixed \(2\), and 47 triples containing a fixed \(3\). There are 144 distinct targets because one triple occurs in both sweeps.

**Generalization and the exact remaining gap.**

For distinct sizes \(r<s\), take the repeated minimum size to be \(r\) and the initial core to be \(s^b\). All the recurrence, residue-chain, rationality and growth arguments apply without requiring coprimality:
\[
F_{s^b}^{(r)}(x)\in\mathbb Q(x),\qquad
|\mu(r^a,s^b)|\le D_b(R)R^a\quad(R>3).
\tag{51}
\]
A common divisor can also be removed because scaling preserves upper intervals.

For three sizes \(r<s<t\), with \(b,c\) fixed, use the core \((s^b,t^c)\). The series in the multiplicity of \(r\) is rational and satisfies (18) with \(j=b+c\). This does not control simultaneous growth of all three multiplicities.

For an arbitrary no-ones partition, choose its minimum part \(r\), remove its \(a\) copies, and apply the same construction to the remaining core. The complete operator system is
\[
(K+M)F=e_1,
\tag{52}
\]
with \(K\) block diagonal in core length and \(M\) strictly length-decreasing.

Equivalently, let \(M_0\) be the zero-bump proper-merge operator on lengths at most \(b\). Since \(M_0^b=0\), its inverse is the finite sum
\[
(I+M_0)^{-1}=\sum_{k=0}^{b-1}(-M_0)^k.
\]
Eliminating zero-cost merges gives a companion transfer in the repeated multiplicity. This is the full row transfer. The positive homogeneous transfer estimate alone does not bound this companion operator with the required amplitudes.

For the two-size target, the smallest exact analytic statement still needed is:

\[
\boxed{
\text{There exist }R>3,\ A\ge1\text{ such that }
\sup_{|x|=1/R}|F_b(x)|\le A^b
\quad\text{for every }b\ge1.
}
\tag{53}
\]

This is equivalent, after changing constants, to \(|m(a,b)|\le C^{a+b}\). The forward implication is Cauchy’s estimate. Conversely, a coefficient bound \(C^{a+b}\), evaluated at any \(R>\max(C,3)\), gives
\[
\sup_{|x|=1/R}|F_b(x)|
\le\frac{C^b}{1-C/R},
\]
and the fixed prefactor can be absorbed into \(A^b\).

The work above proves a common analytic disk and controls the homogeneous inverse. It does **not** prove (53). No sign-reversing involution controlling all merge epochs has been established.

Likewise, the general mass bound remains open. Its equivalence with an exponential bound for \(S(n)\) follows directly from scaling:
\[
T_0(n)\le S(n),\qquad
S(n)\le p(n)T_0(2n).
\]
Thus \(T_0(n)\le D^n\) would imply \(S(n)\le(2D^2)^n\).

**Verification ranges and retained artifacts.**

All computations below used exact integers, exact polynomials, or explicitly stated finite-field arithmetic.

| Check | Range / count | Result |
|---|---|---|
| Same-length packing criterion | \(r=1,\ldots,6\), core lengths \(1\)–\(5\), entries \(r+1,\ldots,r+7\): 65,016 candidates | All agree |
| Complete survivor identity, including \(a=0,1\) | 2,500 cases | All agree |
| Signed inverse versus positive fixed walks | 276 starts, 14,670 endpoint-degree pairs, cost at most 6 | All agree; bound \(3^h\) holds |
| Full spatial inverse/source formula versus definition | 33,439 cases, core entries \(3\)–\(13\), lengths \(2\)–\(7\), mass at most 43 | All agree |
| General-\(r\) formula versus definition | 21,082 cases, \(r=1,\ldots,6\), mass at most 48 | All agree |
| Mixed closed formula (27) | 2,642 cases, mass at most 58 | All agree |
| Fourth-row symbolic classification | All 256 orthants | No unresolved branch |
| Fourth-row polynomial proof | All 179 coefficients required by degree bound 178 | All agree |
| Additional chamber forcing checks | 768 finite-field evaluations from independent assignments | All agree |
| Fifth-row two-resolvent expression | Definition through \(a=12\); independent forward recurrence through \(a=16\) | All agree |
| New diagonal algorithm versus old full columns | All 384 two-size entries of mass at most 65 | All agree |
| New diagonal algorithm versus direct labeled grouping | All 153 nonempty pairs of mass at most 40 | All agree |
| Independent lower-entry verification | 43,566 coefficients in diagonals \(1\)–\(10\) | All agree |
| Mass-100 subset-sum audit | 145 identities | All agree |

The retained exact data include:

- Fourth-row rational function (`rows_b4_rational.json`, retained working artifact), proof certificate (`rows_b4_proof.json`, retained working artifact), degree certificate (`rows_b4_bound.json`, retained working artifact), and [coefficients through 270](../data/rows_b4_extended.csv).
- [Fifth-row coefficients through 110](../data/rows_b5_extended.csv), transfer checks (`rows_b5_resolvent_checks.json`, retained working artifact), and the full constructions in rows_finite.md (`rows_finite.md`, retained working artifact).
- [Diagonal through 20](../data/diag_diagonal.csv), rectangle through multiplicity 16 (`diag_rectangle16.csv`, retained working artifact), and algorithm proof (`diag_method.md`, retained working artifact).
- State counts (`transfer_state_counts.csv`, retained working artifact), raw norms (`transfer_norms.csv`, retained working artifact), explicit rate-\(3\) prefactors (`transfer_rate3_constants.csv`, retained working artifact), and artifact hashes (`artifact_sha256.json`, retained working artifact).
- Independent audit arguments are in review_rationality.md (`review_rationality.md`, retained working artifact), review_q108.md (`review_q108.md`, retained working artifact), review_b5_recurrence.md (`review_b5_recurrence.md`, retained working artifact), and review_spectral.md (`review_spectral.md`, retained working artifact).

A limited prior-work search was performed on **2026-12-06 JST**. It covered OEIS A369713, arXiv factorization/partition Möbius results, the `the-omega-institute/trureturing` repository and issues, and Left to Solve pull requests. The [Mirzavaziri–Yaqubi paper](https://arxiv.org/html/2611.18194v1) supplies the prior pointed mechanism. The GitHub searches returned the existing [sign-conjecture issue](https://github.com/the-omega-institute/trureturing/issues/31640) and Left to Solve PRs [81528](https://github.com/lefttosolve2/open-math-agents/pull/81528), [142845](https://github.com/lefttosolve2/open-math-agents/pull/142845), and [152491](https://github.com/lefttosolve2/open-math-agents/pull/152491). Direct OEIS retrieval failed. This was not an exhaustive novelty audit; no novelty claim is made.