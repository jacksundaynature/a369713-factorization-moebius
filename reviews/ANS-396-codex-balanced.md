**REQ-396 — A proved obstruction to absolute-value bounds from the reduced core recurrence**

**Result: option (3).** The positive majorant obtained by taking absolute values in the support-reduced core recurrence grows faster than every exponential, even on the diagonal \(a=b\). This remains true if all contributions from smaller total exponents are first evaluated exactly.

Thus the obstruction survives the previously established elimination of pure-colour blocks and repeated size-two blocks. It concerns the majorant, **not** the Möbius values themselves. The existence of an absolute \(A\) satisfying
\[
|\nu(a,b)|\le A^{a+b}
\]
remains open.

The argument below upgrades the numerical core-majorant obstruction in ANS-125 §2.1 into a proved impossibility theorem. The integer-partition chain construction is already present in ANS-116 §2 and is reproduced with attribution.

**1. The recurrence and the class of methods excluded**

Use the established universal poset of nonsingleton blocks. Its elements are finite multisets of vectors in \(\mathbb N^2\) of coordinate sum at least two. Write \(Q\preceq P\) if the blocks of \(Q\) can be assigned to the blocks of \(P\), with the sum assigned to each block bounded coordinatewise by that block. Unused capacity represents singleton blocks.

Put
\[
w(P)=\mu(\varnothing,P),\qquad
\sigma(P)=\sum_{v\in P}v.
\]
In particular,
\[
\nu(a,b)=w(\{(a,b)\})\qquad(a+b\ge2).
\]

A **core** is a multiset of blocks \((i,j)\) satisfying
\[
i,j\ge1,\qquad i+j\ge3.
\]
The empty core is included. Let
\[
\mathcal A=\{(2,0),(1,1),(0,2)\},
\]
and define
\[
c(P,Q)=
\sum_{S\subseteq\mathcal A}
(-1)^{|S|}
\mathbf1_{\{Q\sqcup S\preceq P\}}.
\tag{1}
\]

The support-reduced recurrence established in ANS-120 §6, equations (19)–(20), is
\[
w(\varnothing)=1,\qquad
w(P)=-\sum_{\substack{Q\text{ core}\\Q\prec P}}c(P,Q)w(Q).
\tag{2}
\]
It incorporates the cancellations eliminating pure blocks of size at least three and repeated size-two blocks.

Its least nonnegative recursive majorant is
\[
M(\varnothing)=1,\qquad
M(P)=\sum_{\substack{Q\text{ core}\\Q\prec P}}
|c(P,Q)|M(Q).
\tag{3}
\]
Induction gives \(|w(P)|\le M(P)\).

The excluded methods are precisely those producing a nonnegative supersolution
\[
B(\varnothing)\ge1,\qquad
B(P)\ge
\sum_{Q\prec P}|c(P,Q)|B(Q).
\tag{4}
\]
Every such \(B\) satisfies \(B\ge M\). This includes positive state reweightings of the same inequalities, after undoing the reweighting.

**Theorem.** Let
\[
N=q(q+1),\qquad
A_q=q!\prod_{j=1}^{q-1}(j!)^2.
\]
Then
\[
\boxed{M(\{(3N,3N)\})\ge A_q^2.}
\tag{5}
\]
Consequently,
\[
\boxed{
\limsup_{k\to\infty}
M(\{(k,k)\})^{1/(2k)}=\infty.
}
\tag{6}
\]
In particular, no supersolution of (4) can have an exponential bound at all diagonal one-block endpoints.

**2. A coefficient identity and exact nonzero seeds — PROVED**

First observe that
\[
Q\preceq P,\quad \sigma(Q)=\sigma(P)
\quad\Longrightarrow\quad
c(P,Q)=1.
\tag{7}
\]
Indeed, total capacity is already exhausted by \(Q\), so \(Q\sqcup S\preceq P\) is impossible for every nonempty \(S\subseteq\mathcal A\). Only \(S=\varnothing\) contributes to (1).

Thus every strict coarsening within a fixed exponent vector remains an edge of weight one in the positive recurrence.

We also need nonzero seeds. Set
\[
u=(2,1),\qquad v=(1,2),\qquad
P_{r,s}=\{u^r,v^s\}.
\]

**Lemma.** For all \(r,s\ge0\),
\[
\boxed{w(P_{r,s})=1.}
\tag{8}
\]

**Proof.** A core block fitting inside \(u\) or \(v\) must equal its receiving block: all core blocks have size at least three, and both receiving blocks have size three. Hence the core predecessors of \(P_{r,s}\) are exactly
\[
P_{i,j},\qquad 0\le i\le r,\quad 0\le j\le s.
\]

After placing \(P_{i,j}\), the remaining capacities are \(d=r-i\) copies of \(u\) and \(e=s-j\) copies of \(v\). Directly from the possible placements of the three atoms,
\[
c(P_{r,s},P_{i,j})=
\begin{cases}
1,&(d,e)=(0,0),\\
-1,&(d,e)=(1,0)\text{ or }(0,1),\\
1,&(d,e)=(1,1),\\
0,&\text{otherwise}.
\end{cases}
\tag{9}
\]

For completeness:

- One \(u\)-bin admits the atoms \((2,0)\) and \((1,1)\), but not their pair; its alternating sum is \(-1\). One \(v\)-bin is symmetric.
- One \(u\)-bin and one \(v\)-bin admit all three atoms individually and every pair, but not the triple; the sum is \(1-3+3=1\).
- At least two bins of only one type admit both available atoms together, giving zero.
- If both types occur and at least three bins remain, all subsets of the three atoms fit, again giving zero.

Equation (2) therefore becomes
\[
w(P_{r,s})
=w(P_{r-1,s})+w(P_{r,s-1})-w(P_{r-1,s-1}),
\]
with negative indices omitted and \(w(P_{0,0})=1\). Induction proves (8). \(\square\)

The same calculation gives an exact expression for the positive seed majorant:
\[
M(P_{r,s})
=M(P_{r-1,s})+M(P_{r,s-1})+M(P_{r-1,s-1}),
\]
so
\[
M(P_{r,s})
=\sum_{j=0}^{\min(r,s)}
\binom rj\binom sj2^j.
\tag{10}
\]
These are the Delannoy numbers. Only \(M(P_{N,N})\ge1\) is needed below.

**3. Integer-partition histories inside the reduced kernel — PROVED**

Let \(\mathcal I_N\) be the poset of integer partitions of \(N\), ordered by merging parts, and let \(S_N\) count its saturated chains from \(1^N\) to \((N)\).

For \(\lambda,\kappa\vdash N\), define
\[
\Phi(\lambda,\kappa)
=\{\lambda_i u:i\}\sqcup\{\kappa_jv:j\}.
\tag{11}
\]
Every such state is a core with total exponent vector
\[
\sigma(\Phi(\lambda,\kappa))=(3N,3N).
\]

The vectors \(u,v\) are linearly independent, and their positive rays are disjoint. Therefore \(\Phi\) is injective.

Choose a saturated chain in \(\mathcal I_N\) for the \(u\)-blocks and another for the \(v\)-blocks. Perform all merges in the first chain, then all merges in the second. This yields a distinct core path
\[
P_{N,N}
\longrightarrow
\{Nu,Nv\}.
\]
Finally merge these two blocks:
\[
\{Nu,Nv\}\longrightarrow\{(3N,3N)\}.
\]

There are \(S_N^2\) distinct paths obtained this way. Every edge preserves the total exponent vector, so every edge has coefficient \(c=1\) by (7).

Expanding the nonnegative recurrence (3), or inducting on its directed acyclic graph, now gives
\[
M(\{(3N,3N)\})
\ge S_N^2M(P_{N,N})
\ge S_N^2.
\tag{12}
\]

This argument counts states and paths between states. It introduces no multiplicities from different assignments realizing the same comparison.

**4. The superexponential chain bound — PROVED**

Here is the construction from ANS-116 §2.

Take \(N=q(q+1)\). For a Young diagram \(\rho\) contained in a \(q\times q\) square, associate the integer partition
\[
\Lambda(\rho)=
\bigl(\rho_1+1,\ldots,\rho_{\ell(\rho)}+1,\,
1^{\,N-|\rho|-\ell(\rho)}\bigr).
\tag{13}
\]
The number of singleton parts is nonnegative because
\[
|\rho|+\ell(\rho)\le q(q+1)=N.
\]

Adding a cell to an existing row merges one singleton with the corresponding nonsingleton part. Starting a new row merges two singleton parts into a part of size two. The required singletons are available: the enlarged diagram still satisfies the displayed capacity inequality.

The map is injective, since subtracting one from each nonsingleton part recovers the diagram. Thus each saturated Young-diagram chain from the empty diagram to the square gives a distinct saturated merge chain
\[
1^N\longrightarrow ((q+1)^q).
\]
Append a fixed saturated chain to \((N)\).

Order the square’s cells by increasing \(i+j\), with arbitrary order within each antidiagonal. Every initial segment is a Young diagram. The antidiagonal lengths are
\[
1,2,\ldots,q-1,q,q-1,\ldots,2,1.
\]
Consequently,
\[
S_{q(q+1)}
\ge q!\prod_{j=1}^{q-1}(j!)^2=A_q.
\tag{14}
\]
Combining (12) and (14) proves (5).

To see superexponential growth without an asymptotic estimate, put \(q=2h\). At least \(2h+1\) antidiagonals have length at least \(h\), so
\[
A_{2h}\ge(h!)^{2h+1}.
\]
For \(N=2h(2h+1)\), equation (5) gives
\[
M(\{(3N,3N)\})^{1/(6N)}
\ge(h!)^{1/(6h)}
\longrightarrow\infty.
\]
This proves (6).

More quantitatively, Stirling’s estimate gives
\[
\log A_q=q^2\log q+O(q^2).
\]
Along \(k=3q(q+1)\),
\[
\log M(\{(k,k)\})
\ge\left(\frac13-o(1)\right)k\log k.
\tag{15}
\]
Equivalently, in terms of total exponent \(n=2k\), the lower bound is
\[
\exp\!\left(\left(\frac16-o(1)\right)n\log n\right).
\]

**5. Even exact evaluation of all smaller totals does not rescue this triangle inequality — PROVED**

The obstruction is stronger than failure of the particular majorant (3).

Fix \(t=(3N,3N)\). Suppose every weight at a smaller total exponent vector is known exactly, and define
\[
g_t(P)=
-\sum_{\substack{Q\prec P\\\sigma(Q)\ne t}}
c(P,Q)w(Q),
\qquad \sigma(P)=t.
\tag{16}
\]
Using (7), the exact fixed-total system is
\[
w(P)=g_t(P)-
\sum_{\substack{Q\prec P\\\sigma(Q)=t}}w(Q).
\tag{17}
\]

Taking the triangle inequality only at this stage produces
\[
B_t(P)=|g_t(P)|+
\sum_{\substack{Q\prec P\\\sigma(Q)=t}}B_t(Q).
\tag{18}
\]

There is no proper core predecessor of \(P_{N,N}\) with the same total: every core block fitting into a seed bin must equal that bin. Thus (8) implies
\[
g_t(P_{N,N})=1,\qquad B_t(P_{N,N})=1.
\]
The paths from §3 survive unchanged in (18), giving
\[
\boxed{B_t(\{t\})\ge S_N^2.}
\tag{19}
\]

Hence exact cancellation among **all smaller-total contributions** is insufficient if one subsequently bounds the fixed-total predecessor sum term by term.

This identifies the precise failing step:
\[
\left|g_t(P)-\sum_{\substack{Q\prec P\\\sigma(Q)=t}}w(Q)\right|
\le
|g_t(P)|+
\sum_{\substack{Q\prec P\\\sigma(Q)=t}}|w(Q)|.
\]

There is actual cancellation available in these histories. In the fixed-total core poset, the interval
\[
[P_{N,N},\{Nu,Nv\}]
\]
is isomorphic to \(\mathcal I_N\times\mathcal I_N\). Indeed, linear independence of \(u,v\) forces every intermediate block assigned to \(Nu\) to contain only \(u\)-blocks, and likewise for \(Nv\).

For \(N\ge3\), the bottom-to-top Möbius number of \(\mathcal I_N\) is zero: it has the unique atom \((2,1^{N-2})\). Therefore this product interval also has Möbius number zero, despite containing at least \(S_N^2\) saturated histories.

This last Möbius number belongs to the **fixed-total core poset**; it is not \(w(\{Nu,Nv\})\). It demonstrates exactly why summing histories with signs can remove an obstruction that absolute-value propagation retains.

**6. Exact numerical verification**

The independent verifier `verify.py` starts from binary splits of vector blocks, enumerates the full poset \(V_{6,6}\), and computes lower Möbius values from the definition. It then evaluates (1) using membership in the independently generated downsets.

The completed command was:
```text
python3 verify.py 6
```

The exact results are retained in `verification.json`.

| Check | Completed range or count |
|---|---:|
| Full states of \(V_{6,6}\) | 1,043 |
| Core states, including the empty core | 163 |
| Comparable strict core-pair coefficients checked | 3,824 |
| Same-total strict coefficients checked to equal \(1\) | 216 |
| Seed coefficients checked against (9) | 33 |
| Seed weights checked to equal \(1\), and majorants against (10) | 11 |

The signed reduced recurrence agreed with the definition-level weights for every nonempty core in that computation.

| \(k\) | Exact \(\nu(k,k)\) | Exact \(M(\{(k,k)\})\) |
|---:|---:|---:|
| 2 | \(-1\) | 3 |
| 3 | \(-3\) | 13 |
| 4 | \(-8\) | 210 |
| 5 | \(-18\) | 4,482 |
| 6 | \(-4\) | 142,088 |

The verifier also checked injectivity and every one-cell transition of (13) for all diagrams in \(q\times q\) squares, \(1\le q\le4\), and independently counted saturated integer-partition chains:

| \(q\) | \(N=q(q+1)\) | \(A_q\) | Exact \(S_N\) |
|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 |
| 2 | 6 | 2 | 11 |
| 3 | 12 | 24 | 39,700 |
| 4 | 20 | 3,456 | 71,158,660,160 |

These computations are supporting checks. The impossibility theorem follows from the written argument for all \(q\).

The attempted `nice -n 15` priority change was denied by the environment; no alternative priority-changing mechanism was attempted. No \(8\times8\) verification is claimed.

**7. Prior work, scope, and remaining gap**

The relevant distinctions from earlier work are:

- ANS-116 §2 already proves superexponential growth of raw merge histories. The Young-diagram construction above is reused from that report.
- ANS-120 §6 establishes the reduced kernel \(c(P,Q)\).
- ANS-125 §2.1, particularly lines 77–85, reports rapidly growing values of its positive majorant. The present argument supplies an asymptotic proof for that reduced-core majorant.
- Equation (19) additionally excludes taking absolute values within a fixed total even after all smaller-total source terms have been evaluated exactly.

External searches on 2026-12-24 JST covered OEIS A369713, multiset-partition Möbius functions and majorants, an arXiv-scoped search, and searches scoped to `the-omega-institute/trureturing` and Left to Solve pull requests. The [OEIS entry](https://oeis.org/A369713) records the original polynomial-growth conjecture. The search also located [Hersh–Kleinberg’s multiplicative deformation](https://pages.uoregon.edu/plhersh/muquestions.pdf), which studies a different function. The repository-scoped searches supplied no relevant indexed result establishing this obstruction; they were not exhaustive repository audits. No priority claim is made.

The working folder of another, independent run was not read. No Lean run or outward write was performed.

**Precisely proved:** the defined absolute-value core recurrences cannot yield an exponential diagonal bound, including when their smaller-total sources are exact.

**Still open:** an exponential bound for \(|\nu(a,b)|\), any enlargement of its proved region, and a useful uniform estimate after fixed-total histories have been summed with their signs.

---

*Editorial note (2026-12-24; added on publication, not part of the report).* Refereed in [ANS-396-claude-referee.md](ANS-396-claude-referee.md): (5), (6) and (19) are correct. The wording of Section 5 after (19) should be read with the correction in item 9 of that report: only the iterated bound (18) is excluded, not a single application of the triangle inequality at the top, which is the open condition (27) of ANS-120. The growth is proved along the subsequence of Section 4. ANS-123, Section 2.5, already states without proof that iterated absolute values meet a superexponential number of chains. The results, with full proofs, are in Appendix B of [paper 2](../papers/moebius-order/paper.md). The programs named in Section 6 are not published. One sentence on working folders was reworded. SHA-256 of the report before these changes: `80cff5e8252b203f51db53fbb3ea9b3b7b816c7187d4b9cdc918634ac2df62d4`.
