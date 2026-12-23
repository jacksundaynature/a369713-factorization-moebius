# REQ-366: condition (**) for one-sided moves (R)

**Verdict — PROVED.** If a move (R) has \(X'=\varnothing\) and every member of \(X\) has shape T2 or T3a, then distinct members of \(X\) never overlap. No hypothesis (K) is needed.

The proof uses the full equivalence condition \(\mathrm c_{\mathrm{full}}\) in the published definition of (R), `moves.md`, lines 470–474. This dependency is essential to the argument below: equivalence is reflected for the particular non-realization families constructed in the proof.

All family sums and differences below are multiset operations.

## 1. Deleting a shared rewritten member

**PROVED — Lemma.** Let \(R,S\) be source realizations of a move (R) with \(X'=\varnothing\). Suppose a group \(k\) occurs as a member of both \(e_X(R)\) and \(e_X(S)\), and suppose
\[
e_X(f)=e_X(R)-\{k\},\qquad
e_X(h)=e_X(S)-\{k\}
\]
for non-realization families \(f,h\in D\). Then
\[
f\approx h.
\]

**Proof.** Write \(R',S'\) for the corresponding target realizations. Since \(X'=\varnothing\),
\[
\alpha=\Phi\circ e_X,\qquad
\Phi(e_X(R))=R',\qquad
\Phi(e_X(S))=S'.
\]

There are two cases.

**Case 1: \(k\) is a kernel group.** Removing one occurrence of \(k\) leaves every unit restriction unchanged. Therefore
\[
\alpha(f)=R'-\{\psi(k)\},\qquad
\alpha(h)=S'-\{\psi(k)\}.
\]
These families are equivalent: each leaves the same underlying multiset \(\psi(k)\) ungrouped, and each has the multiset of member sums
\[
y'-\{\sigma(\psi(k))\}.
\]

**Case 2: \(k\) is not a kernel group.** Then \(k\) is contained in a member of a source unit \(U\). Applying (U1) to either rewritten realization containing the member \(k\) shows that \(U\) occurs there and that this occurrence of \(k\) belongs to \(U\). Thus
\[
U\subseteq e_X(R),e_X(S).
\]
Moreover, the restriction of either rewritten realization to \(U\) is exactly \(U\): an outside member contained in a member of \(U\) would overlap \(U\), contrary to (U1).

Put
\[
V=a_U(U-\{k\}).
\]
The unit maps send tops to tops, so
\[
\alpha(f)=R'-U'+V,\qquad
\alpha(h)=S'-U'+V.
\]
Both families have the same content
\[
W'-\operatorname{cont}(U')+\operatorname{cont}(V)
\]
and the same multiset of member sums
\[
y'-\Sigma(U')+\Sigma(V),
\]
where \(\Sigma\) denotes the multiset of member sums. Consequently,
\[
\alpha(f)\approx\alpha(h).
\]

In both cases, \(\mathrm c_{\mathrm{full}}\), applied to the non-realization families \(e_X(f),e_X(h)\), reflects this equivalence and gives \(f\approx h\). \(\square\)

The unit case allows an arbitrary unit containing \(k\), with an arbitrary permitted local order isomorphism. It does not require \(k\) to be a singleton unit.

## 2. Splitting one class determines its original sum

**PROVED — Lemma.** Let \(R,S\) be realizations of the same pair \((W,y)\). Suppose \(g\in R\) and \(g'\in S\) are triples, and \(a\subset g\), \(b\subset g'\) are pairs. Define
\[
f=R-\{g\}+\{a\},\qquad
h=S-\{g'\}+\{b\}.
\]
If \(f\approx h\), then
\[
\sigma(g)=\sigma(g').
\]

**Proof.** Write
\[
g=a+\{x\},\qquad g'=b+\{z\},
\]
and put
\[
s=\sigma(g)=\sigma(a)+x,\qquad
t=\sigma(g')=\sigma(b)+z.
\]
Directly from the definition of the represented partition,
\[
[f]=y-\{s\}+\{\sigma(a),x\},\qquad
[h]=y-\{t\}+\{\sigma(b),z\}.
\]
Their equality, followed by multiset cancellation, gives
\[
\{\sigma(a),x,t\}
=
\{\sigma(b),z,s\}. \tag{1}
\]

If \(s>t\), every entry on the left of (1) is strictly smaller than \(s\), whereas the right contains \(s\). This is impossible. Interchanging the sides excludes \(t>s\). Hence \(s=t\). \(\square\)

## 3. Proof of (**)

**PROVED — Theorem.** Under the hypotheses of REQ-366, distinct \(g,g'\in X\) do not overlap.

**Proof.** Every \(g\in X\) is a class of some realization. Indeed, \(g\in M\) is contained in a realization class \(C\), and (N2) permits a proper containment only in the configuration
\[
g=uuu,\qquad C=uuuv\in X.
\]
The assumed shapes of \(X\) exclude that configuration. This uses `moves.md`, lines 252–257.

Suppose distinct \(g,g'\in X\) overlap. For T2 and T3a, every pair subgroup is a member of the expansion. Thus there is a pair \(k\) such that
\[
\varepsilon(g)=\{k,a\},\qquad
\varepsilon(g')=\{k,b\}.
\]
The notation includes multiplicities: for T3a, \(a=k\) or \(b=k\).

Choose realizations \(R\ni g\) and \(S\ni g'\), and define
\[
f=R-\{g\}+\{a\},\qquad
h=S-\{g'\}+\{b\}.
\]
Each is a family in \(D\), obtained by retaining a pair inside the indicated triple. Each leaves one element of \(W\) ungrouped, so neither is a realization.

Because \(a,b\) are pairs, they are outside \(X\). Consequently,
\[
e_X(f)=e_X(R)-\{k\},\qquad
e_X(h)=e_X(S)-\{k\}.
\]
Section 1 therefore gives
\[
f\approx h.
\]
Section 2 now gives
\[
\sigma(g)=\sigma(g').
\]

Finally, both triples contain the same pair \(k\). Write
\[
g=k+\{r\},\qquad g'=k+\{r'\}.
\]
Equality of their sums implies
\[
\sigma(k)+r=\sigma(k)+r',
\]
hence \(r=r'\) and \(g=g'\), a contradiction. \(\square\)

**PROVED — Consequence.** The proposed counterexample route consisting of a one-sided move (R), T2/T3a expansions, and a failure of (**) is impossible, regardless of the accompanying units.

## 4. Dependencies and multiplicities

**PROVED.** The argument uses:

- (N2) to ensure that every member of \(X\) occurs as a realization class;
- the published admissible rewriting properties;
- (U1), the formula for \(\Phi\), and realization correspondence (b);
- \(\mathrm c_{\mathrm{full}}\) to reflect the target equivalence;
- positivity of the entries.

The balance identity, exchange lemma, and the earlier exclusion of realization classes \(k,a,b\) are unnecessary for this proof.

All deletions remove **one occurrence**. In particular, for \(g=uuu\),
\[
\varepsilon(g)=\{uu,uu\},\qquad
e_X(R)-\{uu\}
=e_X\bigl(R-\{uuu\}+\{uu\}\bigr).
\]
Thus the repeated expansion member causes no exception.

Cancellation in Section 1 takes place in the ordinary target system, where \(X'=\varnothing\). No cancellation property is assumed for transported equivalence in the rewritten source system. The transfer back uses precisely \(\mathrm c_{\mathrm{full}}\).

## 5. Independent finite verification

**NUMERICAL.** The independent program `check.py`, with output `check_results.json`, was written and executed in the assigned working folder (now [`v28/referee/ans366/`](../scripts/general-intervals/v28/referee/ans366/)). Its final execution exited successfully.

It checked the local calculation in Section 2 for all triples with entries in \(1,\ldots,8\), and all choices of pair subgroups: **82,944 ordered cases, zero failures**.

It also reconstructed from the definitions
\[
W=\{7,10^2,11,13,17\},\qquad y=\{31,37\}.
\]
This pair is reduced and sum-free and has exactly two realizations:
\[
R=\{10\cdot10\cdot11,\;7\cdot13\cdot17\},
\]
\[
S=\{10\cdot10\cdot17,\;7\cdot11\cdot13\}.
\]
The admissible set
\[
X=\{10\cdot10\cdot11,\;10\cdot10\cdot17\}
\]
has shared expansion member \(k=10^2\). The corresponding deleted families represent
\[
\{10,21,37\}\quad\text{and}\quad\{10,27,31\},
\]
respectively, and hence are inequivalent.

**PROVED, using the theorem.** This concrete admissible rewriting cannot participate in a move (R) with that \(X\) and \(X'=\varnothing\).

The finite computations supplement the proof; the theorem has no bound on values, rank, realizations, or units. No network, Lean, or external priority search was used, and no novelty claim is made.