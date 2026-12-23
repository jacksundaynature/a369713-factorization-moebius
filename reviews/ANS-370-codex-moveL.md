# Referee report for REQ-370: `moveL.md`

**Verdict: ACCEPT, with a scope clarification to Remark (2).** Lemma L.0, Propositions L.1 and L.3, and Corollaries L.2 and L.4 are **CORRECT** for arbitrary admissible \(X,X'\), with all four shapes allowed.

The shared-type crossing transfers as claimed. The unit argument in L.3 is valid even when the local unit map does not act member by member.

The back-and-forth observation is correct for kernel members and singleton-pair units. For larger units, the proved conclusion is return to the same unit, rather than necessarily the same member. The proposed intermediate-pair construction remains **unconfirmed**. A small example below shows that source stability alone supplies neither an ordinary intermediate presentation nor the overlap condition used in Theorem K.3.

All manuscript line references below are to the version of the working note `moveL.md` that was submitted for this review (not included; its results are now in Section 34 of [`moves.md`](../papers/general-intervals/moves.md): L.0 is Lemma 34.2, L.1 is Proposition 34.3, L.2 is Corollary 34.4, L.3 is Proposition 34.5, L.4 is Corollary 34.6). **PROVED** denotes mathematical arguments; **NUMERICAL** denotes finite computations performed in this review; **HEURISTIC** denotes proposed further work.

## 1. Item-by-item verdicts

| Item | Lines | Verdict |
|---|---:|---|
| Lemma L.0(1): sources within one realization | 11, 14 | **CORRECT** |
| Lemma L.0(2): deletion and source equality | 12, 16 | **CORRECT**, all four shapes |
| Proposition L.1 | 18–20 | **CORRECT**, including singleton-pair units |
| One-sided specialization | 22 | **CORRECT** |
| Corollary L.2 | 24–26 | **CORRECT**, including shared type |
| Proposition L.3 | 28–34 | **CORRECT**, with the decoding argument expanded below |
| Corollary L.4 | 36–38 | **CORRECT**, including arbitrary units |
| Recovery of Lemma 33.12 | 40 | **CORRECT** |
| Remark (1) | 42 | **CORRECT** |
| Remark (2), back-and-forth descent | 43 | **CORRECT** in the memberwise setting; **GAP in scope** if intended to include larger units |
| Computational statements | 47–54 | **CORRECT** as qualified reports; code and logs audited, aggregate searches not rerun |
| Open item 1 | 58 | Appropriately qualified |
| Open item 2, intermediate pair | 59 | Appropriately labelled **unchecked**; source stability alone is insufficient |

## 2. Lemma L.0

### 2.1 Sources within one realization

**CORRECT — PROVED, lines 11 and 14.**

Suppose distinct groups \(s_1,s_2\) in a realization both produce the same rewritten member \(m\). If both were unexpanded, both would equal \(m\), contradicting their distinctness. Thus assume \(s_1\in X\), with apex \(u\).

For T3a, T3b and T4a, every expansion member contains \(u\) at least twice. Consequently \(s_2\) contains \(u\) twice, contrary to (A). For T2, either the same argument applies to \(m=uu\), or \(m=uv\) makes \(s_2\) overlap \(s_1\), again contrary to (A).

The qualification “as a group” is appropriate: repeated copies of an unexpanded class can occur, but they have the same group as source.

### 2.2 Deletion signatures determine the source

**CORRECT — PROVED, lines 12 and 16.**

For a common member \(m\), the displayed construction gives
\[
f_R=
\begin{cases}
R-\{m\},&s=m,\\
R-\{s\}+\{m^*\},&s\in X.
\end{cases}
\]
The complement \(m^*\) lies outside \(X\). Besides pairs, the only possibilities requiring justification are
\[
uuv\subsetneq uuuv,\qquad uuu\subsetneq uuuu,
\]
and (N2) excludes membership of these complements in \(X\).

Thus
\[
e_X(f_R)=e_X(R)-\{m\}.
\]
The family is below \(R\) and omits some original elements from its grouped content, so it is not a realization.

The implication
\[
f_R\approx f_S\Longrightarrow s=s'
\]
uses only the deletion-signature calculation in Lemma 33.12, not its one-sided hypothesis. For completeness, its essential steps are as follows.

If \(s=m\), the content loss has \(|m|\) elements. If \(s\in X\), it has \(|m|-1\) elements. Equality of contents therefore excludes one unchanged source and one expanded source.

For two expanded sources, equality of contents and member-sum multisets gives
\[
s-m^*=s'-m'^*
\]
and
\[
\{\sigma(s),\sigma(m'^*)\}
=
\{\sigma(s'),\sigma(m^*)\}.
\]
Positivity, with each complement having smaller sum than its source, forces
\[
\sigma(s)=\sigma(s'),\qquad
\sigma(m^*)=\sigma(m'^*).
\]

The possible expanded sources are exactly:

| Common member \(m\) | Possible source | Complement |
|---|---|---|
| \(aa\) | \(aab,\ aaa,\ aaaa,\ aaab\) | \(ab,\ aa,\ aaa,\ aab\) |
| \(ab\), \(a\ne b\) | \(aab,\ bba\) | \(aa,\ bb\) |
| \(aab\), \(a\ne b\) | \(aaab\) | \(aa\) |
| \(aaa\) | \(aaaa\) | \(aa\) |

The content loss distinguishes the two possibilities for \(ab\); a triple member determines its source immediately. For \(aa\), equal complement sums either determine the same source, contradict positivity or distinctness of letters, or produce one of
\[
b=2a,\qquad b=a+b'.
\]
These last possibilities violate sum-freeness, using respectively the groups \(aa\) and \(ab'\) contained in the proposed sources.

Conversely, equal sources give identical content losses and identical changes to the multiset of sums. Fact (E) then gives \(f_R\approx f_S\).

No assumption about \(X'\) enters this argument.

## 3. Proposition L.1 and Corollary L.2

### 3.1 Proposition L.1

**CORRECT — PROVED, lines 18–20.**

For a kernel member, deleting one occurrence changes only the kernel contribution:
\[
\Phi(e_X(R)-\{k\})
=e_{X'}(R')-\{\psi(k)\}.
\]

For a singleton-pair unit \(\{k\}\), Lemma 33.2 says its image is another singleton-pair unit \(\{K\}\). The local map sends the empty family to the empty family. Condition (U1) accounts for every occurrence of \(k\), so deletion again gives
\[
\Phi(e_X(R)-\{k\})
=e_{X'}(R')-\{K\}.
\]

Decoding injectivity identifies the images of the deletion families with the corresponding target deletion families. Applying \(\mathrm c_{\mathrm{full}}\) and then L.0 on each side proves
\[
\operatorname{src}_R(k)=\operatorname{src}_S(k)
\iff
\operatorname{src}_{R'}(K)=\operatorname{src}_{S'}(K).
\]

This argument also applies when a kernel member is a triple. No pair restriction is needed in the kernel case.

### 3.2 Corollary L.2

**CORRECT — PROVED, lines 24–26.**

The original crossing gives distinct sources of \(k\). Proposition L.1 gives distinct target sources \(t,t'\) of \(K\).

At least one target source differs from \(K\). Suppose it is \(t\). Then \(t\in X'\), with \(K\in\varepsilon(t)\). If \(t\) also occurred in the other target realization, L.0(1) would force its source of \(K\) to be \(t\), contradicting \(t\ne t'\). Hence \(t\) defines the required crossing.

The proof does not assume that the other original source is unexpanded. It therefore covers **shared type** directly. The target crossing may have either type, and its direction may reverse.

## 4. Proposition L.3: arbitrary units

**CORRECT — PROVED, lines 28–34.**

This is the substantive extension beyond memberwise transport. The proof is valid. Two details deserve explicit expansion.

### 4.1 The source multiset \(T\)

Assume every member of \(U'\) has the same source in \(R'\) and \(S'\).

In line 32, \(T\) should be understood as the multiset of **source-class occurrences touched by \(U'\), each occurrence included once**.

For an unexpanded source \(t\), all its occurrences in the rewritten realization belong to \(U'\), by (U1). Their number is therefore determined by the multiplicity of \(t\) in \(U'\).

An expanded source occurs only once, by (A), even when it supplies two equal members, as in T3a. If several members of \(U'\) come from that source, the source is included once.

Thus the source assignments and \(U'\) determine \(T\), and the same \(T\) works for \(R'\) and \(S'\).

For
\[
V=a_U(U-\{m\}),
\qquad
P=(e_{X'}(T)-U')+V,
\]
the family \(P\) is consequently independent of the choice between \(R'\) and \(S'\).

### 4.2 Why decoding cannot cross the boundary

The critical sentence in line 34 is:

> “The first would be contained in a class of \(R'-T\) and the second in a class of \(T\).”

This includes members introduced by the possibly non-memberwise map \(a_U\). Indeed,
\[
V\preceq U'.
\]
Every member of \(V\) is therefore contained in a member of \(U'\), and that member is contained in its original source class in \(T\). Members of \(e_{X'}(T)-U'\) have the same containment property.

Suppose an expansion \(\varepsilon(g')\) used one occurrence from
\[
e_{X'}(R'-T)
\]
and one from \(P\). The first occurrence lies inside a class of \(R'-T\), and the second inside a class of \(T\). These are distinct class occurrences of \(R'\). Hence the two expansion members pack into \(R'\), giving
\[
\varepsilon(g')\in D',
\]
contrary to (B).

Therefore decoding separates:
\[
c_{X'}\bigl(e_{X'}(R'-T)+P\bigr)
=(R'-T)+c_{X'}(P).
\]
The decoding of \(P\) is legitimate: \(P\) is a subfamily of an element of the rewritten system, which is a lower ideal, so \(P\in e_{X'}(D')\).

Putting \(p=c_{X'}(P)\), we obtain
\[
\alpha(f_R)=(R'-T)+p,\qquad
\alpha(f_S)=(S'-T)+p.
\]
Their contents and member-sum multisets agree. Fact (E), equivalence reflection, and L.0 imply equality of the original sources of \(m\).

Repeating for each \(m\in U\) proves one implication; applying the same argument to the inverse move proves the converse.

**Recommended clarification:** add the explanation \(V\preceq U'\) before the boundary argument, and specify how source occurrences are counted in \(T\). These are exposition improvements, not repairs to an invalid inference.

## 5. Corollary L.4 and recovery of Lemma 33.12

**CORRECT — PROVED, lines 36–40.**

By Lemma 33.2, a crossing member is either a kernel group or belongs to a unit.

The kernel case is L.2. In the unit case, (U1) places the entire unit in both rewritten realizations. Since one of its members has different sources, the contrapositive of L.3 supplies some member of \(U'\) with different target sources. The argument of L.2 turns this into a crossing.

This covers both original crossing types and arbitrary local unit maps.

When \(X'=\varnothing\), each target member has itself as source. Thus L.1 and L.3 force source equality for every original common member, recovering Lemma 33.12 for all four shapes.

Equivalently, if a common member had different original sources, at least one source would be expanded and would define a crossing. L.4 would produce an impossible crossing for the empty set \(X'\).

## 6. Back-and-forth descent

### 6.1 Memberwise case

**CORRECT — PROVED, line 43, for kernel members and singleton-pair units.**

For a kernel member, forward and inverse transport give
\[
k\longmapsto\psi(k)\longmapsto k.
\]
The singleton-pair unit case has the same property. These transfers supply no strict descent in the member.

Changing the orientation or the expanded source chosen to describe a crossing does not change this conclusion.

### 6.2 Larger units: scope repair

There is a **GAP in scope** if the unqualified assertion

> “it returns to the same \(k\)”

is intended to include larger units.

L.3 and L.4 supply an existential witness in \(U'\). They do not define a member map. Applying the inverse returns a witness somewhere in \(U\), potentially a different member.

A suitable replacement is:

> For kernel members and singleton-pair units, forward and backward transfer returns to the same member. For larger units, it stays within the corresponding pair of units. Neither conclusion alone supplies a strictly decreasing quantity.

Thus the claimed dead end is justified as an objection to descent **from alternation alone**. It does not exclude a further argument involving other realizations or an additional measure.

## 7. Intermediate-pair idea

### 7.1 The source-partition observation is correct

**CORRECT — PROVED, line 59.**

On the realizations containing a kernel member \(k\), equality of its source defines a partition. Proposition L.1 says that the realization bijection carries exactly this partition to the corresponding partition for \(\psi(k)\).

The subsequent proposed construction does not follow from that fact.

### 7.2 A small obstruction to the direct construction

**PROVED counterexample to sufficiency of source stability.**

Take
\[
W=\{1,3,5,5,7,11\},
\qquad
y=\{13,19\}.
\]
There are exactly two realizations:
\[
R=\{\,3\cdot5\cdot5,\ 1\cdot7\cdot11\,\},
\qquad
S=\{\,1\cdot5\cdot7,\ 3\cdot5\cdot11\,\}.
\]
Indeed, the only submultisets of \(W\) with sum \(13\) are
\(\{3,5,5\}\) and \(\{1,5,7\}\); their complements give the displayed realizations.

Let
\[
g=3\cdot5\cdot5,\qquad X=X'=\{g\}.
\]
The pair is reduced and sum-free. Its possible group sums are
\[
6,8,10,12,13,14,16,18,19,
\]
none of which is a value in \(W\).

The set \(X\) is admissible*:

- In \(R\), the other class does not overlap \(g\), so (A) holds.
- The expansion \(\{5^2,3\cdot5\}\) requires three copies of \(5\), whereas \(W\) has two, so (B) holds.
- No different realization class contains \(g\), so (N2) holds.
- (N3) is irrelevant.

With identity kernel map and no units, these data give the identity move (R).

Each expansion member of \(g\) has one source wherever it occurs: both occur only in \(e_X(R)\), with source \(g\). Nevertheless, raw partial expansion gives
\[
e_X(R)=\{5^2,\ 3\cdot5,\ 1\cdot7\cdot11\},
\qquad
e_X(S)=S.
\]
Their contents are respectively
\[
W+\{5\},\qquad W,
\]
and their member-sum multisets are
\[
\{8,10,19\},\qquad \{13,19\}.
\]
They cannot be realizations of one ordinary pair \((W'',y'')\). They even have different numbers of classes.

The same example also shows that source stability does not imply
\[
(*)\qquad
g\text{ overlaps no different realization class}.
\]
Here \(g\) overlaps \(3\cdot5\cdot11\) in \(3\cdot5\). Thus source stability alone does not establish the ordinary unit conditions used in Theorem K.3.

This uses “one source throughout” to mean “one source wherever the member occurs.” If presence in **every** realization was intended, that stronger requirement should be stated explicitly.

This example refutes the direct sufficiency criterion. It does **not** refute existence of a more elaborate chain: the original map here is the identity.

### 7.3 What a proof route would require

**HEURISTIC.** A strengthened construction could close selected expansions under all unit interactions and make compensating changes simultaneously. Before invoking K.3, it would need to establish:

1. An ordinary intermediate presentation with constant content and constant member-sum multiset across its proposed realizations.
2. Completeness of those realizations, without additional unintended realizations.
3. Admissibility, unit conditions, and full equivalence compatibility for the proposed factors.
4. The T2/T3a restriction required by K.3, unless another shape-extension theorem is proved.

Consequently, the intermediate-pair idea remains a possible research direction, but the missing step is substantive. Proposition L.1 alone does not provide the required balance or overlap control.

## 8. Computational audit and independent verification

### 8.1 Author’s tests

**CORRECT as reported — code and log audit, lines 47–54.**

The supplied logs agree with the manuscript:

| Run | Accepted moves | Same sources on both sides | Different sources on both sides |
|---|---:|---:|---:|
| Census | \(170+241=411\) | 3,454 | 46 |
| Random samples | 1,303 | 495 | 2,324 |

The code compares common members over distinct unordered pairs of realizations. It retains only moves (N*) with both expansion sets nonempty.

The stated limitations are accurate: these runs do not test genuinely non-memberwise unit maps, and T3b/T4a do not occur. One additional useful qualification is that the random run considers **at most 12 automorphisms per sampled presentation** (`testL.py`, line 44).

I did not independently rerun these aggregate searches.

### 8.2 Independent computations

**NUMERICAL.** I wrote and ran `check.py` directly from the multiset definitions, without importing the author’s code. Its final execution exited with status zero; results are in `check_results.json`.

The program reconstructs realizations, packing lower sets, equivalence signatures, admissibility, and the selected unit conditions. It checks the displayed maps on every family and compares packing and equivalence on every ordered family pair.

| Case | Realizations on each side | Families on each side | Ordered comparisons |
|---|---:|---:|---:|
| Class crossings, larger-unit swap representation | 2 | 12 | 144 |
| Class crossings, kernel swap | 2 | 12 | 144 |
| Singleton-pair unit | 2 | 12 | 144 |
| Shared crossing | 2 | 36 | 1,296 |
| One-sided T3b | 1 | 12 | 144 |
| T3a repeated expansion member | 1 | 3 | 9 |
| T4a triple expansion member | 1 | 5 | 25 |
| Genuinely non-memberwise unit with partial expansion | 2 | 192 | 36,864 |
| **Total** | | | **38,770** |

The first larger-unit representation remains memberwise overall, so it does not independently stress the new part of L.3. The last case does.

For that last case, start with
\[
W_0=\{3,3,5,5,7\},\qquad y_0=\{10,13\},
\]
and put
\[
h=\{1000,1000,10000\},\qquad
g=\{10^6,10^6,10^7\},
\]
\[
P=\{10^8,10^8+1\},\qquad
Q=\{10^{10},10^{10}+1\}.
\]
The source adjoins the common classes \(h,g\); the target adjoins \(h,P,Q\). On both sides,
\[
X=\{3\cdot5\cdot5,\ 3\cdot3\cdot7,\ h\}.
\]
The units are
\[
U=\{1000^2,g\},\qquad U'=\{1000^2,P,Q\}.
\]
Their lower posets are Boolean of rank three. The local isomorphism sends their atoms by
\[
1000^2\mapsto P,\qquad
\{10^6,10^6\}\mapsto1000^2,\qquad
\{10^6,10^7\}\mapsto Q.
\]
All kernel groups are fixed.

In particular, the single member \(g\) maps to the two-member family
\[
\{1000^2,Q\}.
\]
Deleting the source expansion member \(1000^2\) therefore leaves an image that can decode with the complementary expansion member of \(h\), outside the unit. This exercises precisely the \(P\)-decoding argument in L.3.

The six-value intermediate-construction obstruction was also independently reconstructed: it has two realizations and 41 families.

The finite checks supplement the unbounded proofs above. No network access, Lean run, or external priority search was used. No novelty claim is made. Programs and scratch results were written only in the assigned working folder (now [`v29/referee/ans370/`](../scripts/general-intervals/v29/referee/ans370/)); no answer file was written.