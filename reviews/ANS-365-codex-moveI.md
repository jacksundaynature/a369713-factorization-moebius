# Referee report for REQ-365: `moveI.md`

**Verdict:** The ANS-364 corrections, Proposition I.1 in all four shapes, Lemma I.3, Proposition I.5, Lemma I.6, and Theorem I.7 are **CORRECT**. In particular, Lemma I.6(1) works also when the two pairs are equal, and Theorem I.7 establishes that the **given isomorphism itself** is a single move (B′).

Several multiplicity and equivalence arguments deserve explicit elaboration; these are supplied below. The only wording requiring qualification is “the simplest pair” in Example I.4: its finite assertions are confirmed, but minimality is not established.

All line references are to the version of the working note `moveI.md` that was submitted for this review (not included; its results are now in Section 33 of [`moves.md`](../papers/general-intervals/moves.md): I.1 is Proposition 33.6, I.3 is Lemma 33.9, I.4 is Example 33.10, I.5 is contained in Proposition 33.14, I.6 in Lemma 33.17 and I.7 in Theorem 33.20), unless otherwise stated. **PROVED** denotes a mathematical argument; **NUMERICAL** denotes an independently executed finite computation.

## 1. Verdict table

| Item | Verdict |
|---|---|
| ANS-364 corrections, lines 7–14 | **CORRECT** |
| Proposition I.1, T2 | **CORRECT** |
| Proposition I.1, T3a | **CORRECT**, including the repeated expansion member |
| Proposition I.1, T3b | **CORRECT**, for both choices of \(h\) |
| Proposition I.1, T4a | **CORRECT**, for both choices of \(h\) |
| Lemma I.3, lines 47–61 | **CORRECT** |
| Example I.4, line 68 | **CORRECT — NUMERICAL** for the listed realizations and automorphisms; **GAP** only if “simplest” asserts minimality |
| Mirrored-design discussion, line 70 | **CORRECT** for the displayed local construction; broader interpretation appropriately qualified |
| Proposition I.5, lines 85–89 | **CORRECT** |
| Lemma I.6(1), line 95 | **CORRECT** |
| Lemma I.6(2), line 97 | **CORRECT** |
| Counterexample following I.6, line 99 | **CORRECT — NUMERICAL**, with an explicit witness below |
| Theorem I.7, lines 101–115 | **CORRECT**, including the unit construction and full equivalence |
| Computational and open-status labels, lines 74–81 and 119–127 | Appropriately qualified; the reported large computations were not independently repeated |

## 2. The ANS-364 corrections are correct

**PROVED.** The corrected balance identity in lines 9–11 is
\[
|X\cap R|-|X'\cap R'|
+\sum_{U_j\subseteq e_X(R)}\bigl(|U'_j|-|U_j|\bigr)
=|y'|-|y|.
\]
It follows directly by counting members in condition (b). Only this aggregate is constant; individual contributions can cancel.

**NUMERICAL.** I independently reconstructed the stated counterexample from the definitions. It has exactly the two listed realizations, 13 groups, and 71 families. The units
\[
U=\{\;3\cdot16\cdot16\;\},
\qquad
V=\{\;12\cdot12,\;15\cdot23\;\}
\]
both occur in \(R\), and neither occurs in \(S\).

Exchanging \(U\) and \(V\), using
\[
3\cdot16\longmapsto12\cdot12,\qquad
16\cdot16\longmapsto15\cdot23
\]
and the inverse map on the other unit, gives contributions \(+1\) and \(-1\) in \(R\), and no contribution in \(S\). Both unit conditions and preservation and reflection of packing and equivalence were checked, including all \(71^2=5{,}041\) ordered family pairs.

The remaining corrections are also correct:

- Line 12 properly restores hypothesis (H) to the old inference and replaces it by the stronger singleton one-sided obstruction where applicable.
- Line 13 correctly includes condition (B) and identifies both uses of decoding injectivity.
- Line 14 correctly distinguishes cancellation of underlying content from cancellation of class sums.
- The clarification about an additional copy outside a common unit follows from (U1).
- The stronger conclusion about differing apex multisets follows from the content identity for rewritten realizations.

## 3. Proposition I.1: all shapes are correct

### 3.1 Common facts

**PROVED.** The assertions in line 26 are valid.

In particular, \(h\notin X\). For the non-pair possibilities, (N2) excludes
\[
uuv\in X,\quad uuv\subsetneq uuuv,
\]
and
\[
uuu\in X,\quad uuu\subsetneq uuuu.
\]
Neither containment is the permitted exceptional inclusion \(uuu\subset uuuv\).

Also, \(h\) cannot already be a class of \(R_2\): this contradicts the T2 overlap condition or, in the other shapes, the restriction on repeated occurrences of the apex. Thus \(R_4\ne R_2\).

### 3.2 The cases \(\lvert y\rvert=1\)

**PROVED.** The extension of the earlier proof is valid. Although \(h\) need not be a pair, the argument needs only that \(h\notin X\) and that \(\bar h\) is a pair.

Write
\[
e_X(R_2)=K+\{h,\bar h\}+E_2,\qquad
e_X(R_4)=K+\{h\}+E_4.
\]
Here \(E_2\) comes from \(C''\), and \(E_4\) from \(C''+y\).

A unit occurring on just one side contains no member overlapping the other family. The overlap and shape arguments therefore restrict such units to singleton pairs: \(\{\bar h\}\) on the first side, or the additional pair \(\{e\}\) when
\[
\varepsilon(C''+y)=\{C'',e\}.
\]
Their image units are also singleton pairs, so their contributions to the balance identity are zero.

Consequently,
\[
|X'\cap R'_4|-|X'\cap R'_2|
=-1-[C''\in X]+[C''+y\in X].
\]
Condition (N2) implies that \(C''\in X\) forces \(C''+y\in X\). Hence the result belongs to \(\{-1,0\}\).

In the zero case,
\[
C''\notin X,\qquad C''+y\in X,
\]
and the shape fact gives
\[
e_X(R_2)=K_0+\{\bar h\},\qquad
e_X(R_4)=K_0+\{e\}.
\]
The exceptional deletion \(aaa\subset aaab\) is excluded by (N3).

Neither extra copy can belong to a unit common to both families: that would leave an overlapping copy outside the unit on the side with the additional occurrence. Thus condition (b) produces
\[
e_{X'}(R'_2)=Z+\{P\},\qquad
e_{X'}(R'_4)=Z+\{Q\},
\]
where \(P,Q\) are pairs. They are distinct by decoding injectivity and the bijection of realizations.

If both target realizations were free of \(X'\), these would be two partitions of \(W'\) differing in only one class. Content cancellation would force \(P=Q\), a contradiction. This proves item 2.

Finally,
\[
C(e_{X'}(R'))=W'\uplus a_{X'}(R'),
\]
where \(a_{X'}(R')\) is the multiset of apices contributed by expanded classes. Therefore
\[
P-Q=a_{X'}(R'_2)-a_{X'}(R'_4).
\]
Since \(P\ne Q\), the apex multisets, and hence the expanded-class sets, differ. This proves item 3.

### 3.3 The T3a multiplicity point

**PROVED.** The argument in line 28 is correct, but the assertion that \(R_4\)'s rewritten family has one fewer \(uu\) merits explanation.

For \(g=uuu\), the family \(e_X(R_2)\) contains exactly two copies of \(uu\): every other original class contains \(u\) at most once.

The family \(e_X(R_4)\) contains the retained class \(h=uu\). No other contribution supplies \(uu\). The only additional possibility needing examination is an expansion of \(C''+u\). If it supplies \(uu\), its apex is \(u\). Since \(C''\) contains \(u\) at most once, the only possible shape is
\[
C''+u=uuv,\qquad C''=uv.
\]
But \(\sigma(C'')=2u\) then gives \(v=u\), a contradiction. The larger shapes require at least two copies of \(u\) in \(C''\), contrary to (A).

Thus the two rewritten families contain respectively two and one copies of \(uu\). A unit containing a copy in the first family must contain both copies, by (U1). It cannot then occur in the second family, although the remaining copy overlaps it. This contradiction proves that \(uu\) is a kernel group, as required.

### 3.4 The cases \(\lvert y\rvert=2\)

**PROVED.** The shape exclusions in lines 31–34 are exhaustive.

For T3b,
\[
g=uuuv,\quad h=uu,\quad y=uv.
\]
If \(C''+uv\) has a shape, it has four elements and is \(aaaa\) or \(aaab\). The former cannot contain distinct \(u,v\). The latter forces either \(C''=uu\), contradicting (A), or \(C''=vv\), whose sum condition gives \(u=v\).

For T4a,
\[
g=uuuu,\quad h=uu,\quad y=uu.
\]
The shape \(aaaa\) forces \(C''=uu\), contradicting (A). The shape \(aaab\) forces \(a=u\) and \(C''=ub\); its sum condition gives \(b=u\).

Therefore \(C''+y\notin X\), and (N2) also excludes \(C''\in X\). The rewritten families are exactly those in line 35.

Every differing member overlaps a member of the other family. No unit can distinguish the two families. Balance therefore gives
\[
|X'\cap R'_4|-|X'\cap R'_2|=-1.
\]
Items 1 and 2 follow; item 3 does not arise.

## 4. Lemma I.3: propagation is correct

**PROVED.** Assume there is no crossing in either direction, and define \(A_2,A_4\) as in line 49.

For every \(g'\in A_i\), neither occurrence of its expansion can occur in the opposite rewritten family. Counting occurrences therefore gives
\[
|e_{X'}(R'_2)-e_{X'}(R'_4)|\ge2|A_2|,
\qquad
|e_{X'}(R'_4)-e_{X'}(R'_2)|\ge2|A_4|.
\]
This remains valid when an expansion has equal members: the family difference counts multiplicity.

In the zero case of I.1, both differences have one member. Thus \(A_2=A_4=\varnothing\), contradicting I.1(3).

In the \(-1\) case, the differences have respectively two members and one member. The descriptions in lines 53–56 are correct:

- when \(C''\notin X\), they arise from \(\{\bar h,C''\}\) and \(\{C''+y\}\);
- when \(C''\in X\), they arise from \(\{\bar h,ww\}\) and \(\{wwy\}\).

There is no cancellation. The two copies of \(ww\) in the latter source family also prevent \(ww\) from belonging to a unit, by the same multiplicity argument used above. The differing images remain distinct: kernel images are injective, while a singleton-unit image cannot equal a kernel group.

Thus
\[
|A_2|=|A_4|+1,\qquad |A_2|\le1,\qquad |A_4|=0.
\]
There is exactly one disappearing expanded class \(g'\), and its expansion is the two-member source difference.

Writing \(N_i\) for the classes outside \(X'\), cancellation yields
\[
N_4=N_2+\{Q\}.
\]
The original target realizations consequently differ by replacing \(g'\) with \(Q\). Since both partition \(W'\), their contents force \(g'=Q\). This contradicts \(g'\in X'\) and \(Q\notin X'\).

For \(|y|=2\), the same argument applies. The differing kernel images need not all be pairs; the argument uses their number as family members, not their sizes. No additional hypothesis is needed.

## 5. Proposition I.5: the T3a analogue is correct

**PROVED.** By I.1(2), \(uu\) cannot be a realization class when
\[
X=\{uuu\},\qquad X'=\varnothing.
\]

Suppose a different class \(C\) overlaps \(g=uuu\). Then
\[
uu\subsetneq C,
\]
and its realization \(R_0\) cannot contain \(g\).

Both \(C\) and \(uu\) are kernel groups. Indeed, putting either into a unit forces the other into that unit by overlap. Applying (U1) to the realization containing \(g\) would then make \(C\) another class containing \(u\) twice, contrary to (A).

Hence
\[
H=\psi(uu)\subsetneq T=\psi(C).
\]
Because \(X'=\varnothing\), these are target realization classes wherever they occur as rewritten members. The class \(H\) is absent from \(R'_0\), since otherwise condition (b) would put \(uu\) into \(R_0\).

The exchange lemma gives
\[
S'=R'_0-\{T,D\}+\{H,E\},
\qquad E=D+(T-H).
\]
Every target unit has the same occurrence status before and after this exchange: \(T,H\) are kernel groups, while \(D,E\) overlap. Condition (b) transfers this equality of unit statuses to the corresponding source realizations.

Balance now gives
\[
|X\cap S|=|X\cap R_0|=0.
\]
Thus \(e_X(S)=S\), and the kernel class \(H\) in \(S'\) forces \(uu\) to be a class of \(S\), a contradiction.

This proves \((*)\).

## 6. Lemma I.6 is correct, including part (1)

### 6.1 Part (1)

**PROVED.** Fix a packing \(f\preceq R\). Since \(P\in f\), condition (U1) forces
\[
R=\{P,Q\}+Z,
\]
with exactly the prescribed multiplicities of \(P,Q\).

The occurrence of \(P\) in \(f\) must occupy a class \(P\): another class containing it would overlap the unit from outside. Since \(f\) does not contain the whole unit, no member of \(r=f-\{P\}\) can occupy the remaining pair \(Q\). Therefore
\[
r\preceq Z.
\]
The unused occurrence of \(Q\) consists entirely of single elements in this packing. This argument also works when \(P=Q\): use one copy for \(P\) and leave the other unused.

Sum-freeness gives, from \(f\approx f'\),

1. equal contents;
2. equal multisets of member sums.

Choose a sum-preserving bijection between occurrences of members of \(f\) and \(f'\). Replace each packed member by its partner, keeping every unused single element in its original class. Equal total content ensures a partition of \(W\); preservation of each class sum ensures that the result \(T\) realizes \(y\).

The unused class \(Q\) survives. Hence (U1) forces all of \(V\) into \(T\), including a required occurrence of \(P\) besides that named occurrence of \(Q\).

That occurrence of \(P\) is either:

- the partner of the original member \(P\); or
- a class reconstructed from some \(Z_i\).

In the second case, if it contains a member of \(f'\), that member equals \(P\), because both have at least two elements and the class has exactly two. If it contains no member of \(f'\), no replacement occurred in that class, so \(Z_i=P\). This is impossible: it would be an extra copy of \(P\) outside \(V\) in \(R\), violating (U1).

Therefore \(P\in f'\). The proof handles occurrences, rather than merely distinct values, and is valid for \(P=Q\).

### 6.2 Part (2)

**PROVED.** A nonempty proper restriction to \(V\) consists of one occurrence, say
\[
f|_V=\{P\}.
\]
Part (1) gives \(P\in f'\).

If \(f'|_V=V\), write
\[
f=P+r,\qquad f'=P+Q+s.
\]
Cancellation of common content and sums gives
\[
r\approx Q+s,
\]
with \(r|_V=s|_V=\varnothing\). Applying part (1) to \(Q+s\) forces \(Q\in r\), a contradiction.

Thus \(f'|_V=\{P\}\). Interchanging the families covers the case in which only the second restriction was initially known to be proper. All remaining restrictions belong to \(\{\varnothing,V\}\), exactly as required by (U2).

### 6.3 The following counterexample is valid

**NUMERICAL.** For line 99, the pair has exactly two realizations, 16 groups, and 79 families. The singleton
\[
U=\{10\cdot10\cdot24\}
\]
satisfies (U1), but the non-realization families
\[
f=\{4\cdot10,\;7\cdot24,\;7\cdot27\},
\]
\[
f'=\{4\cdot27,\;7\cdot7,\;10\cdot24\}
\]
are equivalent: both give
\[
[f]=[f']=\{10,14,24,31,34\}.
\]
Their restrictions are
\[
f|_U=\varnothing,\qquad
f'|_U=\{10\cdot24\}.
\]
These restrictions are unequal, and the second is a proper nonempty part of \(U\). Hence (U2) fails.

## 7. Theorem I.7 is correct

### 7.1 Every expanded group is a realization class

**PROVED.** The justification in line 107 is valid. Each \(g\in X\subseteq M\) is contained in a realization class. By (N2), a proper containment could occur only as \(uuu\subset uuuv\), with the latter also in \(X\). The shape hypotheses exclude this. Thus every \(g\in X\) occurs as a class.

### 7.2 \(V_g\) satisfies (U1)

**PROVED.** Fix
\[
\varepsilon(g)=\{p_1,p_2\},\qquad V_g=\{P_1,P_2\}.
\]
Condition (K) makes each \(P_i\) a pair, by Lemma 0.1.

Let a class \(T\) of \(S'\) overlap \(P_1\). Since \(P_1\) is a pair, \(P_1\subseteq T\).

If \(p_1\) belongs to a singleton unit, (U1) for its image singleton unit forces \(T=P_1\).

Otherwise \(P_1\) is a kernel group. Thus \(T\) cannot be a unit member, and condition (b) writes
\[
T=\psi(C)
\]
for a kernel member \(C\) of \(e_X(S)\). Condition (a) gives \(p_1\subseteq C\).

If \(C\) were an unexpanded class, it would be a class different from \(g\) overlapping \(g\), contrary to \((*)\). Therefore \(C\) comes from an expanded class \(g_1\in X\cap S\). Since \(g_1\) contains \(p_1\), it overlaps \(g\); again \((*)\) forces \(g_1=g\). Thus \(C=p_1\), \(T=P_1\), and \(g\in S\).

Conversely, \(g\in S\) supplies both occurrences of \(V_g\) through condition (b). No additional occurrence is possible: any additional source contribution containing a \(p_i\) would give another class overlapping \(g\).

Hence a target realization either contains exactly \(V_g\), separated from every outside class, or has no class overlapping it. This is (U1), including the T3a case \(P_1=P_2\).

Lemma I.6 supplies (U2), so \(V_g\) is a unit.

### 7.3 Pulling (U2) back to \(\{g\}\)

**PROVED.** Hypothesis \((*)\), together with (A), gives (U1) for \(\{g\}\).

The local map
\[
a_g:\downarrow\{g\}\longrightarrow\downarrow V_g
\]
is an order isomorphism:

- for T2, both sides are four-element Boolean lattices;
- for T3a, both sides are three-element chains.

Moreover, for every \(f\in D\),
\[
\alpha(f)|_{V_g}=a_g(f|_{\{g\}}).
\]
No unrelated member contributes a \(P_i\): kernel images are injective, singleton-unit images are separated from kernel groups and other units, and \((*)\) excludes another source class supplying a subgroup \(p_i\).

The move (R) preserves equivalence and takes non-realizations to non-realizations. Applying (U2) for \(V_g\), and then \(a_g^{-1}\), gives precisely (U2) for \(\{g\}\).

### 7.4 Retained units and kernel groups

**PROVED.** A rewritten unit containing an expansion member is, by (K), a singleton pair unit in the T2 case. Such units are absorbed into the new exchange at \(g\).

Every retained unit has only unexpanded realization classes as members. By \((*)\), those classes overlap no \(g\in X\). Rewriting therefore leaves its restrictions unchanged:
\[
e_X(f)|_{U_j}=f|_{U_j}.
\]
Its original (U1) and (U2) follow from the rewritten conditions. On the target side, \(X'=\varnothing\), so the retained image units already are units of \(B\).

The new units are mutually non-overlapping. On the source side this follows from \((*)\); on the target side it follows from injectivity of kernel images and separation of the original units.

The new kernel sets are exactly the old rewritten kernel sets with the expansion pairs and their images removed. Therefore \(\psi\) restricts to the required bijection, and condition (a) is inherited.

### 7.5 The formula and full equivalence

**PROVED.** The new (B′) formula agrees with \(\alpha\) on every family:

- \(a_g\) performs each expansion together with its original pair images;
- retained units use their original maps;
- remaining kernel groups use the restricted \(\psi\).

Condition (b) is consequently the original realization correspondence.

There is no circularity in invoking Theorem 29.3 for condition (c). That theorem applies to the already-given move (R) and its full-equivalence hypothesis. It establishes
\[
f\approx h\quad\Longleftrightarrow\quad
\alpha(f)\approx\alpha(h)
\]
for all families. Since the newly constructed (B′) formula is exactly this same \(\alpha\), its condition (c) follows immediately.

In particular, the proof never assumes that cancellation is valid for the equivalence transported through rewriting. It uses that transported equivalence through the valid move (R), then pulls back (U2) through \(\alpha\).

Thus Theorem I.7 proves a **single move (B′) realizing the given map**, under exactly its stated hypotheses.

## 8. Examples, computations, and open statements

**NUMERICAL.** Example I.4 was independently reproduced:

- exactly two realizations;
- six groups;
- twelve families;
- exactly four diagram automorphisms;
- all four satisfy (N*) for their canonical sets;
- two have empty canonical sets;
- two have
  \[
  X=X'=\{3\cdot5\cdot5,\;3\cdot3\cdot7\}.
  \]

**Wording repair, line 68:** replace

> “The simplest pair with a crossing is …”

by

> “A small pair with a crossing is …”

unless an explicit minimality criterion and exhaustive verification are supplied.

**PROVED.** The displayed mirrored local construction in line 70 has the same relation \(A+Q=2P\), and the stated copied construction is joined by the unit exchange alone. The final qualification correctly prevents this observation from becoming a general classification claim.

The random-test statements in lines 74 and 125–127 are explicitly computational. Their restrictions to automorphisms, sampled census entries, bounded numbers of isomorphisms, and shapes actually encountered are stated. I did **not** independently reproduce those aggregate counts.

The open items are appropriately labelled. Neither the finite tests nor Theorem I.7 prove \((*)\) for arbitrary multi-element \(X\), remove (K), or settle the two-sided case. The warning that repetition in a finite crossing alternation is not a contradiction is correct.

## 9. Verification record and limits

The independent program `check.py` and its output `check_results.json` are in the assigned working folder (now [`v28/referee/ans365/`](../scripts/general-intervals/v28/referee/ans365/)). The final execution completed with exit status zero.

| Fixed case | Realizations | Groups | Families | Additional verification |
|---|---:|---:|---:|---|
| ANS-364 correction example | 2 | 13 | 71 | Unit exchange; packing and equivalence on all 5,041 ordered pairs |
| Example I.4 | 2 | 6 | 12 | All four diagram automorphisms and their canonical (N*) data |
| Line 99 counterexample | 2 | 16 | 79 | (U1) and the explicit failure of (U2) |

Across these three fixed pairs, all six two-pair candidates satisfying (U1) also satisfied (U2). Separately, the repeated-pair unit for \(W=\{2,2,2,2\}\), \(y=\{4,4\}\) passed both conditions.

A fixed T3a one-sided expansion from
\[
(\{2,2,2\},\{6\})
\quad\text{to}\quad
(\{3,3,3,3\},\{6,6\})
\]
also preserved packing and full equivalence on its three families. These finite checks supplement, rather than replace, the proofs above.

No network or Lean computation was used, and the author’s programs were not used. No external priority search was performed and no novelty claim is made. The general question of whether moves (R) yield connections unavailable to chains of the earlier moves remains open.