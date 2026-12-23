# Referee report on REQ-361

**Verdict: ACCEPT WITH CORRECTIONS.** The Section 7 corrections are correct. Theorem 9.4 and Proposition 9.5 hold, but the remark after Definition 9.1 contains a false assertion about units. Below I repair the argument using an existing requirement of Definition 9.2.

The two requested examples were independently reproduced. Each has the claimed number of diagram isomorphisms, all are moves (R+), and none is (N*) or (B′). I also give an obstruction proving that none is (R), strengthening the author’s negative computational tests.

**Labels:** **PROVED** denotes an argument supplied below, relative to the cited background results. **COMPUTER-ASSISTED** denotes finite verification with independently written programs and an explicitly stated scope. **CONJECTURAL/UNCHECKED** denotes claims not established here.

All line references refer to the version of the working note `moveG.md` that was submitted for this review (not included; its Section 9 became Section 32 of [`moves.md`](../papers/general-intervals/moves.md), so Definition 9.1 is now Definition 32.1, and so on). Sections 0–5 were not re-refereed beyond the requested corrections. No network access or Lean execution was used.

## 1. Section 7: corrections after ANS-356

| Item | Verdict | Assessment |
|---|---|---|
| Theorem 2.3 with \(c_{\mathrm{full}}\), lines 215–217 | **CORRECT — PROVED** | The strengthened condition covers precisely the equivalence comparisons missing from the original argument. |
| Lemma 3.2 with the additional converse hypothesis, line 218 | **CORRECT — PROVED** | Requiring every member of \(U\) to avoid overlap with every group of \(X\) repairs the converse. |
| Remark 3.1, line 219 | **CORRECT — PROVED** | T3b also rewrites \(u^3\). Compatibility across branches does not establish that units are necessary. |
| Example 4.1 wording, line 220 | **CORRECT — PROVED** | Decoding the move (R) is possible. Absorbing the specified twin exchange into one move (N*) is impossible. |

For the corrected Theorem 2.3, Steps 1–3 give an order isomorphism matching rewritten realizations. Those realizations form one equivalence class, and no non-realization belongs to it. Thus comparisons involving a realization are already settled; \(c_{\mathrm{full}}\) settles every remaining comparison, in both directions.

For the repaired converse of Lemma 3.2, the added non-overlap hypothesis ensures that rewriting neither removes a member of \(U\) nor creates a member lying inside \(U\). Hence
\[
e_X(f)|_U=f|_U.
\]
If an original realization has a class overlapping \(U\), that class cannot lie in \(X\). Applying rewritten (U1) therefore recovers original (U1). Transported equivalence and the displayed restriction identity recover (U2).

The explanation in Section 7.5 is also **CORRECT as an implication**: equality of the constructed formula with a known diagram isomorphism on every family implies \(c_{\mathrm{full}}\). This does not make negative answers from `combo.py` complete. Section 7.7 correctly retains that limitation.

## 2. Definitions 9.1–9.2: the unit issue

### Definition 9.1

**CORRECT — PROVED:** The definitions of common member, common pair, and their special groups have the required subgroup structure. The assertions excluding subgroups from \(X\) and \(X'\) follow from (N2).

**WRONG — PROVED counterexample:** Line 245 states:

> “By (U1), no member of a unit overlaps \(G\): \(G\) lies in every rewritten realization and in no unit.”

A common member need not avoid units.

Take
\[
W=\{1,10^4\},\qquad y=\{41\},\qquad X=\varnothing.
\]
There is one realization, \(\{G\}\), where \(G=10^4\cdot1\). It satisfies (G1) and (G2), and \(U=\{G\}\) is a unit.

Indeed, (U1) is immediate. Also, every group sum is greater than \(10\), and the encoding
\[
10a+b,\qquad 0\le a\le4,\quad b\in\{0,1\},
\]
determines its group uniquely. Consequently the value of a family determines the family, so (U2) holds. Thus \(G\) itself belongs to a unit.

### Repair for Definition 9.2

**CORRECT after repairing the explanation — PROVED.** The needed exclusion follows from Definition 9.2, rather than Definition 9.1.

The requirement
\[
\psi(uv)=u'v'
\]
requires \(uv\) and \(u'v'\) to belong to their respective kernel sets. Hence no chosen unit contains either group.

Suppose a source unit member overlaps \(G\). Since \(G\) occurs in every rewritten realization, (U1) forces \(G\) into that unit. Then \(uv\) is contained in a unit member, contradicting its kernel membership.

On the target side, a unit overlapping either member of \(H'\) must contain that member. Since \(u'^2\) and \(u'^3v'\) overlap, (U1) then forces both into the unit. This excludes \(u'v'\) from the kernel, again a contradiction.

**Recommended replacement for the false part of line 245:**

> For the chosen units in Definition 9.2, the requirement \(\psi(uv)=u'v'\) places both distinguished groups in the kernel. Condition (U1) then implies that no chosen unit member overlaps \(G\), or either member of \(H'\).

The definition itself needs no stronger hypothesis. It would nevertheless help to state this consequence explicitly and to write \(u'\ne v'\) explicitly.

## 3. Lemma 9.3 and Theorem 9.4

### Lemma 9.3, lines 257–266

**GAP in the stated justification; repaired — PROVED.**

The proof invokes the false remark at line 245. With the preceding repair, all four packing assertions hold:

1. A group containing \(u\) twice can only enter \(G\), by (G2).
2. A group belonging to a unit restriction must enter that same unit, by (U1).
3. A copy of \(uv\) can enter \(G\) or a kernel member, but cannot enter a unit.
4. Every remaining group is neither a subgroup of \(G\) nor a subgroup of a unit member, so it enters the kernel part.

Partitioning the copies of \(uv\) according to their destinations gives exactly the equivalence in line 264. Conversely, the separate packings combine into a packing of the whole family. The target argument is identical with \(H'\) in place of \(\{G\}\).

### Theorem 9.4, lines 268–283

**CORRECT with the repaired unit argument — PROVED.**

Here is the complete argument.

Write
\[
k=k_G+m\,uv+k_K+\sum_j k|_{U_j}.
\]
By Lemma 9.3, membership below a rewritten realization amounts to a split \(m=m_1+m_2\) and separate packings into the special part, kernel part, and units.

The local equivariance gives
\[
\Phi_0(k_G)+m_1u'v'
=\Phi_0(k_G+m_1uv)\preceq H'.
\]
Condition (a) transports the kernel packing, the maps \(a_j\) transport the unit packings, and condition (b) identifies the target rewritten realization. Thus \(\Phi\) is defined and maps rewritten realizations according to (b).

For \(k\preceq l\), special groups enter special groups, unit groups remain in their units, and other kernel groups enter kernel groups. Copies of \(uv\) may additionally enter special groups. Splitting those copies according to their destinations, then applying equivariance, condition (a), and the \(a_j\), proves
\[
\Phi(k)\preceq\Phi(l).
\]

The local map sends families without \(uv\) exactly to families without \(u'v'\). Therefore the target decomposition recovers the components of \(\Phi(k)\). The formula using
\[
\Phi_0^{-1},\quad\psi^{-1},\quad a_j^{-1}
\]
is inverse to \(\Phi\), and the same packing argument proves its monotonicity.

Finally, realizations correspond and form one isolated equivalence class. Condition \(c_{\mathrm{full}}\) preserves and reflects equivalence for all other pairs. Composing with \(e_X\) and \(c_{X'}\) gives a diagram isomorphism. The cited Theorem 9.49 gives preservation of marks.

**COMPUTER-ASSISTED local check:** I independently reproduced the two twelve-element local posets, their unique isomorphism, all \(144\) ordered-pair comparisons, and the distinguished-\(uv\) equivariance.

## 4. Proposition 9.5

**CORRECT — PROVED.**

Conditions (C1) and (C3) give the required common member and common pair. The realizations are
\[
\{G\}+R,\qquad H'+R
\]
for the same collection of remainders \(R\). Their kernel sets are identical: the groups occurring inside those remainders, together with \(uv\). Thus \(\psi=\mathrm{id}\) satisfies (a) and (b).

The resulting formula is precisely the formula in general-intervals Theorem 5.2, step 5. Its well-definedness on equivalence classes gives the forward implication of \(c_{\mathrm{full}}\); injectivity on classes gives the reverse implication.

Therefore separated replacement (ii) with \(k=4,\varepsilon=1\) is a move (R+).

## 5. The rank-seven exceptional pair

**CORRECT — COMPUTER-ASSISTED**, with proofs of the move obstructions below.

For clarity, orient the map from the shorter presentation to the longer one:
\[
P=(\{5,18^4,31^5\},\{36,54,142\}),
\]
\[
Q=(\{5,18^4,31^6\},\{36,54,62,111\}).
\]

| Quantity | \(P\) | \(Q\) |
|---|---:|---:|
| Realizations | 2 | 2 |
| Groups | 12 | 10 |
| Diagram families | 138 | 138 |
| Interval elements | 126 | 126 |

There is **exactly one diagram isomorphism**.

Put
\[
G=18\cdot31^4,\qquad H=\{31^2,18\cdot31^3\}.
\]
The realizations of \(P\) are
\[
\{5\cdot18\cdot31,\ 18^2,\ G\},
\qquad
\{5\cdot31,\ 18^3,\ G\}.
\]
Those of \(Q\) replace \(G\) by \(H\).

The source special-group sums are
\[
\{62,80,93,111,124,142\},
\]
whereas the other group sums are
\[
\{23,36,49,54\}.
\]
On the target side, the special-group sums are \(\{62,80,93,111\}\), with the same other sums. These disjointness checks, together with the realization lists, verify (C1)–(C3).

With \(X=X'=\varnothing\), no units, and identity kernel map, the (R+) formula agrees with the unique isomorphism on **all 138 families**.

The canonical sets, in this orientation, are
\[
X_0(P)=\{31^3,31^4,18\cdot31^3,18\cdot31^4\},
\]
\[
X_0(Q)=\{31^3,18\cdot31^3\}.
\]
In particular, \(G\) has no allowed expansion shape, so this isomorphism is not (N*).

### Obstruction to both (B′) and (R)

**PROVED obstruction; COMPUTER-ASSISTED application to the enumerated isomorphism.**

Set
\[
g=31^3,\qquad C=5\cdot18\cdot31.
\]
The common class \(G\) overlaps \(C\), but \(C\) occurs in only one realization.

No unit can contain \(g\) inside one of its members. Otherwise (U1), applied to the common class \(G\), forces \(G\) into that unit. The realization containing \(C\) then forces \(C\) into the unit, while the other realization lacks \(C\). This contradicts (U1).

This obstruction survives **every admissible rewriting**:

- \(G\) has no expansion shape, so it remains a common member.
- By (N2), \(g\subseteq G\) cannot belong to \(X\).
- \(C\) has three distinct values, so it is unchanged.
- No permitted expansion creates such a three-distinct-value group. Thus \(C\) remains absent from the other rewritten realization.

Consequently \(g\) remains outside every unit in every admissible rewritten system. In any move (R), its singleton must therefore pass through the kernel as a singleton. Decoding cannot turn a singleton family into a family with two members.

But the unique isomorphism sends
\[
\langle31^3\rangle\longmapsto\langle31^2,31^2\rangle.
\]
Hence it is neither (R) nor (B′).

This supplies the proof missing from the negative `combo.py` result at line 200 and validates the stronger heading at line 194.

## 6. Example 9.7

**CORRECT — COMPUTER-ASSISTED.**

I used the stated representatives
\[
A=(\{13,15,17^2,18^2,32,51,53,54\},\{66,67,68,87\}),
\]
\[
B=(\{17,60,63^2,65,68^2,75,78,90\},\{143,150,153,201\}).
\]
Their diagrams each have \(217\) families, \(213\) interval elements, and three realizations. Independent enumeration gives exactly \(16\) diagram isomorphisms.

After scaling these presentations by \(1000\) and adjoining \(P,Q\) respectively, independent enumeration gives:

| Quantity | Both presentations |
|---|---:|
| Realizations | 6 |
| Diagram families | 29,946 |
| Interval elements | 26,838 |
| Diagram isomorphisms between them | 16 |

Thus the family and interval counts agree with
\[
217\cdot138=29,946,\qquad213\cdot126=26,838.
\]

Every full isomorphism is the product of one of the sixteen core isomorphisms and the unique exceptional-pair isomorphism. This was checked against the independently enumerated full maps.

All sixteen core maps are (N). Their canonical source sets are
\[
\{17^2\cdot53,\ 18^2\cdot32\},
\]
optionally with \(18^2\cdot51\); the target sets are
\[
\{17\cdot63^2,\ 65\cdot68^2\},
\]
optionally with \(63^2\cdot75\). Each alternative occurs eight times.

For each full map, take the corresponding scaled core expansion sets, the low-valued common member \(G\), common pair \(H\), and no units. Extend the core singleton map by the identity on the low-valued kernel. I checked the resulting (R+) formula on every family:
\[
16\cdot29,946=\boxed{479,136}
\]
successful family-image comparisons.

None of the sixteen maps is (N*), because \(G\) maps to \(H\) and \(G\) has no expansion shape.

The obstruction in Section 5 also applies unchanged: \(G\) is common to all six realizations, \(C\) occurs in three, and every isomorphism sends \(31^3\) to \(\{31^2,31^2\}\). Therefore none is (B′) **or (R)**. The latter is now an obstruction proof, rather than merely a negative sufficient test.

## 7. Section 6: census audit and its limits

### Saved-output audit

**CORRECT — COMPUTER-ASSISTED as an audit of the supplied records.**

The 237 batch summaries total:

- \(821,612\) comparison groups;
- \(822,093\) local-gluing classes.

The raw output has exactly 470 distinct `SPLIT` groups, matching the 470 entries in [`stage2.pkl`](../scripts/general-intervals/v27/census/stage2.pkl). Their sizes are
\[
460\text{ of size }2,\quad9\text{ of size }3,\quad1\text{ of size }4,
\]
giving
\[
460+9\binom32+\binom42=493
\]
class pairs.

The saved results contain eleven non-isomorphic diagram pairs and the following remaining \(482\) classifications:

| Saved classification | Count |
|---|---:|
| Positive (N*) and positive (B′) | 443 |
| Positive (N*), no positive (B′) found | 37 |
| Positive (B′), no (N*) | 1 |
| Neither | 1 |

### Independent sample

**CORRECT — COMPUTER-ASSISTED within this sample.**

I independently regenerated the diagrams and enumerated all diagram isomorphisms for **27 of the 482 pairs**, and separately for all eleven excluded pairs.

| Sample category | Pairs checked | Result |
|---|---:|---|
| Both moves | 12 | Both positive certificates reproduced |
| (N*) only | 13 | Positive (N*) reproduced; exhaustive unit-system search excluded (B′) |
| (B′) only | 1 | Both isomorphisms are (B′), neither is (N*) |
| Exceptional pair | 1 | Unique isomorphism; neither (N*) nor (B′); (R+) verified |
| Excluded pairs | 11 | No diagram isomorphism |

The twelve “both” pairs include all six edges of
\[
\{139281,139284,139297,139306\}.
\]
The thirteen “(N*) only” pairs are all thirteen entries in that saved category whose isomorphism searches were marked complete. The complete sample identifiers and counts are in [census.log](../scripts/general-intervals/v27/referee/census.log).

### Necessary qualification of the table

**GAP — repair the negative wording at lines 186–190.**

The global heading “(N*) only” is stronger than the recorded evidence:

- In **24 of those 37 pairs**, the saved isomorphism enumeration is incomplete.
- Even a complete enumeration does not make a negative sufficient (B′) test a proof of nonexistence.

Use:

> “Joined by (N*); no (B′) witness found among the tested isomorphisms.”

The independent exhaustive checks above justify the stronger negative statement for the thirteen checked pairs.

This qualification does **not** undermine the positive connection conclusion: the 37 pairs already have positive (N*) witnesses.

### What remains unchecked

**UNCHECKED:** I did not independently rerun the rank-seven type enumeration, certify all local-gluing partitions, verify faithfulness of every saved integer representative to its original symbolic type, or reproduce all move witnesses for the other 455 pairs.

Accordingly, Section 6.4 is supported conditionally by the supplied complete census and its recorded witnesses, together with the independently verified exceptional replacement. It is not a fully independently repeated census here.

## 8. Verification artifacts and remaining open claims

The independent programs are:

- [refcheck.py](../scripts/general-intervals/v27/referee/refcheck.py): realizations, families, equivalence fibers, and exhaustive diagram isomorphisms.
- [verify_moves.py](../scripts/general-intervals/v27/referee/verify_moves.py): admissibility, units, move certificates, and the twelve-element local map.
- [big_check.py](../scripts/general-intervals/v27/referee/big_check.py): all sixteen Example 9.7 maps and all 479,136 formula comparisons.
- [census_check.py](../scripts/general-intervals/v27/referee/census_check.py): saved-record audit and the 38-pair independent comparison.

These programs do not import the author’s mathematical implementation. The census comparison uses the supplied integer representatives as input data.

**CONJECTURAL/UNCHECKED:** This report establishes no all-rank sufficiency theorem for the proposed moves, no extension to several common members, and no assertion that the other separated replacement cases always give moves (N*).