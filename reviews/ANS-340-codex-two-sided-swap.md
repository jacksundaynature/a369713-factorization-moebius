# REQ-340: Two-sided exchanges and the remaining gluing problem

**PROVED:** The output exchange (4) of ANS-339 preserves \(\beta\)-admissibility whenever the moved cores are unprotected. Thus inverse BL is available after that exchange without an additional safety hypothesis.

**PROVED:** For a transposition \(\sigma=(m\,b)\), descent through \(E\) has an exact three-label criterion. Together with a precise side-cover transport lemma, this gives a necessary and sufficient criterion for the proposed transposition twist to be an automorphism.

**COMPUTER-ASSISTED:** All 9,440 moved rank-five cases pass the occurrence-level exchange reachability test, descent and cover preservation. However, exchanges that keep the designated pairs unsplit fail on **75,148 of 150,740 asymmetric family occurrences**.

**UNRESOLVED:** General (TW). The exchanges are partial relations, not the permutations suggested by their names. Their formal transposition identity does not supply a general proof.

## 1. Findings on the proposed argument

Line references are to `TWIST.md`.

| Location | Verdict |
|---|---|
| Lines 38–39: exchanging \(cc\) and \(xe\) between realization classes | **CORRECT.** The operation preserves content and each class sum. |
| Line 40: transporting the target exchange by inverse BL | **CORRECT after restricting both endpoints to the appropriate admissible domains.** This transports a relation on families. |
| Lines 40–41: naming the transported operation \((k\,b)\) | **GAP.** Its action on arbitrary families is not determined by that atom notation. |
| Lines 41–42: applying \((k\,m)(k\,b)(k\,m)=(m\,b)\) | **GAP.** The arithmetic exchanges are not permutations on a common domain. A minimal counterexample to the required coherent interpretation occurs inside \(\Delta\) itself. |
| Line 43: an undefined composite should violate U2/U3 | **Not a valid deduction.** The unsplit-pair interpretation already has domain failures in the core \(\Delta\), where U1–U3 hold. |

ANS-339, Section 3.1, lines 208–236, is **CORRECT**. The admissibility result below strengthens its treatment of the inverse-BL issue at line 238.

## 2. Exact exchanges on families

Write
\[
A_t=\{ccc,xe\},\qquad B_t=\{cc,cxe\},\qquad x+e=2c,
\]
and
\[
k=\langle cc\rangle,\qquad m=\langle xe\rangle.
\]

Families record non-singleton groups. Unrecorded input occurrences remain singleton blocks. Every operation below selects occurrences; repeated equal values are not treated as distinguishable colours.

### 2.1. PROVED: the output transfer, including admissibility

Let
\[
F=H\uplus\{cxe,J\},\qquad s(J)=c+x,
\]
where the two displayed members are selected literal members of \(F\). Define
\[
\widetilde F=H\uplus\{cx,eJ\}.                                      \tag{1}
\]

One may interchange \(x,e\) to obtain the other orientation.

This definition selects one copy of each member. Other equal copies remain unchanged. It preserves content, rank, the number of members, and the multiset of member sums:
\[
\{s(cxe),s(J)\}=\{3c,c+x\}
              =\{s(cx),s(eJ)\}.
\]
Consequently,
\[
q(\widetilde F)=q(F).
\]
In particular, \(\widetilde F\in D\): extend it along the same merging path above this common value.

**Admissibility lemma.** For every unprotected core \(s\),
\[
A_s\preceq F\quad\Longleftrightarrow\quad A_s\preceq\widetilde F.     \tag{2}
\]

**Proof.** Use the established literal-member property: whenever the small representative of an unprotected core packs into a family, its cube and distinct-entry pair are literal members.

Suppose \(A_s\preceq F\). Neither member can be the square-free triple \(cxe\). If one member is \(J\), it still packs inside \(eJ\); otherwise both members are unchanged. Hence \(A_s\preceq\widetilde F\).

Conversely, \(eJ\) cannot be a pure cube. Such a cube would require \(J=ee\), and then
\[
2e=c+x,\qquad x+e=2c
\]
force \(e=c\), a contradiction. Thus a small core in \(\widetilde F\) has its literal cube in \(H\). Its literal pair is either unchanged or \(cx\), which already packs inside the old member \(cxe\). Therefore it packs into \(F\). ∎

Since protected marks cannot move, (2) implies
\[
F\in D_\beta\quad\Longleftrightarrow\quad\widetilde F\in D_\beta.     \tag{3}
\]

This resolves one general difficulty left in ANS-339: **if the starting large-core family is admissible, its output-transfer family has an admissible inverse BL lift.** Safety is unnecessary for this conclusion. The remaining difficulty is obtaining the required literal members and controlling the inverse family.

### 2.2. PROVED: balanced \(cc\leftrightarrow xe\) exchange

Select disjoint occurrences
\[
G=xe\uplus U,\qquad G_1=cc\uplus V
\]
in two family members. Replace them by
\[
cc\uplus U,\qquad xe\uplus V.                                    \tag{4}
\]

If both selected blocks are in the same member, the complete member is unchanged.

For distinct members, (4) preserves each member’s sum and cardinality. It therefore preserves the family’s content, signature and value. Several copies give several occurrence choices; one exchange moves one selected copy of each block.

Thus **balanced exchanges on ordinary families cannot themselves change \(m\) into \(b\)**. Their transported versions also preserve the source value.

They need not preserve admissibility:
\[
B_t=\{cc,cxe\}\longleftrightarrow\{xe,ccc\}=A_t.                   \tag{5}
\]
When \(t\) is moved, the first family is admissible and the second is not.

### 2.3. The occurrence-level extension

To obtain an operation that changes values of subfamilies, one must extend (4) to refinements.

Choose:

1. a realization \(R\);
2. two \(c\)-occurrences in one class of \(R\);
3. occurrences \(x,e\) in another class;
4. an occurrence packing of \(f\preceq R\).

Exchange the selected occurrences, producing another realization \(R^*\), and apply the same occurrence correspondence to every block of the chosen refinement. This produces
\[
f^*\preceq R^*.
\]

The selected pairs may be split by the refinement. Every recorded block retains its cardinality, so rank is preserved. Content and subgroup sums can change. Their changes depend on which selected occurrences occur in each block.

For example, denoting the two selected \(c\)-occurrences by \(c_1,c_2\),
\[
\begin{aligned}
C(f^*)-C(f)
={}&\mathbf1_{c_1\in C(f)}([x]-[c])
+\mathbf1_{c_2\in C(f)}([e]-[c])\\
&+\mathbf1_{x\in C(f)}([c]-[x])
+\mathbf1_{e\in C(f)}([c]-[e]).
\end{aligned}
\]
The member sums are obtained by the same substitutions inside each block.

This defines a reversible, generally multivalued relation \(\mathcal E_t\) on \(D\). All occurrence choices are included. No universal admissibility preservation holds; restrict both endpoints before applying BL.

Let
\[
\alpha:D_\beta\longrightarrow D'_{\beta^{-1}}
\]
be the BL isomorphism. The two admissible exchange relations are exactly
\[
\begin{aligned}
\mathcal A&=\mathcal E_t\cap(D_\beta\times D_\beta),\\
(f,g)\in\mathcal B
&\Longleftrightarrow
(\alpha f,\alpha g)\in\mathcal E_{t'},
\qquad f,g\in D_\beta.                                          \tag{6}
\end{aligned}
\]

The definition of \(\mathcal B\) makes no assumption that \(\alpha\) comes from letters. ANS-338 shows why that assumption would be invalid.

### 2.4. The unsplit-pair restriction

I also tested the stricter relation in which each designated pair must be wholly inside one recorded member or wholly unused.

When only one selected pair belongs to the recorded family, the unused complementary pair must pack disjointly with that family into a realization. Merely having sufficient total content is not enough.

This restriction gives a precise block-substitution interpretation of the advertised exchanges. It has substantial domain failures.

## 3. Why the transposition identity does not prove (TW)

### 3.1. PROVED: the occurrence relation is not \((k\,m)\)

Take the core presentation
\[
W=(1,3,3,3,5),\qquad y=(6,9).
\]

In the small realization
\[
\{333,15\},
\]
choose two of the three \(3\)-occurrences to exchange with \(1,5\).

A subfamily representing \(k=\langle33\rangle\) can use both selected \(3\)'s, or one selected and the remaining \(3\). Its image can therefore represent any of
\[
\langle15\rangle,\qquad \langle13\rangle,\qquad \langle35\rangle.
\]

Thus the source exchange does not act on atoms as the single transposition \((k\,m)\).

### 3.2. PROVED: the unsplit-pair composite can be unavailable

In the same presentation, let
\[
b=\langle13\rangle
\]
and let \(\beta\) be the actual core automorphism exchanging \(m=\langle15\rangle\) with \(b\).

Consider
\[
f=\{33,13\}.
\]
The desired twisted family is
\[
g=\{33,15\}.
\]

The family \(f\) is isolated under both admissible unsplit-pair relations. Hence no word in those relations, of any length, reaches the desired value.

U1–U3 hold here. The domain failure does not contradict them.

### 3.3. PROVED: pointwise reachability does not transport a cover coherently

Still in this core, consider the admissible cover
\[
\{33,15\}\prec B_t=\{33,135\}.                                  \tag{7}
\]
Its twisted image is
\[
\{33,13\}\prec B_t.
\]

Every nontrivial realization exchange at the upper family \(B_t\) produces the inadmissible family
\[
A_t=\{333,15\}.
\]
The same holds in the target presentation. Therefore a simultaneous exchange on the two endpoints of (7), with every intermediate endpoint admissible, cannot change its lower endpoint.

The desired cover exists, but **the proposed admissible exchange composite does not construct it as one coherent operation**.

This is a failure of the proposed proof mechanism, not a counterexample to (TW).

## 4. Complete rank-five exchange tests

**COMPUTER-ASSISTED.** I reconstructed the supplied 224 presentations and 235 unprotected pointed presentations, obtaining again:

- 16,214 interval isomorphisms;
- 16,538 pointed cases;
- **9,440 moved cases**.

A family was called asymmetric when its literal branch contains exactly one of \(m,b\). I separately checked asymmetry in the quotient order. In these moved cases the two tests selected the same **150,740 family occurrences**.

Counts below include repetition across pointed isomorphism cases.

For reachability, an idle step is allowed. Thus “ABA succeeds” means that a path in \(\mathcal A\mathcal B\mathcal A\) has the required final value.

| Exchange interpretation | Asymmetric families | ABA succeeds | BAB succeeds | No successful composite |
|---|---:|---:|---:|---:|
| Unsplit designated pairs | 150,740 | 75,592 | 75,592 | **75,148** |
| Full occurrence refinements | 150,740 | 150,740 | 150,740 | **0** |

For the unsplit interpretation:

- every failed family is isolated under both restricted relations;
- arbitrary longer words do not help;
- passing to the value quotient does not help;
- every one of the 9,440 moved cases contains a failure.

The classification is exact in this collection:

- the 75,592 successes have an \(E\)-coordinate whose core state is the outer atom \(m\) or \(b\);
- the 75,148 failures have only moving-coatom core coordinates \(km\) or \(kb\);
- multiplicities can rescue a coatom value when it also has an outer-atom coordinate through central-pair redistribution.

For the full occurrence relation, all 150,740 desired values were also reachable using **two source exchanges alone**, without the target exchange. This confirms that value reachability is too weak to establish the proposed group action.

## 5. PROVED: an exact criterion for schema F

Fix the transposition
\[
\sigma=(m\,b)
\]
of the two outer atoms, and write \(r\) for the third outer atom.

Partition the eleven core states into three labels:
\[
L_m=\{m,km\},\qquad
L_b=\{b,kb\},\qquad
L_0=\{0,k,h,v,r,kr,t\}.                                         \tag{8}
\]

### Fibre criterion

The proposed transposition descends through \(E\) **if and only if every fibre of \(E\) is monochromatic for the labels in (8)**.

**Proof.** Work in the free abelian groups of contents and member-sum multisets.

Suppose \(b=\langle ce\rangle\). Applying \(\sigma\) changes the core signature by
\[
\delta_C=[c]-[x],\qquad
\delta_S=[c+e]-[2c]
\]
on both states of \(L_m\), by the negatives of these increments on both states of \(L_b\), and by zero on \(L_0\).

Consider
\[
E(d,z)=E(e,w).
\]
If \(d,e\) have the same label, their signature increments agree, so the transformed evaluations remain equal.

If their labels differ, their content increments differ. Since \(\delta_C\ne0\), and the content group is torsion-free, the transformed contents cannot remain equal. Descent fails.

For \(b=\langle cx\rangle\), replace \([c]-[x]\) by \([c]-[e]\). The argument is identical. ∎

This criterion permits nontrivial fibres. For example, when a residual pair \(cc\) is available,
\[
E(km,z)=E(m,z+cc)
\]
can hold. Both coordinates have label \(m\).

**The unresolved assertion is that an arbitrary mark-moving presentation isomorphism forces this monochromaticity.** The criterion itself is proved; that implication is not.

## 6. PROVED: the precise remaining side-cover lemma

Assume fibre monochromaticity, so the proposed twist \(\tau\) is a well-defined involution.

Call a realization **side** when it contains neither \(A_t\) nor \(B_t\). Define the moving stratum
\[
U_t=E\bigl(\{m,km,b,kb\}\times P_0\bigr).
\]
Under monochromaticity, these are exactly the values moved by \(\tau\).

### The weakest required side-cover statement

> **Side-cover transport.**  
> Let \(f\prec g\preceq R\), where \(R\) is a side realization. Suppose the evaluated cover
> \[
> q(f)\prec q(g)
> \]
> is not already an evaluated cover of \(\Delta\times P_0\), and at least one endpoint belongs to \(U_t\). Then there are families \(f^*\prec g^*\) with
> \[
> q(f^*)=\tau(q(f)),\qquad q(g^*)=\tau(q(g)).
> \]

This asks only for a witness for each required cover. It does not require one occurrence bijection, or one exchanged realization, to transport the entire side branch.

### Conditional theorem

**Fibre monochromaticity and side-cover transport are necessary and sufficient for the transposition twist to be an automorphism.**

**Proof.**

Monochromaticity supplies descent. Since \(\sigma^2=1\), the descended map is an involution.

Every evaluated product cover is preserved: apply \(\sigma\times\mathrm{id}\) before evaluation. Rank preservation ensures that its image is again a cover.

Every cover of \(P\) has a family-cover witness inside a realization \(R\). If \(R\) contains either core representative, unprotectedness makes its two groups literal. Hence
\[
R=A_t\uplus R_0\quad\text{or}\quad R=B_t\uplus R_0.
\]
Refinements factor between the displayed core members and \(R_0\), so their evaluated covers are product covers.

All remaining witnesses lie in side realizations. Covers with two fixed endpoints are unchanged; the remaining ones are precisely those addressed by side-cover transport. Thus every cover is preserved. The involution is therefore an automorphism.

Necessity follows from descent and cover preservation by any automorphism. ∎

### A stronger, more concrete candidate

The following would eliminate the side-cover issue entirely:
\[
\boxed{\quad
q(\downarrow R)\cap U_t=\varnothing
\quad\text{for every side realization }R.
\quad}                                                         \tag{9}
\]

Here \(q(\downarrow R)\) is a **branch image**, not necessarily an order ideal.

**CONJECTURAL:** Every mark-moving pair satisfies (9).

If (9) holds, every side cover is fixed. Together with fibre monochromaticity, this proves the transposition version of (TW).

Thus two general implications remain unproved:

1. two actual presentations force fibre monochromaticity;
2. they force side-cover transport, or the stronger avoidance statement (9).

## 7. Schemas F, II, IO and OI

The conditional theorem gives the following explicit construction.

| Schema | Twisted image |
|---|---|
| **F** | Replace coincident coordinates \((d,z),(e,w)\) by \((\sigma d,z),(\sigma e,w)\). Monochromaticity proves equality. |
| **II**, product cover | Apply \(\sigma\times\mathrm{id}\) to its product-cover witness. |
| **II**, additional internal cover | Use side-cover transport if an endpoint moves; otherwise retain the cover. |
| **IO** | Use side-cover transport if the image endpoint moves; otherwise retain the cover. |
| **OI** | The same rule. |
| Both endpoints outside \(\operatorname{im}E\) | Retain the cover. |

This produces all required images under the stated lemmas. It is not an unconditional all-rank proof.

### Rank-five verification

**COMPUTER-ASSISTED.** Across all 9,440 moved cases:

| Object | Instances | Failures |
|---|---:|---:|
| Unordered coincident coordinate pairs, F | 1,358 | 0 |
| II covers | 1,129,481 | 0 |
| IO covers | 27,207 | 0 |
| OI covers | 22,435 | 0 |
| Covers outside the image | 112,805 | 0 |

More specifically:

- all **527,298 covers with a changed endpoint** were II product covers;
- no additional internal cover had an endpoint in \(U_t\);
- every IO and OI cover was fixed;
- all fibres were monochromatic;
- 444 moving values had nontrivial coordinate fibres, so injectivity of \(E\) cannot replace the fibre argument.

There were 202 distinct source-point-target triples. Over them, 109 side-realization instances were examined; weighted over all moved cases, there were 2,172. Every side branch satisfied (9).

### Smallest side example in the supplied moved collection

The smallest such example has 39 elements:
\[
W=(3^4,4^3,5),\qquad y=(8,9,12),\qquad(c,x,e)=(4,3,5).
\]
Its side realization is
\[
R=\{3333,44,45\}.
\]

The correcting transposition exchanges \(\langle35\rangle\) with \(\langle34\rangle\) and fixes every value in \(q(\downarrow R)\). The side realization has no source \(cc\leftrightarrow xe\) exchange reservoir. Its contribution is harmless because its entire branch image is stationary.

### The smallest boundary witness that the general side lemma must handle

The doubled-pair configuration remains a minimal cover-level obstruction:
\[
\{xe\}\prec\{xe,xe\}.                                           \tag{10}
\]

The upper value lies outside \(\operatorname{im}E\) and has only the lower cover \(m\), as proved in ANS-337. A twist fixes the upper value. Therefore a mark-moving twist cannot preserve (10).

The smallest supplied rank-five example containing this configuration has 69 elements:
\[
W=(1,3,6^2,8^3,10^2),\qquad y=(9,11,16,24),
\]
with core \((8,6,10)\) and side realization
\[
\{(1,8),(3,8),(6,8,10),(6,10)\}.
\]

This is not a counterexample to (TW): the finite classification rejects the corresponding mark movement. It illustrates exactly what a general side-cover argument must explain arithmetically.

## 8. Tests in ranks 8–11

### Constructed cross-presentation pairs

**COMPUTER-ASSISTED.** I reconstructed the eight control presentations from ANS-339 and enumerated every isomorphism between the two distinct presentations in each rank.

| Rank | Interval size | Cross-presentation isomorphisms | Moved cases | Asymmetric families | Failed occurrence composites |
|---:|---:|---:|---:|---:|---:|
| 8 | 121 | 12 | 8 | 352 | 0 |
| 9 | 165 | 12 | 8 | 480 | 0 |
| 10 | 242 | 12 | 8 | 704 | 0 |
| 11 | 330 | 12 | 8 | 960 | 0 |
| **Total** | | **48** | **32** | **2,496** | **0** |

These product controls have no side realizations at the designated core, so their side-avoidance test is vacuous.

### Additional cases with side realizations

I also rechecked the 42 successful source-point-target cases recorded in ANS-339: 26 from the other-pattern collection and 16 from the controls. Each correcting transposition was verified directly on fibres and every cover, giving an actual mark-moving self-isomorphism.

Results:

- 8,572 asymmetric admissible family occurrences;
- all desired occurrence composites succeeded;
- no mixed-label fibre;
- no additional internal cover with a moving endpoint;
- no IO or OI cover with a moving endpoint.

These cases include eight side-realization instances at intervals of sizes
\[
423,\ 732,\ 2572,\ 3857,\ 814,\ 1466.
\]
All satisfied (9). Thus the higher-rank side check was not confined to product examples.

These are tests of the recorded constructions, not an exhaustive rank-eight through rank-eleven classification.

## 9. Verification and self-attack

Three weaknesses of the proposed composition argument were attacked directly.

1. **Admissibility after an exchange.**  
   The balanced \(B_t\to A_t\) exchange fails admissibility already in \(\Delta\). For the output transfer (1), admissibility preservation is proved above. Independently enumerated tests covered 560 rank-five family-domain instances, including 463 nontrivial transfers, and 392 realization-domain instances across the 410 recorded higher-rank presentations, including 198 nontrivial transfers. No admissibility discrepancy occurred at the recorded unprotected cores.

2. **Interpreting the exchanges as atom transpositions.**  
   The indexed-occurrence calculation in the core shows that one source exchange can send the central atom to any outer atom. The permutation notation does not describe this relation.

3. **Inferring cover preservation from pointwise reachability.**  
   The core cover (7) supplies a direct counterexample to that inference: pointwise target values are reachable, while a simultaneous admissible exchange on the cover is unavailable.

The occurrence-exchange implementation was independently checked using indexed set partitions and the separate realization engine from ANS-339. On all 235 rank-five pointed presentations, the reconstructed family sets, evaluations and exchange relations agreed.

The principal files in the working folder are:

| File | Contents |
|---|---|
| `exchange340.py` | BL lifts, both exchange interpretations, complete rank-five tests |
| `structural340.py` | Fibre labels, side branches, cover schemas and higher-rank tests |
| `verify340.py` | Independent indexed-occurrence verification and output-transfer checks |
| `proof_notes.md` | Proof scratch |
| `rank5_exact.json`, `rank5_occurrence.json` | Complete exchange totals and failure classification |
| `structure_rank5.json`, `structure_higher.json` | Fibre and cover results |
| `cross_controls.json` | Constructed cross-presentation tests |
| `verification.json`, `audit.json` | Verification results |

Reproduction commands, run in the working folder:

```sh
python3 -B exchange340.py all
python3 -B exchange340.py all occurrence
python3 -B structural340.py
python3 -B structural340.py controls
python3 -B structural340.py higher
python3 -B verify340.py
```

The final audit passed. No network or Lean process was used. Prior-work comparison was local to the supplied requests, answers and notes; no external novelty claim is made.

**Final status:** The output exchange now has a general admissibility theorem, and the remaining gluing requirements are explicit. The formal two-transposition composition does not establish them. General fibre monochromaticity and side-cover transport—and hence general (TW)—remain unproved.