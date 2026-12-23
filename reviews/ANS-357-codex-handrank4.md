# REQ-357: Confirmation review of `handrank4.md`

**Verdict: ACCEPT WITH THE REPAIRS BELOW.**

The appendix faithfully incorporates the earlier arguments and their substantive repairs. Its new mathematical conclusions are **CORRECT**. I found one incomplete local justification, one reversed map direction, and some dependency-recording omissions. All are repaired below without using the rank-four census.

**Final answer:** after these repairs, Theorem 9.84 follows from hand arguments and the identified results of [P5]. No rank-four census, higher-rank enumeration, or conjectural premise remains necessary. This does **not** make the complete written proof computation-free: some retained results and small-map data of [P5] have computer-assisted proofs.

Throughout, **H** denotes the frozen `handrank4.md`; other filenames denote the supplied public versions. Line references are to those files.

- **PROVED** means a hand argument from the identified inputs.
- **COMPUTER-ASSISTED** identifies retained computational inputs or bounded corroboration.
- **CONJECTURAL:** no premise of this kind is needed.

## 1. Faithfulness to the earlier reviews

| Earlier argument or correction | Location in H | Verdict |
|---|---:|---|
| ANS-349 realization classification, including the previously compressed triple-of-sum-\(3c\) argument | 89–107 | **CORRECT — PROVED** |
| `review349.md`, G1: fibres when residual values overlap core values | 140–155 | **CORRECT — PROVED** |
| `review349.md`, G2: automorphisms determined by atoms | 239 | **CORRECT — PROVED**, using the paper’s Theorems 3.3 and 3.5 |
| ANS-349 exceptional models, protection criterion, consequences, branch table and \(C_5\) statement | Part 2 | **CORRECT — PROVED** |
| `review350.md`, R2-a–c: matching attachment subcases and separating the signatures in the required order | 304–315 | **CORRECT — PROVED** |
| `review350.md`, G3-1: no first collision in rank at most two | 329–331 | **CORRECT — PROVED** |
| `review350.md`, G3-2: establish top uniqueness before using it to describe all coatoms | 365–380 | **CORRECT — PROVED** |
| ANS-355: use a representative above the prescribed type-B deletion, rather than assuming the prescribed top representative works | 384–391 | **CORRECT — PROVED** |
| ANS-355: replace the false source-injectivity assertion by coatom comparisons | 393–424 | **CORRECT — PROVED** |
| ANS-355: restrict the assertion about rank-three collisions to the patterns actually considered | 422 and footnote at 795 | **CORRECT — PROVED** |
| `review351.md`, G1 and §§8, 11: supply hand rank-three lifting | Part 1 | **CORRECT — PROVED** |
| `review351.md`, G3: exclude the simple candidate in row \(T_1\)-4 | 591 | **CORRECT — PROVED** |
| `review351.md`, G4: write out the rank-four obstruction proof | 624–653 | **CORRECT — PROVED** |
| `review351.md`, N1 and the qualifications concerning normalization and target colours | 532, 603–618, 659 | **CORRECT — PROVED** |

The appendix correctly retains the distinction between the general-intervals Theorem 4.1 and [P5, Theorem 4.1]. In particular, its quartet arguments use the latter; they do not circularly invoke the general-interval result being repaired.

## 2. Part 1: rank-three lifting

**Proposition 1.1, H:42–65 — CORRECT; PROVED.**

The reduction at H:44–46 is valid. Singleton proper fibres make evaluation an order isomorphism on the proper part, and Theorem 9.41(3) reduces lifting to preservation of the collection of realization boundaries.

The boundary reconstructions are complete:

| Type | H lines | Verification |
|---|---:|---|
| One realization | 48 | Its boundary is the entire coatom layer. The hand rank-three classification determines whether there is one realization. |
| Two copies of \(B_3\) | 52 | Two coatoms share an atom exactly when they come from the same realization. The two resulting classes are the two boundaries. |
| A | 58 | For each three-atom coatom, its unique external common neighbour determines the three additional boundary edges. |
| B/C | 59 | The unique three-atom coatom determines one boundary. The remaining two edges, together with the edge joining their noncommon ends, determine the other. The rule agrees across B and C presentations. |
| E | 60 | The atom–coatom graph is \(K_4\) minus an edge. Its two triangles are exactly the realization boundaries. |
| D, or \(\Delta\) | 61 | The large boundary is intrinsic. The small boundary consists of the one-atom coatom and the edge from \(aa\) to the mark. Its preservation is exactly mark preservation. |

The type-E argument correctly proves that **all four automorphisms lift**; it does not confuse lifting with being induced by a local gluing.

The rank-three classification used here is genuinely a hand input. The paper’s Theorem 9.27 and its underlying argument classify the realization shapes and distinguish the fifteen signatures without invoking the rank-four census or the computer-assisted Proposition 9.43. Thus Part 1 closes the missing rank-three lifting input identified in `review351.md`.

No repair is required.

## 3. Part 2: exceptional models

### 3.1 Realizations and fibres

**Lemmas 2.1–2.3, H:89–155 — CORRECT; PROVED.**

Lemma 2.1 exhausts realizations: their class sizes are \(3,2,2\), the triple has sum \(3c\), and fixing that triple determines the remaining pairing. Lemma 2.2 correctly separates the residual-pair possibilities.

The new fibre proofs for \(C_2\)–\(C_5\) are sufficient.

For \(C_2,C_3\), the residual-letter argument at H:148 separates the subpair cases from families containing \(r\) or \(h\), including both variants \(r=pp\) and \(r=xv\). In the remaining comparison
\[
X+r\approx Y+h,
\]
content and sums give
\[
C(X)=C(Y)+x,\qquad
\Sigma(X)+\{c+e\}=\Sigma(Y)+\{3c\}.
\]
Consequently \(Y\) contains \(a=ce\). The two possibilities \(Y=a\) and \(Y=k+a\) give respectively
\[
g+r\approx a+h
\]
and the top fibre. Together with cancellation in the same-member cases, these exhaust the identifications.

For \(C_4\), the only equal-content comparison between a family \(Y\le g+a\) and \(k+Y'\) is
\[
Y=\{cx,ce\},\qquad Y'=xe.
\]
Their sums differ, so this creates no additional fibre. Comparisons involving \(u\) give exactly the stated core and top fibres.

For \(C_5\), a family below \(k+k+g\) is \(k^i+Z\), \(Z\le g\). Its number of \(c\)-entries determines \(i\), after which the five possible contents of \(Z\) are distinct. Comparisons with families containing \(u\) again give precisely the stated fibres.

**Corollary 2.4, H:159–162 — CORRECT; PROVED.** The two \(C_3\) variants have the same packing model and corresponding fibres. In these models the correspondence preserves packing, not merely the numerical counts.

**Editorial repair:** at H:144, replace “By Lemma 2.5” with “By Lemma 2.5 of the paper.” The intended reference is the content-and-sums criterion, not the appendix’s subsequent coatom lemma. Make the same clarification at H:329 and 525.

### 3.2 Complete coatom list

**Lemma 2.5, H:168–179 — CORRECT; PROVED.**

Every rank-three family is a lower cover of a realization. Deleting a pair or removing one entry from a triple gives exactly the displayed lists; Lemma 2.3 supplies all identifications. The resulting table is
\[
\begin{array}{c|l}
C_1&\Delta,\ H,\ 3F,\ J\\
C_2&\Delta,\ H,\ 5F,\ T_A,\ J\\
C_3&\Delta,\ H,\ 5F,\ T_{BC}\\
C_4&\Delta,\ 2H,\ 2F,\ L\\
C_5&\Delta,\ 3H,\ V .
\end{array}
\]

In particular, the four distinctions used subsequently are justified: one \(\Delta\) coatom in each row; no \(aabc\) or \(abcd\) coatom; no type-E coatom; and the stated restriction involving \(T_{BC}\) and \(H\).

### 3.3 Descent from the admissible down-set

**Lemma 2.8, H:226–228 — CORRECT; PROVED.**

Surjectivity of \(q|_{D_{\mathrm{adm}}}\) and preservation of its fibres alone would not establish descent as an order automorphism. The proof correctly addresses the missing order relations.

The only relations in \(P\) that have no packing witness entirely inside \(D_{\mathrm{adm}}\) are
\[
q(u)\le t,\qquad
q(u)\le\hat1,\qquad
q(u+r)\le\hat1.
\]
For \(\Delta\), the first two coincide and the third is absent. These relations arise from the removed representatives \(A,R_A\). Their endpoints are fixed under the stated hypotheses. All other relations descend through a packing witness in \(D_{\mathrm{adm}}\). Applying the same argument to \(\varphi^{-1}\) proves order reflection.

The principal-lift assertion follows because \(D_{\mathrm{adm}}\) is a down-set.

The extension when \(m\) is fixed is also valid. For clarity, one may add that \(k\) is fixed because it is the unique atom below \(u\), and \(r\) is fixed from \(u+r\) and \(k\) when \(r\ne k\). The explicit models then preserve the lower covers of \(A,R_A\), so adding these two fixed families preserves packing and fibres.

### 3.4 Remaining Part 2 statements

| Statement | H lines | Verdict |
|---|---:|---|
| Attachments cannot produce a \(C_i\) | 183–191 | **CORRECT — PROVED** |
| \(\mathcal E\iff\)(U1)–(U3) | 195–202 | **CORRECT — PROVED** |
| Literal members, frozen outputs, residual interval and frozen residual groups | 208–214 | **CORRECT — PROVED** |
| Automorphism groups and principal-lift table | 230–243 | **CORRECT — PROVED** |
| Arbitrary presentations of the exceptional intervals | 245–249 | **CORRECT — PROVED** |
| The \(C_5\) assertion used by Theorem 9.64 | 253–257 | **CORRECT — PROVED** |

Proposition 2.9 is essential: it transports the model results to arbitrary presentations with their **actual** marks. It replaces the former appeal to the rank-four classification for this purpose.

## 4. Part 3: R2, R3 and R4

### R2

**Theorem 3.1 and Corollary 3.2, H:265–317 — CORRECT; PROVED.**

The four ways to cover a \(\Delta\) element are exhaustive. The coatom signatures and mark selectors are valid. The repaired order of matching is important: attachments to \(3c\) are separated first by their \(aabc/abcd\) coatom; only then are the remaining signatures compared.

### R3

**Theorem 3.3, H:321–424 — CORRECT; PROVED using [P5].**

The \(n=5\) argument has the corrected order: exclude the exceptional \(\pi=dd\) case, establish uniqueness of the top representative, and only then describe all coatoms below that representative.

For \(n=6\), the appendix correctly avoids the old false assertion that the source is value-injective. It instead:

1. obtains some representative \(R'\) above the prescribed representative of the type-B deletion;
2. reduces the possible target to
   \[
   \{pp,p^3q^2\}\quad\text{or}\quad\{pp,p^3qr\};
   \]
3. proves target value-injectivity;
4. separates source and target using coatoms.

For \(a^4b^2\), the coatom \([\{aab,aab\}]\) has exactly two lower covers, whereas the six target coatoms have respectively
\[
5,5,4,3,4,3.
\]

For \(a^4bc\), the fifteen comparisons at H:409–415 leave only
\[
A_1\approx A_6\iff b+c=3a
\]
after \(b+c=2a\) has been excluded. Otherwise the coatom counts differ; in the exceptional case the target has a coatom with three lower covers and the source has none.

The restricted collision argument at H:422 is sufficient and does not repeat the overly general assertion rejected in ANS-355.

### R4

**Theorem 3.4, H:428–497 — CORRECT; PROVED using [P5], subject to the dependency clarification in §6 below.**

The restrictions are to complete principal down-sets strictly below the relevant top. The normality and twin arguments establish (C2); the small maps establish (C3)–(C4). In particular, the qualification concerning degree-two blocks in H:461 is correctly included.

The required small-map information is present in [P5], but it should be identified explicitly in the input inventory; see §6.2.

## 5. Part 4: rank-four lifting

### 5.1 Reduction, exceptional families and boundary table

| Step | H lines | Verdict |
|---|---:|---|
| Proper-part lift and boundary criterion | 509–513 | **CORRECT — PROVED** |
| Lemma 4.2, one output | 517–519 | **CORRECT — PROVED** |
| Lemma 4.3, one atom | 523–527 | **CORRECT — PROVED** |
| Lemma 4.4, realizations of \(T_1,\ldots,T_7\) | 534–545 | **CORRECT — PROVED** |
| Complete boundary table | 549–585 | **CORRECT — PROVED using [P5]** |
| Lemma 4.5, unique realization | 589–591 | **CORRECT — PROVED** |
| Marked \(T_3\), first realization | 595 | **CORRECT — PROVED** |
| Disconnectedness explanation for the other realization | 595 | **GAP in the stated reason; repaired below** |

The candidate column of the boundary table is exhaustive by the five rank-four member-size patterns: a simple five-entry group, a quartet and a pair, two triples, a triple and two pairs, or four pairs. Direct splitting gives the displayed candidates. No census is required.

The exclusion of row \(T_1\)-4 at H:591 is correctly inserted: its sole candidate is simple, incompatible with \(|y'|\ge2\).

### 5.2 Repair at H:595

The sentence says that an edge from \(bc\) to \(aa\) would give \(aa\) “two neighbours, against Lemma M.” The other edge has not been established. Replace that explanation by:

> For \(N(R)=\{aa,aaa,bc\}\), the vertex \(bc\) has no E2 or E3 edge, and Lemma S excludes an E1 edge to \(aaa\). An E1 edge to the pair member \(aa\) would make \(\{aa,bc\}\) bad. But \(\{aa,aa,bc\}\le N(R)\), using one \(aa\) from the pair member and one from \(aaa\), contrary to Lemma M. Thus \(bc\) is isolated and \(\Gamma\) is disconnected.

This is a complete hand repair using a rank-three family strictly below \(N(R)\).

### 5.3 The new pair-vertex argument

**Lemma 4.6, H:599–618 — CORRECT; PROVED using [P5] and the hand (C1).**

The neighbour count uses only legitimate rank-three tests:

- Two E1 neighbours of a pair \(g\) yield \(\{g,h,h'\}\), contradicted by T if \(h\ne h'\), or by M if \(h=h'\).
- E1 and E2 neighbours yield \(\{g,g,h\}\), contradicted by M.
- Two E2 neighbours yield \(\{g,g,g\}\), contradicted by D.

With a triple and two pairs, the additional E3 possibilities either give the same M obstruction or force the excluded one-atom family \(\{aaa,aa,aa\}\).

The direct argument at H:612 for \(\{aab,aa,ab\}\) is valid: two different rank-two elements would map above two distinct square atoms, where there is only one possible rank-two element. It avoids applying (C3) at an impermissible rank-four top.

The quartet-plus-pair and two-triple classifications are exhaustive. No use of L, P2, P3, or the old rank-four neighbour counting is hidden here.

### 5.4 The written-out obstruction lemma

**Lemma 4.7, H:624–653 — CORRECT; PROVED.**

All content cases are covered:

| Content case | Consequence |
|---|---|
| \(C(F)=V\) | Pair members would force \(F\) itself to be a realization. Comparing the completions of two triples leaves two equal cubes: case I. |
| \(C(F)\subsetneq V\) | There are two triples and one additional value \(e\). Each triple is constant or \(e^2z\); comparison leaves case I or two equal \(e^2z\) triples: case II. |
| Excess content has size at least two | There are no triples, and every pair equals the excess: case I. |
| Excess is one \(c\), with one residual value \(e\) | All pairs have one type. The nontrivial cube-plus-two-pairs case forces \(x+e=2c\): case IV with \(e\). |
| Excess is one \(c\), no residual value, only pairs | The removed pair sums form a fixed two-element multiset. There are at most two pair types, giving case I or III. |
| Excess is one \(c\), no residual value, a cube and two pairs | The displayed intersections of \(S_1,S_2,S_3\) exclude distinct types and leave case I or IV without \(e\). |

The newly supplied comparisons close the earlier abbreviated branches. In particular, the forbidden equalities are excluded by groups actually shown to belong to \(M\), rather than by an unjustified global sum-free assumption.

### 5.5 Excluding non-realizing completions

**Lemma 4.8, H:657–686 — CORRECT; PROVED using [P5], with the following notation repair.**

At H:684, the text says:

> “As \(\beta\) preserves the marks, it sends the mark \(xe\) to the mark \(vw\).”

**WRONG as written: the map direction is reversed.** Here \(xe\) belongs to the primed presentation. Replace it by:

> “As \(\beta^{-1}\) preserves the marks, it sends the mark \(xe\) to the mark \(vw\).”

The subsequent argument already uses this inverse direction. It forces
\[
R=\{ppp,pv,pv\},\qquad W=p^5v^2,
\]
contradicting the presence of the atom \(vw\) with \(w\notin\{p,v\}\).

The other exclusions, including the inverse-normalization analysis and the deficiency arguments at H:676–682, are complete.

**End of Theorem 4.1, H:690 — CORRECT; PROVED.** Applying the construction in both directions establishes the realization-boundary criterion.

## 6. Dependency repairs

### 6.1 Colour rigidity: repair the stated-input inventory

**H:18–22, 448, 575, 614 — GAP in the literal dependency inventory, repairable from stated [P5] results.**

The appendix invokes the **proof** of [P5, Lemma 6.2] to obtain a colour bijection without assuming normality. That conclusion is stronger than the lemma’s stated normal-form formulation. Its proof uses [P4]; H’s footnote at 797 acknowledges this.

To retain the precise claim “hand proofs plus stated results of [P5],” add [P5, Proposition 3.7] to the appendix’s input list and insert the following consequence:

> **Colour-rigidity consequence.** Let \(Q\) have shape outside \(X\), with \(\deg Q\ge3\), and let
> \[
> \eta:\downarrow\langle Q\rangle\longrightarrow\downarrow F
> \]
> be an isomorphism. Then \(F\) is a single group, and \(\eta\) is induced by a colour bijection.
>
> **Proof.** The family \(\langle Q\rangle\) is normal. By [P5, Theorem 1.1], its normal form is glued to \(N(F)\). A gluing preserves the multiset of members, so \(N(F)\) has one member. Every normalization step increases the number of members; hence \(F=N(F)\) is already a single normal member. The source component is not one of the nine exceptional components of [P5, Theorem 1.2], so the given isomorphism is induced by a gluing. Since the shape of \(Q\) is outside \(E_4\), [P5, Proposition 3.7] makes this a colour bijection. \(\square\)

This covers every relevant use, including \(aabb,aabc,abcd,aaabbb,aaabb,aaabc\), without a separate proof-level import from [P4].

### 6.2 Identify the small-map data explicitly

**H:473–481 — CORRECT, but the input description should be expanded.**

The partner list and uniqueness of the maps for
\[
t_1=\{aa,aaab\}
\]
are stated in the computation accompanying [P5, Lemma 6.4], [P5]:434–436; their explicit images come from the R2 maps. They do not follow from the statement of Lemma 6.4 alone.

List as an input:

> The partner/isomorphism data accompanying [P5, Lemma 6.4], and the explicit R2 maps of [P5, Theorem 5.2].

These are retained **COMPUTER-ASSISTED [P5] inputs**, not a new general-interval census.

### 6.3 Repair the proposed dependency table

**H:721–743 — substantially CORRECT, with these omissions corrected.**

1. Add the paper’s **Theorems 3.3 and 3.5** to the foundational row. They are explicit inputs at H:20 and are used at H:239. Their status is “PROVED by hand; also in Lean.”
2. Extend the [P5, Proposition 3.7] row to include the colour-rigidity consequence above and its appendix uses.
3. Identify the small-map data in §6.2.
4. At H:21, replace “Their statements are summarized in `lifting.md`, Section 1” by “Several of these statements are summarized…” The cited section summarizes only a subset.
5. At H:741 and 751, prefer “computational corroborations not used in this proof” to “independent computational checks.” The earlier proofs share some retained inputs; complete logical independence has not been established.

The Lean-status entries can be completed from [P5], §1.3. This review did not run Lean.

## 7. Part 5 and the final dependency question

**Proposition 5.1, H:696–698 — CORRECT; PROVED.**

Outside the five exceptional classes, Theorem 3.1 gives mark preservation and appendix Theorem 4.1 gives lifting. Inside each class, the model has a mark-moving automorphism, which cannot lift. For arbitrary presentations, cite **Proposition 2.9 and table (2.8)** explicitly in the latter implication.

**Protection equivalence, H:700–704 — CORRECT; PROVED.**

The two readings agree. Since \(t\) has rank three, its rank-four upper elements are exactly its covers. Thus unprotected means precisely \(\mathcal E\), and Proposition 2.7 gives (U1)–(U3). Condition (a) is intrinsic by the paper’s Theorem 9.51(a); condition (b) is intrinsic by Proposition 5.1.

**Replacement of the bases of Theorems 9.49 and 9.63, H:709–717 — CORRECT; PROVED using [P5].**

The dependency order is acyclic:
\[
\text{H1--H6}
\ \Longrightarrow\ 9.49
\ \Longrightarrow\ 9.63
\ \Longrightarrow\ 9.64
\ \Longrightarrow\ \text{the retained twist arguments}
\ \Longrightarrow\ 9.84.
\]
The hand proof of Lemma N in [R13, §3] remains a separate input. Using that lemma does not import the census-dependent theorems elsewhere in the same report.

The exceptional-model reduction in H:713 correctly replaces the former local-gluing/classification reduction. Lemma 2.10 supplies exactly the \(C_5\) assertion needed in the coordinate proof.

### Proposed Remark 9.89(b)(c)

**H:751 — CORRECT after the dependency repairs above.**

The proposed text accurately says that the rank-four census is no longer needed while retaining computations internal to [P5]. I recommend the following slightly more precise wording, together with the existing provenance statement:

> **(b)** Since version 26, the proof of Theorem 9.84 does not use the computer-assisted classification in rank four. The appendix `handrank4.md` supplies hand proofs of the required rank-three and rank-four lifting statements, Proposition 9.60, Theorem 9.51(b), the exceptional-model branch table, the \(C_5\) assertion used in Theorem 9.64, the finite part of Theorem 4.1, and (C1)–(C4) of `lifting.md`. The remaining inputs are the hand arguments and the results of [P5] identified in the dependency table, including its explicit small-map data. Some of these [P5] inputs have computer-assisted proofs. The classifications in ranks four through seven remain computational corroborations that are not premises of this proof.
>
> **(c)** Nothing after Theorem 5.2 of this paper is presently formalized in Lean. A formalization of Theorem 9.84 no longer needs the rank-four census; it needs the arguments in its dependency chain, including the relevant appendices and the identified results of [P5].

### What remains

After the repairs in this report:

- **No unresolved mathematical proof obligation** remains in the requested replacement of the census inputs.
- **No conjectural premise** remains.
- **No rank-four, rank-five, rank-six or rank-seven enumeration** remains necessary.
- The retained inputs include the paper’s foundational and rank-three hand results, the all-rank arguments in `lifting.md`, `branch.md` and the twist proof, and [R13, §3].
- The [P5] inputs remain its packing model and definitions; Theorems 1.1, 1.2, 2.2, 2.14, 4.1, 5.2, 6.5; Lemmas 3.1–3.3(iv), 5.1, 5.3, 6.2, 6.4; Propositions 3.7, 5.5, 6.6; and the explicitly identified small-map data.
- The manuscript references and status lines identified at H:753 still need updating. This review did not modify them.

Therefore the mathematical answer to the final question is **YES — PROVED relative to the identified [P5] inputs**, after the listed repairs. The frozen draft’s literal claim that its input list is already complete needs the corrections in §6.

## 8. Independent bounded corroboration

**COMPUTER-ASSISTED; corroboration only.**

I wrote and ran `check_models.py` in the assigned working folder, using only the Python standard library. It constructs multiset partitions and packing relations directly from the definitions.

For the six standard models and one additional square-residual presentation of \(C_3\), it reproduced:

| Model | Realizations | \(|D|\) | \(|P|\) | Nontrivial fibre sizes | \(|D_{\mathrm{adm}}|\) | Coatoms |
|---|---:|---:|---:|---|---:|---:|
| \(\Delta\) | 2 | 12 | 11 | 2 | 11 | 5 |
| \(C_1\) | 2 | 24 | 22 | 2, 2 | 22 | 6 |
| \(C_2\) | 3 | 36 | 32 | 2, 2, 3 | 34 | 9 |
| \(C_3\), \(r=xv\) | 3 | 32 | 28 | 2, 2, 3 | 30 | 8 |
| \(C_3\), \(r=pp\) | 3 | 32 | 28 | 2, 2, 3 | 30 | 8 |
| \(C_4\) | 2 | 22 | 20 | 2, 2 | 20 | 6 |
| \(C_5\) | 2 | 19 | 17 | 2, 2 | 17 | 5 |

The additional \(C_3\) presentation was
\[
(c,x,e)=(5,3,7),\qquad r=\{6,6\}.
\]
For every tested presentation, the program also verified that the relations lacking witnesses inside \(D_{\mathrm{adm}}\) are exactly those listed in §3.3.

These seven checks are not an exhaustive search and are not premises of the hand proofs. I did not rerun the historical large enumerations in Part 6 or compile Lean. No network access was used.