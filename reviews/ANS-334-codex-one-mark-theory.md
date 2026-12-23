**Verdict.** Theorem 6″ is correct, including when several Δ elements lie below \(z\). The other requested results are correct with the dependency and scope clarifications below.

I do not prove (A) in every rank. I obtain an exact simultaneous gluing criterion whose overlap equations involve only ranks at most three. The 39-element example gives a concrete obstruction: every proper lower interval admits the proposed marking individually, but those local identifications cannot glue. Thus induction must use the global arithmetic realizability of the second marking, beyond its realizability on every proper lower interval.

All line references below concern the frozen `unprot_en.md`.

**Part 1: referee findings.**

| Result | Verdict | Reason and exact repair |
|---|---|---|
| Theorem 1, lines 13–18, 44–47 | **CORRECT — COMPUTER-ASSISTED** | U1 negates the first protection condition. U2 is equivalent to excluding every cover that merges a distinguished output. Subject to U2, Theorem 2 identifies U3 as exactly the remaining condition. Make the finite dependency explicit: “Computer-assisted, through Theorem 2.” |
| Theorem 2, lines 20–42 | **CORRECT — COMPUTER-ASSISTED** | The residual-pair table agrees with the rerun exact symbolic certificate and the independently reconstructed examples. For the first assertion, a merge of the two outputs has reduced content size five; an attachment has size six. Each \(C_i\) has reduced content size seven. The established rank-four classification and input-size invariance exclude these possibilities. |
| Theorem 6, lines 81–83 | **CORRECT — COMPUTER-ASSISTED** | In \(C_2,C_3,C_4\), the unique Δ element has exactly one outer atom fixed by its stabilizer. That atom has the indicated nonmark sum in every presentation of the class. Add “computer-assisted,” covering this finite automorphism check and Theorem 2. |
| Theorem 6′ | **CORRECT — PROVED conditionally, in the formulation recoverable from lines 159–163** | The frozen file contains only the historical description, not a separately stated Theorem 6′. Its recoverable assertion is \(n(t)\in\bigcap_z O_z\), with \(t<z<1\) and \(t\) the unique Δ element below \(z\). A mark-preserving isomorphism of the smaller intervals must then send \(t\) to \(\beta(t)\), giving the assertion. |
| Theorem 6″, lines 134–138 | **CORRECT — PROVED under its stated induction hypothesis** | The automorphism \(\alpha=\kappa^{-1}\beta\) need not fix \(t\); evaluating preservation of marks at \(\alpha(t)\) is exactly what is required. The proof handles all other Δ elements simultaneously. With Theorem 9.61 now available, update “\(r\le7\)” to “\(r\le8\),” citing Theorems 9.45, 9.54 and 9.61 together with the lower-rank results. |
| Corollary 3, lines 63–65 | **CORRECT — PROVED from U2** | Distinguished outputs stay separate on every merge path extending from \(t\) to \(y\). Multiset cancellation gives the bijection; the same freezing argument gives order reflection. |
| Corollary 4, lines 67–75 | **CORRECT — PROVED from U1–U2** | The four excluded core partitions are precisely the two containing \(c^2xe\) in one class and the two that force a \(t\)-realization. Independent enumeration gives 21 core partitions and 17 remaining partitions. |
| Corollary 7, lines 85–92 | **CORRECT — PROVED from Theorem 6** | Apply Theorem 6 to inverses of automorphisms fixing \(t\). Its finite dependency should remain visible. |
| Lemma 9, lines 260–262 | **CORRECT — PROVED** | Sum-freeness ensures that the selected entries \(x,e\) remain unmerged in every \(w\le z\). Merge those copies first; all remaining merges commute with this operation. In fact, the hypotheses \(z\ge h\) and \(z\not\ge t\) are unnecessary for the conclusion. |

No change to a mathematical conclusion in this table is required.

For completeness, here is the decisive calculation in Theorem 6″. Restrict \(\beta\) to the two lower intervals. The induction hypothesis and Corollary 9.50 supply a mark-preserving isomorphism
\[
\kappa:[0,z]\longrightarrow[0,\beta(z)].
\]
Set \(\alpha=\kappa^{-1}\beta\). Since \(\kappa(\alpha(t))=\beta(t)\),
\[
\kappa\bigl(m(\alpha(t))\bigr)=m'(\beta(t)).
\]
Consequently
\[
\alpha^{-1}\bigl(m(\alpha(t))\bigr)
 =\beta^{-1}\bigl(m'(\beta(t))\bigr)
 =n(t).
\]
This proves membership in every \(C_z(t)\), and hence in \(C(t)\). Uniqueness of the Δ element is not used.

Two additional scope corrections matter for Part 2.

* **GAP in the identification with global (A), lines 113 and 157.** Correcting a prescribed \(\beta\) at \(t\) while fixing its image of \(t\) is a pointed, one-mark assertion. Global (A) asks for one isomorphism preserving every mark, and permits changing the images of Δ elements. Moreover, computing \(C_{\hat1}(t)=\operatorname{Aut}(P)_t m(t)\) only compares automorphisms of one presentation. It does not itself compare two presentations. Replace the sentence at line 157 by: “The preceding line verifies a same-presentation pointed orbit identity; cross-presentation (A) is supplied by the separate classification.”
* **GAP in the conditional inference about J, line 282.** Functoriality of J would give exactly
  \[
  n(t)\in J_P(t)
  \iff
  m'(\beta(t))\in J_{P'}(\beta(t)).
  \]
  Replacing the right side by \(m(t)\in J_P(t)\) requires an additional proof that membership of the actual mark in J is presentation-independent. That does not follow from functoriality of J alone. Observation J itself remains correctly labelled “computed, not proved.”

The observations and numerical tables were not rerun in their full published ranges. Nothing here upgrades H, J, or (G) to a theorem.

**Part 2: an all-rank reduction that retains simultaneous compatibility.**

Write \(\mathcal D(P)\) for the Δ elements of \(P\). A *marking* is a function \(m\) assigning an outer atom to every \(s\in\mathcal D(P)\).

**PROVED — The induction hypothesis gives a joint local orbit condition.** After using \(\beta\) to transport the second presentation onto \(P\), let its marking be
\[
n(s)=\beta^{-1}\bigl(m'(\beta(s))\bigr).
\]
For every proper lower interval \(I_z=[0,z]\), there is one automorphism \(\alpha_z\) such that
\[
n(s)=\alpha_z^{-1}\bigl(m(\alpha_z(s))\bigr)
\qquad
\text{for every }s\in\mathcal D(P)\cap I_z.                 \tag{1}
\]

This follows from the same \(\kappa\) used above, applied to every Δ element below \(z\). Thus induction supplies more than the separate memberships \(n(t)\in C_z(t)\): all coordinates below a given \(z\) belong to one joint orbit.

Condition (1) still does not guarantee compatible choices for different \(z\).

**PROVED — Isomorphisms are determined by their restrictions to ranks at most three.** Theorem 3.5 implies
\[
\operatorname{rk}(u)=\operatorname{rk}(v)\ge4,\qquad
\mathrm{LC}(u)=\mathrm{LC}(v)
\quad\Longrightarrow\quad u=v.                            \tag{2}
\]
Indeed, the exceptional pairs in that theorem have ranks two or three.

Suppose two isomorphisms of lower ideals agree through rank three. Inductively, their images of an element of rank at least four have the same lower covers. Equation (2) makes those images equal. This proves the assertion.

The cutoff is sharp. In
\[
[1^5,\{5\}],
\]
the rank-three elements \((1,4)\) and \((2,3)\) have the same lower covers, namely \((1,1,3)\) and \((1,2,2)\). Exchanging the rank-three elements and fixing everything else is an automorphism. Thus ranks at most two do not suffice, even for a reduced sum-free interval.

Here is the resulting exact gluing criterion.

**PROVED — Simultaneous gluing can be tested on overlaps through rank three.** Let \(P,Q\) be isomorphic reduced sum-free intervals of rank \(r\ge4\), with their actual markings \(m_P,m_Q\). For a coatom \(z\), put \(I_z=[0,z]\).

A mark-preserving isomorphism \(P\to Q\) exists if and only if there are:

1. a bijection \(\pi\) between their coatom sets;
2. mark-preserving isomorphisms
   \[
   f_z:I_z\longrightarrow I_{\pi(z)};
   \]
3. agreement
   \[
   f_z(x)=f_w(x)
   \quad\text{whenever }x\le z,w,\quad \operatorname{rk}(x)\le3.       \tag{3}
   \]

*Proof.* Necessity is immediate.

For sufficiency, (2) upgrades (3), by induction, to agreement on the entire intersection \(I_z\cap I_w\). Hence the \(f_z\) define a function on the proper part of \(P\).

This function is surjective onto the proper part of \(Q\): every target element lies below a target coatom, and each local map is onto its target ideal. The proper parts have the same finite cardinality, so the function is bijective.

It preserves order because comparable proper elements lie together below a coatom. Its inverse preserves order by the same argument, using local surjectivity and global injectivity. Extend it by sending top to top. Every Δ element is proper because \(r\ge4\), so every mark is preserved in some coatom ideal. ∎

This is an exact reduction to lower-rank isomorphism sets and equations on a fixed number of ranks. No compatibility equation above rank three is needed.

More explicitly, define
\[
\mathcal T_z(\pi)
 =\operatorname{Iso}_{m_P,m_Q}(I_z,I_{\pi(z)}).
\]
If this set is nonempty, choose \(f_z^0\in\mathcal T_z(\pi)\), and put
\[
H_z=\operatorname{Aut}_{m_P}(I_z).
\]
Then
\[
\mathcal T_z(\pi)=f_z^0H_z.
\]
The remaining equations are the finite permutation equations
\[
f_z^0h_z(x)=f_w^0h_w(x),
\qquad
x\le z,w,\quad \operatorname{rk}(x)\le3,\quad h_z\in H_z.    \tag{4}
\]

Under the lower-rank conjecture, the coatom matching induced by the given unmarked isomorphism makes every \(\mathcal T_z\) nonempty. What remains is existence of compatible choices, possibly after changing that coatom matching.

Equations (4) include **all marks below each coatom**. They therefore treat simultaneous correction, rather than assuming that separate corrections can be combined. In general, coordinatewise orbit membership is insufficient: a diagonal \(C_2\)-action on two two-point sets has joint orbit \(\{(0,0),(1,1)\}\), although each coordinate orbit is the whole two-point set. This is an abstract warning, not an arithmetic counterexample.

**COMPUTER-ASSISTED, with the obstruction explained directly — The first gluing failure already occurs in the 39-element example.**

Take
\[
W=(3^4,4^3,5),\qquad y=(8,9,12),\qquad(c;x,e)=(4;3,5).
\]
Its realizations are exactly
\[
\{333,345,44\},\qquad
\{333,35,444\},\qquad
\{3333,44,45\}.                                           \tag{5}
\]
To enumerate them directly, the class of sum eight is \(35\) or \(44\); the class of sum nine is \(333\) or \(45\). Completing the partition gives precisely (5).

Put
\[
t=(3,3,3,8,12),\qquad
m=\langle35\rangle,\quad b=\langle34\rangle,\quad d=\langle45\rangle.
\]
This pair is reduced and sum-free: every input is at most five, while every nontrivial group sum is at least six.

The unprotected conditions also have short direct checks:

* U1 holds because \(4^2\,3\,5\) has sum sixteen, exceeding every target entry.
* U2 holds because the entries eight and twelve cannot join anything in a partition of \(t\) producing \(y\).
* The residual pair is \((333,9)\); its only pair sum is six, so U3 holds.

The reconstructed interval has rank sizes
\[
(1,5,11,13,8,1),
\]
and \(t\) is its only Δ element.

Two coatoms expose the obstruction:
\[
z=(3,6,8,12),\qquad s=(4,4,9,12).
\]

| Property | \(I_z\) | \(I_s\) |
|---|---:|---:|
| Number of elements | 22 | 18 |
| Contains \(t\)? | Yes | No |
| Automorphism group order | 6 | 2 |
| Action on \((m,b,d)\) | Full \(S_3\) | Identity and \((m\,b)\) |

The first ideal is \(\Delta\times B_1\). In the second ideal, \(m,b,d\) lie below respectively two, two and three coatoms. Thus \(d\) is distinguished there.

The coatom ideal sizes of the entire interval are
\[
9,\ 10,\ 12,\ 12,\ 12,\ 12,\ 18,\ 22.
\]
Therefore every global automorphism fixes both \(z\) and \(s\). Their intersection has ten elements and contains all three outer atoms.

Now prescribe the **artificial marking**
\[
n(t)=d.
\]

Every proper lower interval separately admits a mark-preserving isomorphism from the original marking to this artificial one:

* Below \(z\), use the \(S_3\)-action to send \(m\) to \(d\).
* Below \(t\), do the same in \(\Delta\).
* A proper lower interval not containing \(t\) has no Δ element, hence no mark condition.

Nevertheless, these local maps cannot glue. A map below \(z\) sending \(m\) to \(d\) cannot agree on the overlap with an automorphism below \(s\), because the latter fixes \(d\) and permutes only \(m,b\).

Exhaustive enumeration gives four pairs of local maps satisfying the artificial mark condition for these two ideals, and **zero** agreeing pairs. Without that mark condition, their twelve pairs of local maps contain two agreeing pairs.

The full interval has two automorphisms, with mark orbit
\[
\{m,b\},
\qquad
C(t)=\{m,b,d\}.
\]

This disproves the proposed intermediate principle:

> If a marking is realizable, up to isomorphism, on every proper lower interval, then it is realizable by a global automorphism.

It fails even for an underlying interval satisfying the arithmetic hypotheses and the lower-cover uniqueness properties.

It is **not** a counterexample to (A). The artificial marking has not been supplied by a second global arithmetic presentation; the known rank-five theorem excludes such a presentation. The missing ingredient is precisely a restriction on **globally arithmetically realizable markings**, beyond all their proper-interval restrictions.

This example also identifies why coatoms not containing \(t\) matter. They impose no mark equation at \(t\), but their automorphism groups constrain the shared atoms and can prevent a local correction from extending.

**PROVED — What remains after this reduction.** A sufficient next theorem is:

> For two actual arithmetic presentations of one interval, the local marked-isomorphism sets admit compatible choices satisfying (4), for some coatom matching.

The lower-rank conjecture supplies nonemptiness of the individual sets. Sum-freeness and Theorem 3.5 reduce compatibility to ranks at most three. Neither argument supplies a solution of the compatibility equations.

The 39-element example shows that replacing “two actual arithmetic presentations” by “an arbitrary marking satisfying every proper-interval condition” makes this proposed theorem false. Thus the first failed step is identifiable; a proof must retain global realizability information.

**Independent computations and limits.** All reported checks finished successfully locally on 23 December 2026; the final verification time read from the system was **08:58:10 JST**.

| Check | Scope and result |
|---|---|
| Exact residual-pair certificate | Reran the earlier independent certificate: 18 feasible symbolic cases; 1,737 excluded additional-realization systems and four excluded additional-fibre systems; all exact checks passed. |
| Exceptional classes | Rebuilt all five examples. Automorphism orders were \(6,4,2,2,6\). Exactly \(C_2,C_3,C_4\) had one fixed outer atom, with the indicated sum. |
| Core partitions | Independently enumerated 21 partitions, leaving precisely the stated 17 side patterns. |
| Lemma 9 and lower-cover properties | Seed 334, 120 construction attempts, 53 accepted reduced sum-free intervals of ranks 4–6, with inputs at most 11. Checked 260 eligible \((z,T)\) pairs and 2,073 corresponding \(w\)-instances; no failure. |
| Bounded rank-five search | Exhausted scalar input values \(1,\ldots,5\), using all residual shapes \(3\) and \(2+2\): 620 candidates, 139 reduced sum-free points, 99 unprotected points. Four had \(C(t)\) larger than the orbit; the minimum size was 39. This establishes minimality only within that bounded search. |
| Overlap criterion | Exhaustively compared 26,328 pairs of local automorphisms in four reduced sum-free examples of sizes 39, 117, 121 and 234, ranks 5–7. Of these, 25,680 had overlap elements above rank three. Agreement through rank three was equivalent to agreement on the full overlap in every comparison. |
| Several Δ elements | Seed 33407, 201 structured rank-six/seven attempts; 70 reduced sum-free intervals with multiple Δ elements. In 63 cases with at least two unprotected Δ elements and at most 700 elements, tested joint pointwise-stabilizer orbits; no correlation obstructing independent projected choices was found. H and J also had no failure on the 128 tested unprotected points. These are bounded observations only. |

The last search used
\[
W=\{\,2a-b,\ a^4,\ b^4,\ 2b-a\,\},
\qquad
y=\{2a,3a,2b,3b\},
\]
optionally adjoining one residual pair and its sum. The construction used \(2\le a\le8\), \(a<b<2a\), and sampled residual entries in \(1,\ldots,17\). It is not an exhaustive rank-six or rank-seven census.

The new programs are `independent.py`, `audit.py`, `bounded.py`, `multiple.py`, and `gluing_checks.py` in the designated working folder. They use literal multiset merging and exhaustive graph automorphism search, without importing the project catalogue or enumeration implementation. The symbolic check is the explicitly identified rerun from the earlier report. I did not regenerate all 473 rank-four types or the complete rank-six/seven catalogues.

Reproduction commands, from the working folder:

```sh
python3 -B independent.py > examples.json
python3 -B audit.py > audit.json
python3 -B bounded.py > bounded.json
python3 -B multiple.py > multiple2.json
python3 -B gluing_checks.py > gluing_checks.json
python3 -B ../REQ-332/symbolic.py > symbolic334.json
```

**CONJECTURAL / UNRESOLVED.** I have neither proved (A) in ranks eight and higher nor found a counterexample involving two arithmetic presentations. The proved reduction is to simultaneous local-isomorphism compatibility through rank three. The explicit obstruction shows why individual proper-interval realizability cannot replace that compatibility or global arithmetic realizability.

No network was used. Prior-work comparison was limited to the supplied local paper, frozen note and earlier reports; no external novelty claim is made.