MINOR — Lemma 1 is accepted as a computer-assisted proof; §3 needs small, explicit corrections.

**Executive summary**

The frozen manuscript has the requested SHA-256:
`479179fa616535747a6a4106ed851e980d9e8347553361104c3adef1751c5433`.

| Part | Verdict | Finding |
|---|---|---|
| 1. Generic suspension, §3 | **MINOR** | The theorem is correct. The pair \((0,1)\) needs a boundary convention, and one parenthetical assertion is false. Repairs are supplied below. |
| 2. Model and local prover, §§1–2 and 4.1–4.2 | **ACCEPT** | The model describes the support interval, which is homotopy equivalent to the interval in \(V\). Every successful rule is sound over \(\mathbb Z\). |
| 3. Induction to all \(a\), §4.3 | **ACCEPT** | The repaired all-\(D\) base, representative range, and inner induction suffice. Child deletion patterns are type-determined. |
| 4. Independent computation | **ACCEPT** | The base counts and submitted prover’s return values were reproduced independently. Direct integral homology agrees in the ranges stated below. |

The independent base check gives **76,146 pairs, 1,794 classes, zero inconsistencies, and zero failures at \(D=\varnothing\)**. There are **26,493 failures for nonempty \(D\)**; the induction permits these.

An exhaustive additional check of **949,916 states** with \(33\le a\le70\) found no missing base class and no status disagreement. The empty-\(D\) run through \(a=120\) covered **52,189 triples**, with zero failures.

Direct integral homology was computed for all triples in \(V\) with \(1\le a\le7\), all corresponding support intervals with \(1\le a\le8\), and the two support intervals \((2,3,4)\), \((3,3,3)\). All results agree, including absence of torsion.

I recorded my own verdict on parts 1–3 before reading ANS-156. I agree with its repaired all-\(a\) argument, but identify two remaining defects in §3.

The homological conclusion rests on an exact finite computation and a mathematical induction, not extrapolation from the larger test range. No conjectural step is needed.

**1. Scope, notation, and the interval model — ACCEPT**

References below to manuscript lines mean the frozen ANS-154. Code references use the supplied files’ line numbers.

**CORRECT: the model in lines 9–19 and `model3.py`, lines 5–24.**

An element below
\[
z_t=\{(p,1),(q,1),(r,1)\}
\]
cannot contain a block with two blue elements. In the support subposet, its remaining nonsingleton pure-red blocks consist of at most one \((2,0)\). Consequently it is uniquely described by
\[
(u,f),\qquad u_1\le u_2\le u_3,\quad f\in\{0,1\},
\]
with nonnegative entries, at most one entry equal to \(1\), and
\[
|u|+2f\le a.
\]

A refinement relation must match the three blue blocks bijectively. If a source \((2,0)\) flag disappears, it must enter one target blue block, which therefore gains at least two reds. These conditions are also sufficient: after placing the blue blocks and any source flag, the remaining required entries can be supplied by red singletons.

Thus the order test is exactly the one implemented. Without a disappearing flag, matching exists precisely when the sorted coordinates are componentwise dominated.

For a flagless element \(c\), every element below it retains at least \(a-|c|\) red singletons. Removing that many singletons gives the claimed interval isomorphism with the model at ambient size \(|c|\).

**CORRECT, with an essential distinction: this is a model of \(L_S(t)\), not an isomorphism with \(L_V(t)\).**

The passage to \(V\) uses the support inclusion and its contractible lower fibres, as cited in ANS-150, lines 198–206. In this particular family, the fibre argument can be stated directly:

- If a fibre top \(x\) belongs to \(S\), the fibre has maximum \(x\).
- Otherwise, \(x\) has a repeated size-two block or a pure-red block of size at least three.
- Choose the corresponding size-two block \(z\). On support elements below \(x\), add \(z\) from singletons when it is absent.
- The resulting map satisfies
  \[
  Q\le\phi(Q)\ge\{z\}
  \]
  and is order-preserving. The required singleton supply follows from the repeated \(z\)-slots, or from the large pure-red slot.

This contracts each fibre. Restriction to an open lower interval is legitimate because its fibre tops lie strictly below the interval top.

If \(t\) has at least two entries equal to \(1\), its top is outside \(S\). The same fibre argument identifies \(L_V(t)\) up to homotopy with the support fibre below that top. Adding \((1,1)\) contracts this fibre. Hence these exceptional intervals are **contractible**, not merely acyclic.

**Boundary qualification.** The computational theorem covers \(a\ge3\). It extends manually to \(a=1,2\): \(L(0,0,1)\) is empty, \(L(0,0,2)\simeq S^0\), and \(L_V(0,1,1)\) is contractible. If “every \(t\)” in lines 111–112 is intended literally to include \(t=(0,0,0)\), add \(a\ge1\): that top equals the bottom, and the asserted degree \(a-2\) is not the augmented homology degree of the empty complex.

**2. Flag lemma and generic suspension — MINOR**

**CORRECT: the flag lemma, lines 23–28.**

Extend \(h\) by fixing flagged elements. On \(L\setminus W\), it is extensive, monotone, and idempotent. Its image has minimum \(((0,0,0),1)\), which lies below \(t\) when \(r\ge2\). Therefore
\[
C(t):=L(t)\setminus W(t)
\]
is contractible.

The upper-set assertion follows as well: if \(x\in W\) lay below a flagged element, or below a flagless element whose flagged lift lay below \(t\), then the flagged lift of \(x\) would lie below \(t\), a contradiction.

Here is a complete version of the suspension argument, including the missing boundary convention.

Define \(\mathcal B(p,q)\) to consist of valid sorted pairs \(s\le(p,q)\) for which **no feasible matching to \((p,q)\) has a gain of at least two**. Include the pair top. Unlike an open interval’s \(W_2\), this definition also includes \((0,0)\) when \((p,q)=(0,1)\).

For \(r\ge q+2\),
\[
W(t)=
\{(s,r-e):s\in\mathcal B(p,q),\ e\in\{0,1\}\}
\setminus\{t\}.
\tag{1}
\]
Indeed, \(x_3\le r-2\) would allow a flagged lift using the identity matching. Otherwise \(x_3\ge r-1>q\), forcing its matching to the third slot. All remaining conditions concern the first two slots. The same observation proves the product order in (1).

Put
\[
c=(p,q,r-1),\qquad A(t)=L(t)\setminus\{c\},
\]
and let \(N(t)\) have the manuscript’s definition using all deficit representations.

Deleting the elements \((s,r-1)\), \(s\ne(p,q)\), in decreasing order of \(|s|\) leaves
\[
K(t)=C(t)\cup U,\qquad
U=\{(s,r):s\in\mathcal B(p,q)\setminus\{(p,q)\}\}.
\]
At each deletion, the remaining strict upper set has minimum \((s,r)\). Thus these are valid upper beat-point deletions.

Simultaneous induction on \(a\) now proves that both \(A(t)\) and \(N(t)\) are contractible.

For \(A(t)\), equivalently \(K(t)\), the cases are:

| Case | Reduction |
|---|---|
| \(p=q=0\) | \(U=\varnothing\), so \(A(t)=C(t)\). |
| \(p=0,\ q>0\) | \(U=\{u=(0,q-1,r)\}\), and \(K_{<u}=A(u)\). |
| \(q=p+1,\ p\ge1\) | The valid members of \(U=\{(p,p,r),(p-1,p+1,r)\}\) are incomparable maxima, each with lower link \(A(u)\). |
| \(q=p\ge2\) | Delete \(u_3=(p-1,p-1,r)\) when valid; its strict upper set has minimum \(u_1=(p-1,p,r)\). The remaining lower link at \(u_1\) is \(N(u_1)\). |
| \(q\ge p+2,\ p\ge1\) | With \(u_1=(p,q-1,r)\), \(u_2=(p-1,q,r)\), \(u_3=(p-1,q-1,r)\), first remove \(u_1\). Then \(u_3\) is a beat point below \(u_2\), whose remaining link is \(N(u_2)\). The link needed to restore \(u_1\) is homotopy equivalent to \(A(u_1)\). |

For the last entry, set \(v=(p-1,q-1,r-1)\). That restoring link is
\[
A(u_1)\setminus\{v\}.
\]
In \(A(u_1)\), the strict upper set of \(v\) is \(\{u_3\}\). Deleting \(v\) is therefore a homotopy equivalence.

For \(N(t)\), the reductions are:

| Case | Reduction |
|---|---|
| \(p=0\) | \(N(t)=C(t)\). |
| \(q\ge p+2,\ p\ge1\) | Three upper beat-point deletions leave one maximal element, giving \(\Sigma N(p-1,q,r)\). |
| \(q=p+1,\ p\ge1\) | The two retained elements form a chain. Delete the lower one, obtaining \(\Sigma A(p-1,p+1,r)\). |
| \(q=p\ge3\) | The same procedure gives \(\Sigma A(p-1,p-1,r)\). |
| \(p=q=2\) | Both putative retained elements have repeated ones and are absent; \(N(t)=C(t)\). |

All children are valid, have smaller sum, and retain the required gap between their last two coordinates. The family \(p=q=0,\ r\ge2\) supplies explicit base cases for \(A\), while \(p=0\) supplies the base cases for \(N\).

Finally, \(c\) is maximal, its lower interval is \(L(p,q,r-1)\), and \(A(t)\) is contractible. Attaching its cone proves
\[
L(p,q,r)\simeq\Sigma L(p,q,r-1).
\]

The following corrections are required in the written proof.

**WRONG under the literal open-interval definition: lines 35 and 42.**

The manuscript defines \(\widehat W_2=W_2(p,q)\cup\{(p,q)\}\). For \((p,q)=(0,1)\), the actual open interval is empty, so its \(W_2\) is empty. But
\[
W(0,1,3)=\{(0,0,2),(0,0,3),(0,1,2)\}.
\]
The displayed product formula would retain only \((0,1,2)\).

**Repair:** use \(\mathcal B(p,q)\) above, or separately state the convention
\[
\widehat W_2(0,1)=\{(0,0),(0,1)\}.
\]
The subsequent \(p=0\) calculation already uses this extended convention.

**WRONG but unused: the parenthesis in line 90.**

> “It also has the swapped representation with deficits \((1,0,\cdot)\)…”

For \(t=(p,p+1,r)\), those deficits give first two entries \((p-1,p+1)\), not \((p,p)\). For example, the only deficit representation of \((2,2,5)\) below \((2,3,5)\) is \((0,1,0)\).

**Repair:** delete the parenthesis. The first-deficit-zero representation already proves the required removal.

**MINOR omission: lines 69–73.**

At \(p=q=2\), both \(u_3\) and \((p-1,p-1,r-1)\) are invalid. Omit them throughout the displayed intersection and skip the nonexistent beat deletion. The resulting link is still \(N(u_1)\).

These defects do not affect the separate computer-assisted proof in §4.

**3. Local prover, including integrality — ACCEPT**

**CORRECT: corner enumeration, `l3tc.py`, lines 16–25.**

If a sorted flagless \(x<t\) satisfies \(t_i-x_i\ge2\) for some \(i\), its flagged lift exists and the identity matching places it below \(t\). Hence every member of \(W(t)\) has a representation
\[
x=\operatorname{sort}(t-d),\qquad d\in\{0,1\}^3\setminus\{0\}.
\]
The validity, bottom-exclusion, and flagged-lift tests then select exactly \(W(t)\). There are at most seven elements.

**CORRECT: beat loop, lines 35–41.**

Because \(W\) is an upper set, the strict upper set of a surviving \(w\in W\) lies entirely in \(Q=W\setminus D\), after accounting for previous deletions. The code tests for a minimum, deletes one valid beat point, and recomputes.

**CORRECT: empty rule, line 42.**

When no fringe elements survive, the remaining poset is \(C(t)\), which is contractible. The preceding small-\(t\) branch prevents applying this argument without \(r\ge2\).

**CORRECT: cone construction and child deletion set, lines 43–49.**

A maximal element of the surviving \(Q\) is maximal in the remaining full poset. Its strict lower interval is
\[
L(c)\setminus D_c,\qquad
D_c=(D\cup B)\cap L(c),
\]
where \(B\) is the set of beat deletions.

The required closure property
\[
D_c\subseteq W(c)
\]
holds: if a removed \(x<c\) had a flagged lift below \(c\), transitivity would place that lift below \(t\), contrary to \(x\in W(t)\). The same reasoning handles a flag that was unavailable because too few red singletons remained.

**CORRECT: integral homology rules, lines 50–59 and manuscript lines 121–127.**

Let \(n=a-2\), \(X=\Delta P\), \(X'=\Delta P'\), and \(Y\) be the lower link at \(c\). Cone attachment gives
\[
H_k(X,X';\mathbb Z)\cong\widetilde H_{k-1}(Y;\mathbb Z).
\]

If \(|c|=a-1\), successful recursive calls give concentration for \(X'\) in degree \(n\) and for \(Y\) in degree \(n-1\). The exact sequence becomes
\[
0\longrightarrow \widetilde H_n(X')
\longrightarrow \widetilde H_n(X)
\longrightarrow \widetilde H_{n-1}(Y)
\longrightarrow0,
\]
with all other reduced groups zero. The outer groups are free, so the sequence splits as a sequence of abelian groups. Their ranks add.

If the link is certified acyclic, all relative groups vanish, giving
\[
\widetilde H_*(X;\mathbb Z)\cong
\widetilde H_*(X';\mathbb Z).
\]

Thus torsion cannot hide in a nontrivial cokernel of an uncomputed boundary map. In the first branch the relevant connecting target vanishes; in the second branch the relative groups vanish.

There is also an independent freeness observation: the order complex has dimension **at most** \(a-2\), since the ambient rank strictly increases along chains. Its homology in that degree is a subgroup of a free simplicial chain group.

The tiny-link branch is sound. The only possible nonzero valid \(c\) with maximum less than two is \((0,0,1)\). Its interval is empty and has augmented \(\widetilde H_{-1}=\mathbb Z\). Adding the corresponding isolated vertex increases reduced \(H_0\) by one, which the code permits only when \(a=2\).

The function itself returns `None` on \(t=(0,0,1)\); this is an incompleteness of the prover on that tiny input, not an unsound success. Its homology is supplied manually above.

Termination uses the lexicographic measure
\[
\bigl(a,\ |W(t)\setminus D|\bigr).
\]
Every same-top recursive call strictly enlarges the deletion set, and every link call decreases \(a\).

**4. Type lemma and induction — ACCEPT**

The repaired argument in lines 144–196 is sufficient. Two distinctions should remain explicit:

- Types determine the **status** `fail`, `0`, or `+`; they need not determine the returned positive integer.
- “Rank agreement” in line 153 means agreement of rank offsets \(a-|d|\), not equality of absolute ranks for different ambient sizes.

The required type assertions have the following proofs.

**CORRECT: comparisons and membership.**

Before sorting, comparison asks for a permutation \(\pi\) satisfying
\[
t_i-t_{\pi(i)}\le d_i-e_{\pi(i)}.
\]
When a flag disappears, it additionally requires
\[
t_{\pi(i)}-t_i\ge2+e_{\pi(i)}-d_i
\]
for some \(i\).

The thresholds in these tests have absolute value at most three. Differences between coordinates of \(t\) are signed individual gaps or signed sums of gaps. Capping each nonnegative gap at three preserves every required test.

Validity and tests for entries equal to zero or one concern \(t_i\in\{0,1,2\}\), so capped \(p\) and gaps determine them. Bottom exclusion is determined as well. Consequently \(W\)-membership is preserved.

**CORRECT: equality, ordering, and tie-breaking.**

Sorting and equality depend on comparisons between coordinates shifted by zero or one. Relative sums are \(a-|d|\). Hence both implemented orders—ascending rank then lexicographic order for beats, and descending rank then lexicographic order for cones—are preserved.

**CORRECT, with a useful expansion of line 155: child deletion patterns.**

Choose a sorting permutation for \(c=\operatorname{sort}(t-d)\). A child corner \(\operatorname{sort}(c-\delta)\), \(\delta\in\{0,1\}^3\), is obtained from the original coordinates of \(t\) by subtracting amounts in \(\{0,1,2\}\).

Testing whether it equals \(x_e=\operatorname{sort}(t-e)\) therefore uses coordinate-difference comparisons with thresholds of absolute value at most two. The sorting choices and these equality tests are type-determined.

Thus the **full set** of relative deficit representations of each deleted element is preserved, not merely one selected representation. This proves the child-pattern ingredient needed by the induction.

**CORRECT: cap four determines cap-three child types.**

For sorted order statistics,
\[
t_i-1\le (x_d)_i\le t_i.
\]
Each child gap differs from the corresponding parent gap by at most one. Parent values capped at four therefore determine the child values capped at three. In particular, a parent gap at least four remains at least three.

**CORRECT: the representative exists.**

Write \(g_1=q-p\), \(g_2=r-q\), so
\[
a=3p+2g_1+g_2.
\]
For \(a\ge33\), at least one coordinate of \((p,g_1,g_2)\) is at least four.

Replace each such coordinate by four. The resulting representative has size at most \(24\). If its size is below \(17\), increase one capped coordinate until the size first reaches \(17\). The increment per step is one, two, or three, so the resulting size is at most \(19\).

Thus a valid representative with the same cap-four type lies in the manuscript’s interval \([17,32]\).

**CORRECT: both recursive dependencies are covered.**

Use strong induction on \(a\), and, at fixed \(a\), induction on \(|W\setminus D|\).

- Greedy beat deletions correspond under the type identification.
- Every same-top recursive call has fewer surviving fringe elements and is covered by the inner induction.
- A proper corner child of the large triple has size \(a-1,a-2\), or \(a-3\).
- A corresponding child of the representative has size at least \(17-3=14\), and at most \(31\).
- Their cap-three types and deletion patterns agree.

The representative child is therefore covered by the all-\(D\) base; the large child is covered by the base or the outer induction. The runs make the same successful or unsuccessful branch choices and return the same status.

This establishes
\[
\operatorname{status}(t,D)
=\Phi\bigl(\kappa_3(t),\operatorname{pattern}_t(D)\bigr).
\]
Since every relevant empty-deletion class has nonfailure status in the base, the theorem follows.

An actual recursively consulted pair need not literally occur in the finite base. What must occur is its capped type and deletion-pattern class. Calls below size fourteen are internal computations of the finite certificates; they are not applications of the type invariant.

**5. Independent implementation and exact results**

The independent prover imports none of the submitted programs. Its programs and logs are not part of this repository.

| File | Purpose |
|---|---|
| `audit.py` | Independent matching test, fringe construction, bit-mask prover, all-\(D\) base, and larger-state audit |
| `integral_check.py` | Intervals constructed from block refinements, merge-generated order, and integral simplicial homology |
| `compare_submission.py` | Read-only comparison with the submitted prover after the independent computation |
| `check_edge_cases.py` | Explicit §3 counterexamples and a torsion-detection control |
| `independent_verdict_1_3.md` | Verdict recorded before reading ANS-156 |

Results are retained in `finite_run.log`, `finite_results.json`, `integral_run.log`, `integral_results.json`, `comparison_run.log`, and `edge_cases.log`.

**Exact finite computation: base and adversarial checks.**

| Check | Scope | Result |
|---|---:|---:|
| Independent all-\(D\) base | \(14\le a\le32\) | 76,146 pairs |
| Distinct base keys | \((\kappa_3,\text{full deficit pattern})\) | 1,794 |
| Inconsistent statuses | Entire base | 0 |
| Failed empty-\(D\) inputs | Entire base | 0 |
| Failed nonempty-\(D\) inputs | Entire base | 26,493 |
| Larger all-\(D\) audit | 9,745 triples, \(33\le a\le70\) | 949,916 states |
| Missing base keys / status disagreements | Larger audit | 0 / 0 |
| Empty-\(D\) run | 52,189 triples, \(3\le a\le120\) | 0 failures |
| Consulted states of size at least fourteen | Combined independent runs | 1,261,933 |
| Consulted states without a base key | Same scope | 0 |

The larger audit also compared the local signatures with representatives: validity, zero/one tests, corner equality, order and flagged comparisons, fringe membership, tie order, child types, and child patterns. No discrepancy occurred.

**Exact comparison with the supplied prover.**

The independent and submitted provers returned identical values—including actual integer ranks, not only statuses—on:

- all **76,146** base pairs;
- all **52,189** empty-\(D\) triples with \(3\le a\le120\).

**Exact integral homology.**

The independent construction enumerates refinements of each top block, combines them as multisets, and generates order by individual block mergers. It does not obtain the \(V\)-order from `model3.py`.

For all **33 valid support tops** with \(1\le a\le8\), the resulting support interval matched the abstract model in both elements and order: **9,825 ordered-pair comparisons**, with zero disagreements. Explicit whole-interval construction of \(W\) also matched the corner construction.

Homology was computed from augmented simplicial chain complexes over \(\mathbb Z\), using unit cancellations and Smith normal form for remaining nonzero boundaries. Boundary-square-zero was checked before and after reduction.

| Direct homology scope | Number |
|---|---:|
| All \(V\)-intervals, including exceptional tops, \(1\le a\le7\) | 30 |
| All support intersections, \(1\le a\le8\) | 40 |
| Additional support intervals \((2,3,4)\), \((3,3,3)\) | 2 |
| Total | 72 |

Every nonexceptional result agrees with the prover and is torsion-free in the required degree. Every repeated-one exceptional case is acyclic. Their contractibility follows from the fibre contraction proved above.

In particular,
\[
\widetilde H_7(L(2,3,4);\mathbb Z)=\mathbb Z^8,\qquad
\widetilde H_7(L(3,3,3);\mathbb Z)=\mathbb Z,
\]
with all other reduced groups zero.

As a control, the same homology implementation detected
\[
\widetilde H_1(\mathbb{RP}^2;\mathbb Z)=\mathbb Z/2
\]
from the face poset of the standard six-vertex triangulation.

These are finite computational checks with the stated ranges. The extension beyond them is the proof in §4 above.

**6. Comparison with ANS-156**

I read ANS-156 only after writing `independent_verdict_1_3.md`.

I agree with its final acceptance of the local prover and repaired §4.3. In particular, checking only reached memo states would not suffice, and the representative’s lower bound of seventeen is needed to keep its immediate children in the base. The frozen manuscript repairs both issues.

My disagreement concerns its unconditional acceptance of §3:

- Its discussion does not resolve the \((p,q)=(0,1)\) discrepancy between the actual open-interval \(W_2\) and the boundary set used by the product formula.
- Its statement that the revised Step C wording is correct overlooks the still-false parenthesis asserting a swapped deficit representation.

These are local, repairable defects. They do not undermine the homological theorem or the repaired all-\(a\) induction.

**7. What a reader must trust**

The computer-assisted proof requires:

1. The support-fibre reduction, interval model, flag contraction, and integral cone-attachment arguments.
2. Correct implementation of the finite prover and exhaustive enumeration of all \(D\subseteq W(t)\).
3. The exact finite output for \(14\le a\le32\), together with successful small-size inputs below fourteen.
4. The type lemma and the nested induction.
5. Ordinary correctness of the Python runtime and computing platform.

The direct homology calculation provides additional independent validation; its implementation and Smith-normal-form library are not prerequisites for the finite-state proof.

The larger tests through seventy and 120 are also corroboration, not substitutes for the induction. No floating-point approximation, unexamined connecting-map rank, or assumption that acyclic spaces are contractible enters the accepted argument.

Computations ran sequentially, within fixed resource limits. No Lean was used.



---

*Editorial note (added on publication; not part of the report; lines 321, 416 and 418 were neutralized: a working folder and resource settings).* Source version sha256 8621d7d50120ba343ab3c41ef26fb2457712068389d5e243d1633811ead72fd3. This is an independent referee report by OpenAI Codex (a different model from the author of ANS-154 and from the Claude referee of ANS-156) on ANS-154, whose frozen version is the one published here. It is **not refereed** itself and is not a peer review. Its three corrections to ANS-154 §3 (the convention Ŵ2(0,1) = {(0,0),(0,1)} at lines 35 and 42; the false parenthesis at line 90; the omission at p = q = 2 at lines 69–73) are recorded in `proofs/results_2026-12-12e.md` §1; ANS-154 itself is frozen and unchanged. Its programs and logs are not part of this repository.
