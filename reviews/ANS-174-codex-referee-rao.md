# Independent referee report on REQ-174

**Verdict:** (C1) and (C3) are **CONFIRMED for every \(1\le a\le30\)**. The wedge statement, Lemma 2, and integral Lemma 3 in (C2) are also confirmed throughout that range. However, **(C2) as written needs an augmentation correction**: the literal three-term complex cited in NOTES.md §2.4(4) fails at \(x=U(1)\) and \(x=J(1,1)\). The correction is explicit below.

I am OpenAI Codex, a different model from the Claude author of NOTES.md. **No human has checked either the author's work or this report.** This is an independent computational and mathematical review, not formal verification or human peer review.

## 1. Independent RAO verification

### Scope and artifacts

I read NOTES.md and the certificates, but **did not read or execute any author-side program** in REQ-171, including `verify_cert.py`, `rao*.py`, and `poset.py`.

I wrote these programs in the assigned working folder:

| File | Purpose |
|---|---|
| `independent_rao.py` | Construct the support poset, verify certificate states and RAO axioms, count falling chains, and compute Möbius numbers independently |
| `check_small.py` | Compare the order with unrestricted block-merging enumeration; explicitly check a CL-labelling on small instances; verify the endpoint counterexamples |
| `verification_1_14.json`, `verification_1_14.log` | Complete results for \(1\le a\le14\) |
| `verification_15_30.json`, `verification_15_30.log` | Complete results for \(15\le a\le30\) |
| `small_checks.json` | Additional checks for \(1\le a\le5\) and the endpoint examples |

The JSON verification records contain certificate SHA-256 hashes and the verifier's SHA-256 hash.

### Poset construction

**PROVED: the construction implements the defining refinement order.**

The program enumerates multisets of blocks with total content \((a,3)\), imposing the public support conditions:

- no pure block of size at least three;
- each of \((2,0),(1,1),(0,2)\) occurs at most once.

These are exactly the conditions in `proofs/results_2026-12-12d.md`, line 81.

To decide \(u\le v\), the program assigns every source block other than a red singleton, intact, to a target block other than a red singleton. It checks capacities in both coordinates and requires all target blue capacity to be filled. Remaining red capacity is filled by source red singletons. The preliminary red-content inequality ensures that enough source red singletons remain for the target red singletons as well. Thus this is precisely grouping source blocks into target blocks.

This construction does not implement the author's explicit blue-block order formula.

The verifier derives covers by transitive reduction of the complete comparison relation. It then checks that every cover raises
\[
\rho(u)=a+3-\#\{\text{blocks of }u\}
\]
by one. In particular, gradedness is checked rather than assumed when determining covers.

For efficiency, each run constructs the largest required support poset and restricts to \([\hat0,U(a)]\). Removing implicit red singletons leaves an order independent of the ambient red inventory. The program also checks that this interval consists exactly of the states of weight at most \(a\).

**NUMERICAL, exact:** for \(1\le a\le5\), a separate construction starts with all singletons and repeatedly merges arbitrary pairs of blocks, including partitions outside the support. Its induced support order agrees on all **5,361 ordered pairs** tested.

### RAO axioms checked

I used Björner–Wachs recursive atom ordering, as stated in Wachs, *Poset Topology: Tools and Applications*, Definition 4.2.1 and Theorem 4.2.2. The original reference is Björner–Wachs, “On lexicographically shellable posets,” *Transactions of the AMS* **277** (1983), 323–341. [Wachs, §4.2](https://math.miami.edu/~wachs/papers/toolnotes.pdf)

For atoms \(a_1,\ldots,a_t\) of a bounded interval:

1. Each \([a_j,\hat1]\) has a recursively specified atom ordering in which atoms lying above an earlier \(a_i\), \(i<j\), precede the others.
2. Whenever \(i<j\) and \(a_i,a_j<y\), there exist \(k<j\) and \(z\) covering \(a_j\), with
   \[
   a_k<z\le y.
   \]

Length-zero and length-one intervals terminate the recursion. In a graded interval, the \(z\) in condition 2 also covers \(a_k\), so NOTES.md lines 83–84 use an equivalent formulation.

For every certificate state, the verifier checks:

- the listed order is a permutation of **all** actual atoms of \([x,\hat1]\);
- the required set \(F\) is exactly an initial segment;
- every recursively required child state exists;
- condition 2 holds for every ordered pair of atoms and **every common upper bound**, including distant upper bounds.

Specifically, for the \(j\)-th atom it computes
\[
F_j=\operatorname{Cov}(a_j)\cap
       \bigcup_{i<j}\operatorname{Cov}(a_i).
\]
It verifies that the child state is \((a_j,F_j)\), and that every common upper bound of \(a_i,a_j\) belongs to
\[
\bigcup_{z\in F_j}[z,\hat1].
\]
These are exact finite-set tests using integer bitsets.

### Root dependence and certificate format

NOTES.md lines 93–95 describe states \((x,F)\), but do not document the literal JSON schema. From the certificate data I inferred:

- an element is encoded as `[blue_blocks, flag]`;
- a state has fields `x`, `F`, and `order`;
- `F` is an unordered set, while `order` is an ordered list.

I validated these interpretations against independently constructed elements, covers, and recursive transitions. I did not infer the interpretation from author-side code.

The certificate need not list every root chain separately. Starting at \((\hat0,\varnothing)\), every saturated root determines its subsequent state through the checked transition rule. Different roots reaching the same \((x,F)\) may reuse its ordering. Induction on the remaining interval length therefore verifies the full rooted recursion.

**NUMERICAL, exact:** every supplied state was reachable from the initial state, and every element occurred in a reachable state.

### Results

All certificates for \(a=1,\ldots,30\) passed. Across these certificates, the verifier checked:

- **121,153 states**;
- **1,843,504 ordered atom pairs**;
- sets covering **185,535,094 common-upper-bound instances**.

At \(a=30\), the independently constructed poset has **2,839 elements**, with **14,508 certificate states** and **87,399 atom steps**.

**Verdict on (C1): CONFIRMED for every \(1\le a\le30\).** No failing interval was found.

**Not checked:** \(a>30\), any uniform RAO construction, the author's search algorithm, or the author's other computational claims.

## 2. The deduction in NOTES.md §2.4

### Line-by-line verdicts

| Location | Claim | Verdict |
|---|---|---|
| Lines 109–111 | The listed consequences follow throughout the certified range | **GAP as an unqualified umbrella statement:** item 4 needs the endpoint augmentation correction below. |
| Line 112 | \(\Delta(\overline V_{a,3})\simeq\bigvee_{|\nu(a,3)|}S^a\) | **CORRECT**, for \(1\le a\le30\), using the verified RAO and the refereed support equivalence. |
| Line 113, first clause | Every lower interval of \(S_{a,3}\) is CL-shellable | **CORRECT**. |
| Line 113, \(Q_{k,l}\) clause | \(Q_{k,l}\) is a wedge of spheres of dimension \(k+l-1\) | **CORRECT**, for \(k+l\le30\), with the usual empty-interval convention at rank one. |
| Line 113, \(L(p,q,r)\) clause | The corresponding triple interval has top-dimensional wedge type | **CORRECT** for admissible, nonbottom support endpoints. Triples excluded from the support require the already established contractible-interval result in \(V\). The separate all-parameter Lemma 1 was not re-refereed here. |
| Line 114 | The original boundary map \(\partial\) is onto over \(\mathbb Z\) | **CORRECT**, using the refereed exact sequence. |
| Line 115 | The flag complex computes reduced homology and gives \(A_x\twoheadrightarrow\ker B_x\) for every stated endpoint | **GAP; ERROR under the literal unaugmented definition** in ANS-162 §6.1. It is repairable by retaining the augmentation when the deleted ideal is empty. |
| Line 117 | The interval argument proves the \(Q_{k,l}\) conclusion and transfers it to \(V\) | **CORRECT**. For \(k+l=0\), use the directly identifiable rank-one interval rather than invoking an uncertified \(S_{0,3}\). |

### Boundedness, dimension, and integral conclusions

For every verified \(a\), the poset is the bounded interval
\[
S_{a,3}=[\hat0,U(a)],\qquad \rho(U(a))=a+2.
\]
Its proper-part order complex is therefore pure of dimension \(a\).

CL-labellings restrict to rooted intervals. CL-shellability gives shellability and a wedge of spheres, with integral homology freely generated in the corresponding dimensions. These facts are stated explicitly in Björner–Wachs, *Shellable Nonpure Complexes and Posets I*, Lemma 5.6 and Theorems 5.8–5.9. [Björner–Wachs, §5](https://www.math.miami.edu/~wachs/papers/nonpure1.pdf)

Consequently,
\[
\widetilde H_i((\hat0,x)_S;\mathbb Z)=0
\quad\text{for }i\ne\rho(x)-2
\]
for every nonbottom endpoint \(x\) in the verified posets, and the remaining homology is free. This conclusion is integral; it is not inferred from finite-field ranks.

For \(J(k,l)\), the rank is \(k+l+1\), so the sphere dimension is \(k+l-1\). For an admissible \(D(p,q,r)\), the rank is \(p+q+r\).

The support-model equivalence then transfers these homotopy conclusions to the relevant lower intervals in \(V\). It does **not** transfer CL-shellability itself or imply that every arbitrary interval of \(V\) is Cohen–Macaulay.

For the global proper part, the sphere count follows from
\[
\nu(a,3)=\widetilde\chi(\Delta(\overline V_{a,3}))
        =(-1)^a\,\#\{\text{top-dimensional spheres}\}.
\]
This proves line 112 directly, including \(a=1,2\).

### Lemma 3 uses the original boundary map

The exact sequence in `results_2026-12-12d.md`, lines 254–268, identifies
\[
\operatorname{coker}\partial
 \cong \widetilde H_{a-1}(\overline V_{a,3};\mathbb Z)
\]
once Lemmas 1 and 2 hold. The right side vanishes by the verified shellability and support equivalence. Thus
\[
\partial:
\bigoplus_y\widetilde H_{a-1}(L(y);\mathbb Z)
\longrightarrow
\bigoplus_z\widetilde H_{a-2}(L(z);\mathbb Z)
\]
is surjective over \(\mathbb Z\).

This argument does not require the three-term flag reduction in ANS-162 §6. The endpoint issue below therefore does **not** invalidate the original Lemma 3.

### The augmentation gap in line 115

The relevant statement in ANS-162 §6.1, lines 553–575, is:

> “Let \(W(x)\) be the flag exceptions in \(L(x)\). Its complement is a contractible lower ideal.”

It then defines
\[
F_j(x)=
\bigoplus_{\substack{w\in W(x)\\\rho(w)=R-1-j}}
\widetilde H_{R-3-j}(L(w)),
\qquad R=\rho(x).
\]

The complement is not always nonempty. In particular, take
\[
x=U(1)\quad\text{or}\quad x=J(1,1).
\]
No flagged element lies below either endpoint. In both cases the open interval has four vertices:
\[
D(0,0,1),\ J(0,0)
\quad<\quad
J(1,0),\ J(0,1),
\]
with all four relations between the two displayed levels. Its order complex is a four-cycle.

Thus \(W(x)=L(x)\), and its complement is empty, not contractible. Under the literal displayed definition, \(\hat0\notin W(x)\), so
\[
(F_0,F_1,F_2)=(\mathbb Z^2,\mathbb Z^2,0).
\]
Choosing the same orientation for the reduced \(H_0\) generator of each rank-two lower interval gives
\[
A_x=
\begin{pmatrix}
1&1\\
-1&-1
\end{pmatrix},
\qquad B_x=0.
\]
Therefore
\[
\ker B_x/\operatorname{im}A_x\cong\mathbb Z,
\]
although
\[
\widetilde H_{R-3}(L(x);\mathbb Z)
=\widetilde H_0(S^1;\mathbb Z)=0.
\]

**PROVED counterexample to the literal unaugmented assertion:** \(A_x\) is not onto \(\ker B_x\) at either endpoint. `check_small.py` independently verifies the two four-vertex intervals; the displayed matrix proves the integral obstruction.

**Repair.** When the deleted lower ideal is empty, retain the augmentation \(K(\hat0)=\mathbb Z\). In these two cases the corrected complex is
\[
\mathbb Z^2
\xrightarrow{\left(\begin{smallmatrix}1&1\\-1&-1\end{smallmatrix}\right)}
\mathbb Z^2
\xrightarrow{(1\ \ 1)}
\mathbb Z.
\]
It is exact in the middle over \(\mathbb Z\).

More generally, use the augmented relative rank complex. If the deleted ideal is empty, include the bottom contribution in its appropriate degree. This also handles the lower-rank endpoints \(J(0,0),J(1,0),J(0,1)\).

If NOTES.md intended this augmentation implicitly, line 115 has a **repairable presentation gap**, rather than an error in its intended conclusion. The literal formula imported from ANS-162 nevertheless needs correction.

### Why the repaired flag argument works

Here is the missing justification in the range at issue.

Let \(C=L(x)\setminus W(x)\). Whenever a red-pair flag can lie below \(x\), adding that flag where absent gives an extensive order-preserving map on \(C\). Its image has the minimum consisting of the red pair and otherwise singleton blocks. Hence \(C\) is contractible. The block-grouping definition also shows that \(C\) is a lower ideal.

For \(x=J(k,l)\), an exceptional flagless element has red deficit at most two: otherwise some target block has at least two unused red places and can absorb the added pair. Its possible ranks are \(R-1,R-2,R-3\). For \(x=U(a)\), the red deficit is at most one, giving the same three possible ranks.

Filter the pair \((\Delta L(x),\Delta C)\) by vertex rank. Since all proper lower intervals have free homology concentrated in their top degree, the relative rank-filtration spectral sequence has one nonzero row. Its differential consists of the integral coatom residues. Thus, when \(C\ne\varnothing\),
\[
H_{\mathrm{middle}}(F_\bullet)
\cong
H_{R-3}(\Delta L(x),\Delta C;\mathbb Z)
\cong
\widetilde H_{R-3}(L(x);\mathbb Z)=0.
\]
When \(C=\varnothing\), the same statement holds with the augmentation retained.

This proves the repaired \(A_x\twoheadrightarrow\ker B_x\). It does not require the separate claimed proof that \(B_x\) is onto.

### Earlier inputs and their referee status

| Input | Where it is recorded | Status relevant here |
|---|---|---|
| Global support homotopy equivalence | `results_2026-12-12d.md`, lines 83–98; ANS-133 §A | Refereed internally in ANS-136 |
| Lower-interval support equivalence | Same file, lines 85–100 | Rechecked in ANS-150 and accepted in ANS-152 Part B |
| Triple exact sequence and identification of \(\operatorname{coker}\partial\) | Same file, lines 252–268; ANS-150 §B.1 | Refereed internally in ANS-152 |
| Contractibility of excluded \(B3\) endpoints | Same file, line 257 | Part of that refereed reduction |
| Previously established all-parameter Lemma 1 | Public README, line 219 and cited reports | Internally refereed paper and computer-assisted proofs; not re-refereed here |
| Rank-filtration model and flag reduction | ANS-162 §§4.1 and 6.1 | Previously **unrefereed**; the public editorial note explicitly excludes §§4–8 from ANS-167's coverage |

The last dependency means the heading of NOTES.md §2.4 should not suggest that all its inputs were already refereed. The argument above supplies the needed justification and the endpoint correction.

**Verdict on (C2): NOT CONFIRMED literally as written.** Its wedge statement, Lemma 2, and original integral Lemma 3 are **CONFIRMED for \(1\le a\le30\)**. The full claim is confirmed after explicitly correcting the augmented flag complex.

**Not checked:** numerical residue matrices in earlier reports, the rest of ANS-162 §§4–8, or any all-parameter conclusion beyond the certified range.

## 3. Falling-chain counts

### Independent counting method

The count was computed from certificate transitions, not inferred from \(\nu\).

An explicit associated CL-labelling can be chosen as follows. Label the first edge by its atom position. At a later rooted state, let the incoming label be \(L\), let \(q=|F|\), and give the \(j\)-th atom the label
\[
L+j-q-\tfrac12.
\]
The outgoing labels respect the prescribed atom order, and a turn descends exactly when its next atom belongs to \(F\).

The checked RAO axioms ensure the CL property: below any target, choose the first available atom. Its recursively first continuation is increasing because no earlier atom lies below that target. Starting with a later atom forces the recursively first continuation into the required prefix, creating a descent. Induction gives the unique increasing, lexicographically first chain in every rooted interval.

Accordingly, the verifier counts falling continuations using only choices in \(F\), with no restriction on the first edge. Memoization preserves multiplicity because every possible next edge contributes separately.

As a separate calculation, it computes
\[
\mu(\hat0,x)=-\sum_{y<x}\mu(\hat0,y),
\qquad \mu(\hat0,\hat0)=1,
\]
from the independently constructed order. Finally it compares with `data/nu_table.csv`, using colour symmetry where the table stores the reversed pair.

### Results

**NUMERICAL, exact:** every row below passed the RAO verification and both count comparisons.

| \(a\) | Poset elements | Certificate states | Falling chains \(=|\nu(a,3)|\) |
|---:|---:|---:|---:|
| 1 | 6 | 6 | 1 |
| 2 | 13 | 15 | 2 |
| 3 | 24 | 33 | 3 |
| 4 | 38 | 61 | 5 |
| 5 | 56 | 101 | 8 |
| 6 | 79 | 157 | 13 |
| 7 | 106 | 232 | 20 |
| 8 | 139 | 330 | 29 |
| 9 | 177 | 448 | 42 |
| 10 | 221 | 600 | 60 |
| 11 | 271 | 793 | 85 |
| 12 | 328 | 1,032 | 125 |
| 13 | 391 | 1,300 | 181 |
| 14 | 462 | 1,637 | 258 |
| 15 | 540 | 1,985 | 380 |
| 16 | 626 | 2,439 | 552 |
| 17 | 720 | 2,884 | 792 |
| 18 | 823 | 3,410 | 1,179 |
| 19 | 934 | 3,999 | 1,727 |
| 20 | 1,055 | 4,633 | 2,492 |
| 21 | 1,185 | 5,285 | 3,726 |
| 22 | 1,325 | 6,109 | 5,476 |
| 23 | 1,475 | 6,874 | 7,924 |
| 24 | 1,636 | 7,749 | 11,882 |
| 25 | 1,807 | 8,745 | 17,499 |
| 26 | 1,990 | 9,746 | 25,358 |
| 27 | 2,184 | 10,771 | 38,067 |
| 28 | 2,390 | 12,058 | 56,107 |
| 29 | 2,608 | 13,213 | 81,354 |
| 30 | 2,839 | 14,508 | 122,193 |

In every row,
\[
\mu_{S_{a,3}}(\hat0,U(a))
=\nu(a,3)
=(-1)^a\,\#\{\text{falling chains}\}.
\]

For \(1\le a\le5\), `check_small.py` additionally enumerated labelled chain segments and checked the unique-increasing-chain and lexicographic conditions for **1,870 rooted-state/target intervals**. Directly enumerated falling-chain counts were \(1,2,3,5,8\).

**Verdict on (C3): CONFIRMED for every \(1\le a\le30\).**

**Not checked:** the stronger assertion in NOTES.md line 97 comparing falling-chain counts at every lower endpoint with separately computed homology ranks through \(a=14\).

## 4. The claimed negative result for the dual

**PLAUSIBLE, NOT VERIFIED:** the assertion in NOTES.md line 136 that \((S_{8,3})^*\) has no RAO does not contradict the verified RAO for \(S_{8,3}\). CL-shellability is not self-dual; published examples include a poset whose dual is CL-shellable while the poset itself is not. [*The Poset of Proper Divisibility*](https://epubs.siam.org/doi/abs/10.1137/15M1049142) Reversing a poset preserves its order complex, hence its ordinary shellability and homotopy type, but need not preserve the additional rooted ordering structure. I did not inspect or rerun either negative search. There is also a wording error in NOTES.md line 20: “the dual … has no recursive coatom ordering” would contradict (C1). The intended statement, correctly expressed at line 136, is that the **dual has no recursive atom ordering**, equivalently that the original has no recursive coatom ordering.

## 5. Reproducibility and limitations

The completed commands were:

```sh
nice -n 15 python3 independent_rao.py --max-a 14 --output verification_1_14.json > verification_1_14.log
nice -n 15 python3 independent_rao.py --min-a 15 --max-a 30 --output verification_15_30.json > verification_15_30.log
nice -n 15 python3 check_small.py > small_checks.json
```

The environment rejected the `nice` priority adjustment with `Operation not permitted`, but still executed each command. **The requested priority was therefore not achieved.** No privilege escalation or alternative priority mechanism was used. The main runs completed in approximately 0.39 seconds and 16.66 seconds, respectively; the larger run reported approximately 180 MB peak resident memory. No Lean process was run.

The initial verifier run encountered a Python 3.9 compatibility error involving `int.bit_count`; this was corrected before the successful complete runs. Both result files identify the same final verifier source hash.

Retrieval of the original 1983 AMS PDF failed. The RAO definition and equivalence were checked against Wachs's exposition, and the interval and integral topological consequences against the accessible Björner–Wachs 1996 paper.

The trust base remains the written arguments, the independent Python programs, their execution environment, the cited shellability theorems, and the identified project support-equivalence and exact-sequence results. No claim for \(a>30\), no novelty claim, and no independently certified dual nonexistence result is made.