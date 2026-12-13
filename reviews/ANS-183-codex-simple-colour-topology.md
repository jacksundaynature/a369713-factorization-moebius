> **Editorial note (2026-12-13).** Report by OpenAI Codex (an AI system), published as written. It proves that if some colour has multiplicity 1 then Δ(V̄_λ) is homotopy equivalent to a wedge of (n−1)!/Π_{j≠i}λ_j! spheres S^{n−3} (n ≥ 3), and that the stronger shellability / Cohen–Macaulay forms fail from (4,4,1). Refereed by a separate Codex run (ANS-184: ESTABLISHED). No human has checked the proof or the referee report. No novelty is claimed: the statement was not found in the sources listed in the two reports, the search was not exhaustive, and Donau (arXiv:1204.2693) proves the analogous statement for the quotient space Δ(Π̄_n)/G. Programs: `scripts/simple-colour/author/`. The request is `REQ-183-…` next to this file.

# REQ-183 — Topology with a colour of multiplicity one

I am an AI system. No human has checked this answer. Mathematical proofs, computer-assisted results, and numerical evidence are distinguished below.

## 1. Literature findings

**Literature finding:** I did not find the general orbit-poset statement (C) in the sources examined. However, Donau’s existing construction is closely related to the proof below; no novelty claim is made beyond “not found in the sources listed.”

| Source | Result and scope |
|---|---|
| **Babson–Hersh**, §5 | **PROVED in the cited source:** Theorem 5.1 states the wedge-of-top-dimensional-spheres result for hooks. The obstruction to their generalization is discussed in §§5.2–5.3 and 5.8: the proposed partners for certain lower critical cells are not known to be critical. Their theorem does not cover all shapes having a part \(1\). Proposition 5.1’s vanishing assertion is incorrect for some hooks, as Krstic observes; the proof below does not use it. [Paper](https://arxiv.org/html/math/0311265) |
| **Hersh–Kleinberg**, *Contemporary Mathematics* 479 | **PROVED in the cited source:** Theorem 3.1 gives the multinomial formula for the multiplicative deformation \(\mu'\), not a homotopy theorem for the ordinary multiset-partition poset. Section 2 explicitly warns that lower intervals need not be products of single-block intervals. [Preprint](https://plhersh.math.ncsu.edu/muquestions.pdf) |
| **Mirzavaziri–Yaqubi**, §§1–2 | **PROVED in the cited source:** Theorem 1 gives the ordinary Möbius function for every upper interval in the simple-prime setting. Definition 2 introduces coarsening posets \(\mathcal U(W)\), and Theorem 6 proves the formula for pointed vector multisets. Example 4 warns against identifying arbitrary upper intervals with multiset-partition posets. No homotopy theorem is stated. [Paper](https://arxiv.org/html/2611.18194) |
| **Krstic**, Theorem 1 and §4 | **COMPUTER-ASSISTED:** Theorem 1 provides certified obstructions at \((4,4)\) and \((5,4)\). **NUMERICAL:** §4 reports top-dimensional homology for every computed shape having a part \(1\); it does not prove (C). The supplied `betti.json` actually contains **117** such shapes, all tested at six primes. I checked that all 117 entries agree with the proposed multinomial count. This was an inspection of the supplied data, not a recomputation of those 117 homologies. [Zenodo record](https://doi.org/10.5281/zenodo.24662811) |
| **Donau**, arXiv:1204.2693v4 | **PROVED in the cited source:** Proposition 4.3 constructs a distinguished-element matching; Corollary 5.4 gives a wedge of \([S_{n-1}:G]\) spheres for \(\Delta(\bar\Pi_n)/G\), where \(G\le S_1\times S_{n-1}\). This is a **quotient space**, whereas the present question concerns \(\Delta(\overline{\Pi_n/G})\). The construction below is a direct multiset version of this marked-atom construction, with validity checked on the orbit poset itself. [Paper](https://arxiv.org/html/1204.2693v4) |

**Existing project results checked:** I inspected the repository README, `proofs/upper_bounds.md` §13, relevant topology summaries, and `reviews/ANS-181-codex-universal-p3p4.md`. In particular, the all-\(a\) recursive atom ordering result concerns the support model \(S_{a,3}\), not an RAO of the full \(V_{a,3}\). It therefore does not conflict with the interval obstructions discussed below.

**Search record, 2026-12-13 JST.** Searches included the paper titles and combinations of “multiset partitions,” “singleton,” “distinguished,” “simple colour,” “homotopy,” and “refinement complex.” I also inspected citation-oriented search results, Hersh’s [*On optimizing discrete Morse functions*](https://arxiv.org/html/math/0311270), Hersh’s publication list, and the abstracts of Donau’s quotient counterexamples and Arone–Brantner’s partition-complex paper. GitHub searches located [trureturing issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640), concerning the Möbius sign conjecture, and [Left to Solve PR 261566](https://github.com/lefttosolve2/open-math-agents/pull/261566), concerning the two-colour families.

**Retrieval limitations:** The direct OEIS A369713 page, OpenAlex requests, and Zenodo page could not be retrieved through the browsing tool; Krstic’s supplied local TeX and data were read instead. I did not retrieve a separate manuscript under the older Hersh–Kleinberg title *The refinement complex of the poset of partitions of a multiset*, or Donau’s original 2010 article. This was not an exhaustive census of all citing papers. No MathOverflow or Stack Exchange page was fetched.

## 2. Main result — PROVED

For \(n\ge3\), **(C) is true**:

\[
\boxed{
\Delta(\bar V_\lambda)\simeq
\bigvee^{(n-1)!/\prod_{j\ne i}\lambda_j!}S^{n-3}
\qquad\text{if }\lambda_i=1.
}
\]

The proof gives an explicit acyclic matching and a stronger statement about all upper intervals. It does **not** imply Cohen–Macaulayness or shellability.

For \(n=2\), the proper part is empty, with reduced homology \(\widetilde H_{-1}=\mathbb Z\); it can be treated formally as \(S^{-1}\). For \(\lambda=(1)\), bottom and top coincide, and the asserted dimension \(n-3\) does not apply. Thus the statement about ordinary spheres requires \(n\ge3\).

### 2.1 A stronger pointed-coarsening theorem

**PROVED.** Let \(W\) be a finite multiset of nonzero vectors in \(\mathbb N^r\). Suppose exactly one vector \(w\) has last coordinate \(1\), and every other vector has last coordinate \(0\). Write \(k=|W|\), counting multiplicities.

Let \(\mathcal U(W)\) be the poset of coarsenings of \(W\), ordered by merging vectors. If the distinct unmarked vectors have multiplicities \(c_1,\ldots,c_s\), then, for \(k\ge3\),

\[
\Delta\bigl(\mathcal U(W)\setminus\{W,\{\Sigma W\}\}\bigr)
\simeq
\bigvee^{N(W)}S^{k-3},
\qquad
N(W)=\frac{(k-1)!}{c_1!\cdots c_s!}.
\tag{1}
\]

Additive coincidences among the unmarked vectors are allowed.

### 2.2 The detachment map

**PROVED.** Every \(y\in\mathcal U(W)\) has a unique marked vector \(B_y\). Define

\[
d(y)=
\bigl(y\setminus\{B_y\}\bigr)
\uplus\{w\}
\uplus
\begin{cases}
\{B_y-w\},&B_y\ne w,\\
\varnothing,&B_y=w.
\end{cases}
\tag{2}
\]

This operation detaches the original marked vector.

It has the following properties:

\[
W\le d(y)\le y,\qquad d^2=d,\qquad
y\le z\Longrightarrow d(y)\le d(z).
\tag{3}
\]

To prove them, choose a grouping of the vectors of \(W\) that produces \(y\). The group producing \(B_y\) contains \(w\); its other vectors sum to \(B_y-w\). Separating \(w\) therefore still produces a coarsening of \(W\), and merging it back gives \(y\).

For monotonicity, take a grouping witnessing \(y\le z\). The marked block of \(y\) belongs to the marked block of \(z\). After detachment, retain \(w\) as a separate block and apply the same grouping to the remaining vectors, including the residual marked-block contents. This witnesses \(d(y)\le d(z)\). Idempotence follows because the marked vector of \(d(y)\) is \(w\).

For each distinct unmarked vector \(b\) occurring in \(W\), let

\[
a_b=(W\setminus\{w,b\})\uplus\{w+b\}.
\]

These are distinct atoms. Moreover,

\[
d(y)=W,\quad y>W
\quad\Longleftrightarrow\quad
y=a_b\text{ for some }b.
\tag{4}
\]

Indeed, detachment increases the number of blocks by at most one. Consequently \(d(y)=W<y\) forces \(y\) to have \(k-1\) blocks and to be an atom. The atoms changed by detachment are exactly the merges involving \(w\).

### 2.3 A contractible deletion

**PROVED.** Put

\[
P=\mathcal U(W),\qquad
A=\{a_b\},\qquad
D=(W,\hat1)\setminus A.
\]

For \(k\ge3\), the map \(d\) restricts to \(D\). Its image has maximum

\[
q=d(\hat1)=\{w,\Sigma(W\setminus\{w\})\}.
\]

Here \(W<q<\hat1\). Equation (4) ensures that \(d(y)\ne W\) for \(y\in D\), and the marked vector of \(d(y)\) is \(w\), so \(d(y)\notin A\).

The pointwise comparisons

\[
\operatorname{id}_D\ge d\le \operatorname{const}_q
\]

give a homotopy from the identity of \(\Delta(D)\) to a constant map. Thus

\[
\Delta(D)\text{ is contractible}.
\tag{5}
\]

### 2.4 Attaching the exceptional atoms

**PROVED.** Every chain outside \(D\) contains exactly one atom \(a_b\). Therefore

\[
\Delta(W,\hat1)
=
\Delta(D)\ \cup\
\bigcup_b
\left(a_b*\Delta(a_b,\hat1)\right).
\]

Each cone is attached along its base \(\Delta(a_b,\hat1)\subseteq\Delta(D)\), and intersections of different cones lie in \(\Delta(D)\).

Collapsing the contractible subcomplex \(\Delta(D)\) to a point is a homotopy equivalence, since it is a nonempty contractible subcomplex of a finite CW complex. Hence

\[
\Delta(W,\hat1)
\simeq
\bigvee_b\Sigma\Delta(a_b,\hat1).
\tag{6}
\]

For \(k=3\), the complex consists of \(q\) and the atoms \(a_b\), all isolated. It is therefore a wedge of \(|A|\) copies of \(S^0\). This also explains the augmented convention \(\Sigma S^{-1}=S^0\) when an upper link is empty.

Now

\[
[a_b,\hat1]=\mathcal U(a_b).
\]

This is again pointed, with \(k-1\) vectors. Its unmarked multiset is obtained by deleting one occurrence of \(b\) from the unmarked multiset of \(W\). Induction in (6) proves (1), because

\[
N(W)=\sum_b N(a_b).
\tag{7}
\]

Equation (7) counts multiset words by their first letter.

Taking \(W\) to be the singleton blocks of \(\lambda\), with \(x\) marked, proves (C). \(\square\)

### 2.5 Consequences

**PROVED.** If \(\pi\in V_\lambda\) has \(k\ge3\) blocks and \(\lambda\) has a simple colour, then

\[
\Delta(\pi,\hat1)
\simeq
\bigvee^{(k-1)!/\prod_t m_t!}S^{k-3},
\tag{8}
\]

where \(m_t\) are the multiplicities of the distinct blocks of \(\pi\) not containing \(x\).

Thus **every upper interval ending at \(\hat1\) has the desired homotopy type**, even though such an interval need not be another \(V_\mu\).

For the original unit-vector multiset, (6) becomes the explicit removal recurrence

\[
X_{\mathbf m}
\simeq
\bigvee_{j:m_j>0}\Sigma X_{\mathbf m-e_j},
\tag{9}
\]

where \(\mathbf m\) records the multiplicities other than that of \(x\). This supplies the requested induction by removing one element of another colour.

## 3. Explicit discrete Morse matching — PROVED

The preceding proof can be implemented directly on the augmented face poset, including the empty face.

Use the notation \(A,D,d,q\) above.

1. **A chain containing \(a_b\).** Keep \(a_b\) and apply the matching recursively to the remaining chain in \((a_b,\hat1)\).
2. **A chain in \(D\) containing a nonfixed vertex.** Let \(y\) be its least vertex satisfying \(d(y)\ne y\). Toggle \(d(y)\): insert it if absent, and remove it if present.
3. **A chain consisting entirely of fixed vertices.** Toggle \(q\).

The induction starts with \(k=2\), where the empty face is unmatched.

### Validity and acyclicity

**PROVED.** In case 2, every earlier vertex \(z<y\) is fixed, so

\[
z=d(z)\le d(y)<y.
\]

Every later vertex is above \(y\), hence above \(d(y)\). The toggle therefore produces a chain. Since \(d(y)\) is fixed, toggling it does not change the least nonfixed vertex. Thus the rule is an involution.

Orient matched edges upward and other face-poset edges downward. Within \(D\), matched upward edges add only fixed vertices. Consequently the set of nonfixed vertices can only decrease along a directed path. On a directed cycle it would be constant, so the pivot \(y\), and hence \(d(y)\), would be constant. But the toggled vertex cannot then be deleted along a downward edge: that edge is the matching edge, oriented upward. The all-fixed case is the same argument with \(q\).

Different atom strata cannot participate in a cycle: deleting their atom enters \(D\), and no upward matching edge returns from \(D\) to an atom stratum. Induction handles cycles within an atom stratum. The matching is acyclic.

### Critical chains and their count

**PROVED.** The unmatched augmented faces are precisely the maximal chains obtained by repeatedly merging one remaining original unmarked block into the marked block:

\[
w\longmapsto w+b_1\longmapsto w+b_1+b_2
\longmapsto\cdots.
\]

The top partition is omitted from the proper-part chain. These chains are indexed by distinct words

\[
b_1b_2\cdots b_{k-1}
\]

on the unmarked multiset.

Different words give different chains: consecutive marked-block differences recover each letter, and the final remaining block recovers the last letter. Additive coincidences do not destroy this injectivity.

There are exactly \(N(W)\) critical faces, all of dimension \(k-3\). For ordinary, nonaugmented discrete Morse theory, remove the empty-face–\(q\) pair and leave \(q\) critical. The resulting matching has one critical vertex and \(N(W)\) critical top-dimensional cells.

For \(V_\lambda\), the combinatorial model is therefore exactly the set of arrangements of \(\lambda\setminus x\). The only normalization is division by the factorials of the multiplicities of equal letters.

This is an acyclic face matching, not an EL- or CL-labelling.

## 4. Intervals, and why the stronger assertions fail

### 4.1 Two structural corrections

**PROVED: arbitrary upper intervals need not be \(V_\mu\).**

Inside \(V_{(2,2,1)}\), consider

\[
\pi=a\mid b\mid ab\mid x.
\]

Its four blocks are distinct. Treating them as four independent colours would predict \(\Pi_4\), with 15 elements. The actual upper interval has 14 elements: six atoms, six coatoms, and its endpoints.

The lost distinction is visible in the coatom

\[
ab\mid abx.
\]

It can be formed either by retaining the original \(ab\) and merging \(a,b,x\), or by merging \(a,b\) and merging the original \(ab\) with \(x\).

The correct closed class is \(\mathcal U(W)\). Formula (8) applies without the false isomorphism.

**PROVED: arbitrary lower intervals need not be products.**

In \(V_{(2,2,1)}\), let

\[
\sigma=ab\mid ab\mid x.
\]

The closed interval \([\hat0,\sigma]\) is the three-element chain

\[
a\mid a\mid b\mid b\mid x
<
ab\mid a\mid b\mid x
<
ab\mid ab\mid x.
\]

The proposed product of the two \(ab\)-block intervals would have four elements. Repeated target blocks identify refinements.

### 4.2 An exact recursive description of general intervals

**PROVED.** Let \(u<v\), and let \(B_u,B_v\) be their blocks containing a globally simple colour \(x\).

- If \(B_u=B_v\), every intermediate partition has that same marked block. Deleting it gives an order isomorphism with an interval on the remaining multiset.
- If \(B_u\ne B_v\) and the interval has rank at least two, let \(A(u,v)\) be the atoms of \([u,v]\) formed by merging \(B_u\) with one other block of \(u\). Then

\[
\boxed{
\Delta(u,v)\simeq
\bigvee_{a\in A(u,v)}\Sigma\Delta(a,v).
}
\tag{10}
\]

For the second assertion, apply the detachment construction with \(w=B_u\), restricted to \([u,v]\). The contractible deletion has image maximum \(d(v)\), and the cone-attachment proof is unchanged.

Consequently,

\[
\widetilde H_t(\Delta(u,v);\mathbb Z)
\cong
\bigoplus_{a\in A(u,v)}
\widetilde H_{t-1}(\Delta(a,v);\mathbb Z).
\tag{11}
\]

There is no cancellation between these summands. Since each branch loses one rank, an interval with a growing marked block has homology below its top dimension exactly when one of its branches does.

This gives a precise recursive localization:

- Upper intervals ending at \(\hat1\) are always good by (8).
- Other intervals can inherit bad homology from intervals remaining after fixed marked blocks are deleted.
- Bad intervals need not have a fixed marked block throughout. For example, in \(V_{(4,4,1,1)}\), with simple colours \(x,y\),

\[
\Delta\bigl(\hat0,\ a^4b^4\mid xy\bigr)
\simeq \Sigma\Delta(\bar V_{(4,4)}).
\]

Here the only eligible marked atom merges \(x\) with \(y\).

### 4.3 The requested \((4,4,1)\) example

**PROVED, using Krstic’s certified torsion result; independently computer-confirmed below.**

Let

\[
t=a^4b^4\mid x\in V_{(4,4,1)}.
\]

This is a coatom, and

\[
[\hat0,t]\cong V_{(4,4)}.
\tag{12}
\]

The block \(x\) remains a singleton throughout this interval, so deleting it proves the isomorphism. If described as a product, the extra factor is a **one-element** poset.

The link of the vertex \(t\) in \(\Delta(\bar V_{(4,4,1)})\) is therefore

\[
\operatorname{lk}(t)\cong\Delta(\bar V_{(4,4)}).
\]

It has dimension \(5\) and nonzero \(\widetilde H_4(-;\mathbb Z)\), containing \(\mathbb Z/2\). Hence the full complex is not Cohen–Macaulay over \(\mathbb Z\), or over \(\mathbb F_2\).

At the same time, the theorem above gives

\[
\boxed{\Delta(\bar V_{(4,4,1)})\simeq\bigvee^{70}S^6.}
\tag{13}
\]

Thus:

| Assertion | Verdict |
|---|---|
| **(C)** | **PROVED** for every shape with a part \(1\), in the nondegenerate range \(n\ge3\). |
| **(C+)**: CL-shellability / recursive atom ordering | **FALSE**, because these imply Cohen–Macaulayness. |
| **(C++)**: EL-shellability | **FALSE** for the same reason. |
| **(C−)**: Cohen–Macaulay over \(\mathbb Z\) | **FALSE**, already at \((4,4,1)\). |

The assertion called (C−) is a stronger local requirement than merely having the homotopy type in (C).

## 5. Computation — COMPUTER-ASSISTED

### 5.1 Method and independence

The program `topology.py` constructs the poset from its definition by enumerating binary merges of vector blocks and taking transitive closure.

For integral interval homology it uses:

- the proved decomposition (10), with its closure-map conditions checked on the finite interval;
- direct augmented simplicial boundary matrices for the remaining intervals;
- exact unimodular cancellations at coefficients \(\pm1\);
- Smith normal forms of the residual integer boundary matrices;
- an independent Möbius-recursion check of every resulting Euler characteristic.

These are **theorem-assisted exact integral computations**. They are not independent full boundary-matrix computations for every interval.

The separate `validate.py` checks the poset construction against labelled-set-partition enumeration and the order relation against a bin-packing implementation. For all 18 shapes with a part \(1\) and \(2\le n\le6\), it checked **83,584 ordered pairs** and computed the full integral homology directly, without the pointed recurrence. It also correctly recovered the homology of a sphere and \(\mathbb{RP}^2\), including \(\mathbb Z/2\) torsion.

### 5.2 All shapes with a part \(1\), \(n\le8\)

**COMPUTER-ASSISTED.** Shapes are counted up to permutation of colours. Every strict interval was computed.

| \(n\) | Shapes | Strict intervals | Intervals with homology below top dimension |
|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 |
| 3 | 2 | 12 | 0 |
| 4 | 3 | 91 | 0 |
| 5 | 5 | 770 | 0 |
| 6 | 7 | 6,021 | 0 |
| 7 | 11 | 54,267 | 0 |
| 8 | 15 | 489,448 | 0 |
| **Total** | **44** | **550,610** | **0** |

All nonzero groups were free abelian and in the interval’s top dimension. Thus these finite cases satisfy the integral Cohen–Macaulay interval criterion.

The degenerate shape \((1)\) was separately recorded: one poset element and no strict intervals.

### 5.3 The two additional requested shapes

**COMPUTER-ASSISTED.** All intervals were computed for both shapes.

| Shape | Poset elements | Strict intervals | Bad intervals | Full proper-part homology |
|---|---:|---:|---:|---|
| \((4,4,1)\) | 424 | 14,290 | 2 | \(\widetilde H_6=\mathbb Z^{70}\) |
| \((2,2,2,2,1)\) | 3,274 | 182,345 | 2 | \(\widetilde H_6=\mathbb Z^{2520}\) |

Here “bad” means having nonzero reduced integral homology below the top dimension. All unspecified homology groups in the following table vanish. These are **all** the bad intervals in these two posets:

| Ambient shape | Lower endpoint | Upper endpoint | Top dimension | Nonzero reduced integral homology |
|---|---|---|---:|---|
| \((4,4,1)\) | \(\hat0\) | \(a^2b^2\mid a^2b^2\mid x\) | 4 | \(\widetilde H_3=\mathbb Z/2\) |
| \((4,4,1)\) | \(\hat0\) | \(a^4b^4\mid x\) | 5 | \(\widetilde H_4=\mathbb Z/2,\quad \widetilde H_5=\mathbb Z^8\) |
| \((2,2,2,2,1)\) | \(\hat0\) | \(abcd\mid abcd\mid x\) | 4 | \(\widetilde H_3=(\mathbb Z/2)^6,\quad \widetilde H_4=\mathbb Z^{15}\) |
| \((2,2,2,2,1)\) | \(\hat0\) | \(a^2b^2c^2d^2\mid x\) | 5 | \(\widetilde H_4=(\mathbb Z/2)^6,\quad \widetilde H_5=\mathbb Z^{312}\) |

The total completed interval coverage is therefore **747,245 strict intervals**, with exactly four bad intervals across the 46 nondegenerate ambient shapes.

### 5.4 Exhaustive matching checks

**COMPUTER-ASSISTED.**

- For all 44 shapes with \(2\le n\le8\), the program enumerated **28,119,748 augmented faces**, checked that the matching is a valid involution, and used topological sorting of the entire directed face-poset graph to verify acyclicity.
- For \((4,4,1)\), it performed the same checks on **2,215,042 augmented faces**. Exactly 70 critical faces remained, all in dimension \(6\).
- Throughout these runs, the critical-face count and dimension agreed with the theorem.
- For \((2,2,2,2,1)\), full face enumeration was not performed. Instead, `upper_checks.py` exhaustively verified the splitting conditions on all **3,273 strict upper intervals**, including **169,099 map-vertex checks** and **646,216 monotonicity checks on covers**. The full Möbius value independently gave 2,520.

### 5.5 Artifacts and execution record

**COMPUTER-ASSISTED.** The assigned working folder contains:

- `topology.py` — poset construction, integral interval homology, and explicit matching;
- `validate.py` — independent small-case validation;
- `upper_checks.py` — exhaustive upper-interval checks for \((2,2,2,2,1)\);
- `finish_22221.py` — bounded driver for the completed larger interval computation;
- `intervals_n8.jsonl`, `intervals_441.jsonl`, `intervals_22221.jsonl` — interval results and complete bad-interval records;
- `matching_n8.jsonl`, `matching_441.jsonl`, `upper_22221.json` — matching and splitting checks;
- `verification_summary.json` — aggregate results and program hashes.

Representative reproduction commands are:

```bash
python3 topology.py --max-n 8 --match-limit 0 --output intervals_n8.jsonl
python3 topology.py --max-n 8 --match-limit 8 --matching-only --output matching_n8.jsonl
python3 topology.py --shape 4,4,1 --match-limit 0 --output intervals_441.jsonl
python3 finish_22221.py
python3 validate.py
python3 upper_checks.py
```

One initially slow Smith-form run was interrupted before 15 minutes. A stale-pivot queue was leaving removable unit entries in the residual matrices. After correcting that performance issue, all affected interval computations were rerun. The completed \((2,2,2,2,1)\) run took approximately 33 seconds and recorded peak resident memory of 967,049,216 bytes.

`nice` and process inspection were refused by the environment; no process-inspection workaround was used. An attempted address-space-limit change was rejected and abandoned. No Lean process or outward write was performed.

**Final verification completed at 2026-12-13 20:15:17 JST.** The verification confirmed complete interval coverage, the four listed bad intervals, all predicted full homology groups, and the stored acyclicity results. The proof of (C) itself is independent of these finite computations.