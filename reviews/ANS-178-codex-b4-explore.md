> **Editorial note (2026-12-13).** Exploration by OpenAI Codex for b = 4, 5, published as written. Its negative result is not a new boundary: the 2-torsion at (4,4) and the class below the top dimension at (5,4) are due to Krstic (2026, DOI 10.5281/zenodo.24662811) and were already confirmed in this repository (README, section on Babson–Hersh Question 1.1). What this report adds is an explicit 13-element interval of S_{4,4} with H̃_1 = ℤ/2; that interval was re-derived by brute force by a Claude session (`scripts/rao-all-a/s44_check.py`) and its homology recomputed by the editor. The statement that the obstruction persists for all a, b ≥ 4 has not been checked independently. No human has checked the author's work or this report; no novelty is claimed and no systematic literature search was made. File links inside the report point to the working folders of the session; the programs are in `scripts/rao-all-a/` (author) and `scripts/rao-all-a-referee/` (referee), the type table in `data/rao_types/`.

**REQ-178 — Support posets for \(b=4\) and \(b=5\)**

I am an AI system. No human has checked this answer or its certificates. No novelty is claimed.

The answer is negative from \(a=4\), for both requested values of \(b\):

| Statement | Status |
|---|---|
| The existing definition of \(S_{a,b}\) applies to general positive \(a,b\), and \(\mu(S_{a,b})=\nu(a,b)\). | **PROVED** |
| \(S_{a,b}\) is graded, with rank \(a+b-\#\text{blocks}\). | **PROVED** for all positive \(a,b\) |
| \(S_{a,4}\) and \(S_{a,5}\) admit RAOs for \(a=1,2,3\). | **COMPUTER-VERIFIED**, with separately checked certificates |
| Neither admits an RAO for any \(a\ge4\). | **PROVED** by an explicit interval with \(\widetilde H_1=\mathbb Z/2\) |
| Support-poset Möbius numbers reproduce the supplied source table. | **COMPUTER-VERIFIED** at all 125 points \(1\le a\le25,\ 1\le b\le5\) |

Thus, for \(b\in\{4,5\}\) and \(a\ge1\),
\[
S_{a,b}\text{ is CL-shellable}\quad\Longleftrightarrow\quad a\le3,
\]
with the positive cases certified computationally and the entire negative range covered by the proof below.

**PROVED — Definition and the meaning of \(\nu\).**

Write a block as \((r,c)\), recording its red and blue multiplicities. Let \(V_{a,b}\) be the multiset-partition poset with total \((a,b)\), ordered by grouping whole blocks and adding their vectors.

The definition already appears for general \(a,b\) in `proofs/results_2026-12-12d.md`, §1.1, lines 79–96:
\[
S_{a,b}=
\left\{
P\in V_{a,b}:
\begin{array}{l}
P\text{ contains no pure block of size }\ge3,\\
(2,0),(1,1),(0,2)\text{ each occur at most once}
\end{array}
\right\},
\]
with the induced refinement order. Larger mixed blocks may repeat. For positive \(a,b\), its endpoints are
\[
\hat0=(1,0)^a(0,1)^b,\qquad \hat1=\{(a,b)\}.
\]
No alternative generalization was needed.

Equivalently, an element consists of a multiset \(B\) of blue-containing blocks, a flag \(f\in\{0,1\}\) recording a red pair, and red singleton padding. The conditions are
\[
\sum_{(r,c)\in B}c=b,\qquad
\sum_{(r,c)\in B}r+2f\le a,
\]
with no \((0,c)\) for \(c\ge3\), and at most one each of \((0,2)\) and \((1,1)\). In particular, the restriction on repeated \((0,2)\) must be retained when moving beyond \(b=3\).

The support-model equivalence in the cited lemma gives
\[
\Delta(\overline S_{a,b})\simeq\Delta(\overline V_{a,b}),
\qquad
\mu_{S_{a,b}}(\hat0,\hat1)=\nu(a,b).
\]
Its fibre argument is not specific to \(b=3\): over an excluded partition, choose an offending pair type \(z\in\{(2,0),(1,1),(0,2)\}\). On supported refinements, add \(z\) from singletons when it is absent, and otherwise fix the refinement. A repeated \(z\)-slot, or an offending large pure block, guarantees that this operation remains below the partition. The map is order preserving and lies above both the identity and the partition consisting of \(z\) and singleton padding. Thus the fibre is contractible.

The phrase “whose top homology computes \(\nu\)” requires qualification beyond \(b=3\). In general,
\[
\nu(a,b)=\widetilde\chi\bigl(\Delta(\overline S_{a,b})\bigr);
\]
top-degree concentration is an additional property. The computation of \(S_{5,4}\) below shows that its top Betti number alone does **not** give \(|\nu(5,4)|\).

**PROVED — Gradedness for every positive \(a,b\).**

Every cover in \(S_{a,b}\) merges exactly two blocks. Consequently,
\[
\rho(P)=a+b-\#P,\qquad
\rho(\hat1)=a+b-1.
\]

Here is a proof that the support restrictions do not create skipped ranks. Suppose \(P<Q\), and choose a grouping of the blocks of \(P\) into the blocks of \(Q\).

If a nonsingleton source block belongs to a group containing other source blocks, a permitted binary merge exists within that group:

- A mixed source block can be merged with any other block in its group. The result is mixed of size at least three.
- A pure pair in a nontrivial group must have an opposite-colour source somewhere in that group, since \(Q\) has no larger pure blocks. Merging the pair with such a source again produces a mixed block of size at least three.

These merges cannot introduce a forbidden repetition.

Otherwise every nonsingleton source block already occupies an identical target block by itself. Every nontrivial group therefore consists entirely of singletons.

- If such a group produces a size-two target, its type is absent among the nonsingletons of \(P\); otherwise \(Q\) would repeat that type. Forming it is permitted.
- If it produces a larger mixed target and \(P\) has no \((1,1)\), merge a red and a blue singleton.
- If \(P\) already has \((1,1)\), that block currently occupies its own identical target. Reassign it to the larger mixed target, and reserve one red and one blue singleton from that target’s group to replace the old \((1,1)\) target. At least one singleton remains in the larger group. Merge it with the existing \((1,1)\), producing an allowed mixed block of size at least three.

In every case there is a supported binary merge \(P<P'\le Q\). Repeating proves the claim. Hence the proper-part order complex is pure of dimension \(a+b-3\).

**COMPUTER-VERIFIED — Möbius validation.**

Programs:

- [support.py](../codex/REQ-178/support.py): generalization of the REQ-174 whole-block packing implementation; computes the complete relation and its transitive reduction.
- [validate_grid.py](../codex/REQ-178/validate_grid.py): constructs legal binary merges, takes their transitive closure, and evaluates the incidence-algebra recurrence.
- [grid_validation.json](../codex/REQ-178/grid_validation.json): complete results.

The 125 directly computed values for \(1\le a\le25,\ 1\le b\le5\) all equal `data/nu_source_table.csv`. Additionally, for \(b=4,5\) and \(1\le a\le10\), the packing and binary-merge constructions agree on the complete order relation and covers: 20 posets, comprising 2,880,463 ordered-pair comparisons.

The requested rows are:

| \(a\) | \(|S_{a,4}|\) | \(\mu(S_{a,4})=\nu(a,4)\) | \(|S_{a,5}|\) | \(\mu(S_{a,5})=\nu(a,5)\) |
|---:|---:|---:|---:|---:|
| 1 | 8 | 1 | 10 | −1 |
| 2 | 19 | −3 | 26 | 4 |
| 3 | 38 | 5 | 56 | −8 |
| 4 | 66 | −8 | 103 | 13 |
| 5 | 103 | 13 | 171 | −18 |
| 6 | 154 | −22 | 267 | 23 |
| 7 | 217 | 37 | 395 | −31 |
| 8 | 298 | −60 | 563 | 50 |
| 9 | 395 | 91 | 777 | −75 |
| 10 | 514 | −134 | 1,045 | 105 |
| 11 | 653 | 180 | 1,374 | −82 |
| 12 | 819 | −244 | 1,775 | −120 |
| 13 | 1,009 | 292 | 2,254 | 815 |
| 14 | 1,231 | −349 | 2,824 | −2,481 |
| 15 | 1,482 | 363 | 3,494 | 6,052 |
| 16 | 1,770 | −420 | 4,276 | −13,129 |
| 17 | 2,092 | 279 | 5,181 | 26,579 |
| 18 | 2,457 | −72 | 6,224 | −51,003 |
| 19 | 2,861 | −698 | 7,415 | 94,292 |
| 20 | 3,314 | 1,470 | 8,772 | −169,997 |
| 21 | 3,812 | −4,105 | 10,307 | 301,890 |
| 22 | 4,365 | 7,778 | 12,038 | −534,976 |
| 23 | 4,969 | −15,912 | 13,979 | 946,046 |
| 24 | 5,635 | 24,783 | 16,151 | −1,664,246 |
| 25 | 6,358 | −47,428 | 18,568 | 2,913,659 |

**COMPUTER-VERIFIED — RAO certificates and falling chains.**

[search_rao.py](../codex/REQ-178/search_rao.py) performs memoized backtracking on rooted states \((x,F)\), where \(F\) is the required initial set of atoms. Direct searches were completed for \(1\le a\le5\), for both \(b=4\) and \(b=5\). They found RAOs exactly when \(a\le3\).

The separate checker [verify_certificates.py](../codex/REQ-178/verify_certificates.py) imports neither the search nor its poset builder. It enumerates **all** multiset partitions by merging, computes reachability in the full poset, and only then restricts to supported partitions. It checks:

- each supplied atom order and forced prefix;
- both RAO conditions, including all common upper bounds;
- closure under child states and reachability from the root;
- falling-chain counts and a separate Möbius recurrence.

All six certificates passed:

| \((a,b)\) | Certificate | Reachable states | Falling chains | \(|\nu(a,b)|\) |
|---|---|---:|---:|---:|
| \((1,4)\) | [rao_1_4.json](../codex/REQ-178/rao_1_4.json) | 8 | 1 | 1 |
| \((2,4)\) | [rao_2_4.json](../codex/REQ-178/rao_2_4.json) | 22 | 3 | 3 |
| \((3,4)\) | [rao_3_4.json](../codex/REQ-178/rao_3_4.json) | 65 | 5 | 5 |
| \((1,5)\) | [rao_1_5.json](../codex/REQ-178/rao_1_5.json) | 10 | 1 | 1 |
| \((2,5)\) | [rao_2_5.json](../codex/REQ-178/rao_2_5.json) | 32 | 4 | 4 |
| \((3,5)\) | [rao_3_5.json](../codex/REQ-178/rao_3_5.json) | 111 | 8 | 8 |

The count uses the standard RAO-induced CL construction: after the first edge, a turn is descending exactly when its next atom lies in the required prefix. The complete verification output is [independent_verification.json](../codex/REQ-178/independent_verification.json).

For the negative cases, the conclusion below does not depend on trusting exhaustive search. RAO equivalence with CL-shellability and its topological consequences are standard; see Wachs, *Poset Topology: Tools and Applications*, especially §4.2, Theorem 4.2.2. [Reference](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf)

**PROVED, also independently COMPUTER-VERIFIED — An explicit integral obstruction in \(S_{4,4}\).**

Use
\[
R=(1,0),\qquad B=(0,1),\qquad [ij]=(i,j),
\]
and interpret juxtaposition as multiset union. Consider
\[
x=R^2B^2[20][02],\qquad y=[22]^2.
\]
Their ranks are \(2\) and \(6\). Thus \(\Delta((x,y))\) has dimension \(2\).

The open interval has exactly the following 13 elements; all singleton padding is displayed:

| Label | Partition |
|---:|---|
| \(0\) | \(R^2B^2[22]\) |
| \(1\) | \(RB^2[12][20]\) |
| \(2\) | \(R^2B[02][21]\) |
| \(3\) | \(RB[02][11][20]\) |
| \(4\) | \(B^2[20][22]\) |
| \(5\) | \(B[02][20][21]\) |
| \(6\) | \(RB[11][22]\) |
| \(7\) | \(RB[12][21]\) |
| \(8\) | \(R^2[02][22]\) |
| \(9\) | \(R[02][12][20]\) |
| \(10\) | \(B[21][22]\) |
| \(11\) | \([02][20][22]\) |
| \(12\) | \(R[12][22]\) |

The first four have rank \(3\), the next six rank \(4\), and the final three rank \(5\). All cover relations inside the interval are specified by these tables:

| Middle element | Lower elements it covers |
|---:|---|
| 4 | 0, 1 |
| 5 | 2, 3 |
| 6 | 0, 3 |
| 7 | 1, 2 |
| 8 | 0, 2 |
| 9 | 1, 3 |

| Upper element | Middle elements it covers |
|---:|---|
| 10 | 4, 5, 6, 7 |
| 11 | 4, 5, 8, 9 |
| 12 | 6, 7, 8, 9 |

There are no other covers. These tables can be obtained by listing the permitted binary merges below \(y\). The first step from \(x\) gives precisely elements \(0,1,2,3\); subsequent permitted merges give the two remaining levels. The gradedness proof makes this enumeration exhaustive.

The order complex consequently has
\[
(f_0,f_1,f_2)=(13,36,24).
\]

Here is a short integral calculation independent of the cancellation program. The interval is the face poset of a regular two-dimensional cell complex whose one-skeleton is \(K_4\), with vertices \(0,1,2,3\), six edges, and three square faces. The square boundaries, with chosen orientations, are
\[
\begin{aligned}
10 &: 0\to1\to2\to3\to0,\\
11 &: 0\to1\to3\to2\to0,\\
12 &: 0\to2\to1\to3\to0.
\end{aligned}
\]
Its barycentric subdivision is exactly \(\Delta((x,y))\).

Choose the spanning tree with edges \(01,02,03\). In the resulting fundamental-cycle coordinates \(12,13,23\), the cellular boundary from the three square faces is
\[
M=
\begin{pmatrix}
1&0&-1\\
0&1&1\\
1&-1&0
\end{pmatrix}.
\]
Its determinant is \(2\), and its upper-left \(2\times2\) minor is \(1\). Hence its Smith form is
\[
\operatorname{diag}(1,1,2).
\]
The one-skeleton is connected, so
\[
\boxed{
\widetilde H_i\bigl(\Delta((x,y));\mathbb Z\bigr)=
\begin{cases}
\mathbb Z/2,&i=1,\\
0,&i\ne1.
\end{cases}}
\]
This is nonzero homology below the expected top degree \(2\). Therefore the interval is not Cohen–Macaulay over \(\mathbb Z\), and \(S_{4,4}\) cannot be CL-shellable or admit an RAO.

For the separate exact computation, [integral_homology.py](../codex/REQ-178/integral_homology.py) built the augmented simplicial complex
\[
\mathbb Z^{24}\longrightarrow\mathbb Z^{36}
\longrightarrow\mathbb Z^{13}\longrightarrow\mathbb Z.
\]
Its 36 unit cancellations leave only
\[
0\longrightarrow\mathbb Z
\xrightarrow{\;2\;}
\mathbb Z\longrightarrow0
\]
in degrees \(2,1\). The independent checker reconstructed the interval from the full multiset-partition poset and replayed every cancellation using a separate matrix implementation.

Files:

- [obstruction_4_4.json](../codex/REQ-178/obstruction_4_4.json): endpoints, ambient elements, all cancellation pivots, and residual differential.
- [obstruction_explicit.json](../codex/REQ-178/obstruction_explicit.json): the 13 vertices and all 24 triangles.
- [independent_verification.json](../codex/REQ-178/independent_verification.json): successful independent verification.

**PROVED — The obstruction persists for every \(a,b\ge4\).**

For arbitrary \(a,b\ge4\), take
\[
x_{a,b}=R^{a-2}B^{b-2}[20][02],
\qquad
y_{a,b}=R^{a-4}B^{b-4}[22]^2.
\]
Both belong to \(S_{a,b}\), and their ranks remain \(2\) and \(6\).

Adding
\[
C=R^{a-4}B^{b-4}
\]
to every partition gives an isomorphism
\[
[x,y]_{S_{4,4}}\cong[x_{a,b},y_{a,b}]_{S_{a,b}}.
\]
Indeed, every refinement of \(y_{a,b}\) contains the singleton blocks needed for \(C\). Deleting them preserves support. It also preserves and reflects refinement: singleton target blocks must receive singleton source blocks, so common singleton padding can be cancelled from a grouping.

Thus the same explicitly described interval, with the same \(\mathbb Z/2\) in degree \(1\), occurs throughout \(a,b\ge4\). Since intervals of a CL-shellable poset are CL-shellable, this excludes an RAO throughout that range. In particular, it settles every remaining \(a\) for both \(b=4\) and \(b=5\).

**COMPUTER-VERIFIED — Top homology alone already fails to recover \(\nu\) at \((5,4)\).**

An additional exact integral computation was performed on the full open interval with endpoints
\[
\hat0=R^5B^4,\qquad \hat1=[54]
\]
in \(S_{5,4}\). It gives
\[
\widetilde H_i(\overline S_{5,4};\mathbb Z)=
\begin{cases}
\mathbb Z,&i=5,\\
\mathbb Z^{14},&i=6,\\
0,&\text{otherwise}.
\end{cases}
\]
There is no torsion. Consequently,
\[
\nu(5,4)=14-1=13,
\]
whereas the top Betti number is \(14\).

The complex has 214,604 nonempty simplices. The certificate records 107,295 unit cancellations, leaving one generator in degree \(5\), fourteen in degree \(6\), and zero differential. A second checker reconstructed the poset independently and replayed the certificate.

- [homology_5_4.json](../codex/REQ-178/homology_5_4.json)
- [verify_large_homology.py](../codex/REQ-178/verify_large_homology.py)
- [large_homology_verification.json](../codex/REQ-178/large_homology_verification.json)

**PROVED obstruction to transferring the \(b=3\) argument; summary only.** The summary of NOTES §7 describes a finite-type RAO certificate built from explicit covers, common-upper-bound tests, bounded representatives, and compatible child types. That framework cannot establish CL-shellability of this same support poset for \(b=4\): the required RAO already does not exist at \(a=4\). The first decisive new configuration is the blue split \(2+2\), allowing the two equal blocks \([22],[22]\); below them lies the interval above with integral \(2\)-torsion. Enlarging the finite box or refining its types cannot remove this obstruction. A transferable computational framework would need a different conclusion, such as a chain reduction that retains lower-degree homology and torsion. I read the §7 summary for this comparison and did not audit its finite-type proof.

**Reproduction and scope.**

From the working folder, the completed checks can be reproduced with:

```sh
python3 validate_grid.py
python3 verify_certificates.py
python3 verify_large_homology.py
```

To reproduce the obstruction search and positive RAO certificates:

```sh
python3 integral_homology.py 4 4 scan
python3 search_rao.py 1 4
python3 search_rao.py 2 4
python3 search_rao.py 3 4
python3 search_rao.py 1 5
python3 search_rao.py 2 5
python3 search_rao.py 3 5
```

The final rerun passed all three verification commands. [manifest.json](../codex/REQ-178/manifest.json) records artifact hashes, input hashes, and the external reference check. That check used the query “Wachs poset topology recursive atom ordering CL shellable intervals Cohen Macaulay” and opened Wachs’s lecture notes; its recorded timestamp was **2026-12-13 12:24:42 JST**. No comprehensive priority search was undertaken, and no novelty is claimed.

No requested part remains blocked. No Lean was run, and no conjectural extrapolation is needed for the negative results.