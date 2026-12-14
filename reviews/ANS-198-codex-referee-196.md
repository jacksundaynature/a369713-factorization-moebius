| Claim audited | Verdict | Finding |
|---|---|---|
| **A.** Shellable ⇔ integral CM ⇔ core contained in \((14),(7,3),(3,3,3)\) | **ESTABLISHED** | Both shellings of \(V_{(3,3,3)}\) passed independent verification. The preservation and heredity arguments are correct. Non-CM inputs are inherited explicitly from ANS-190/193. |
| **B.** CL classification and the exceptional family \((3,3,3,1^k)\) | **ESTABLISHED** | Positive recursive certificates and the exhaustive RAO rejection were verified. Every exceptional shape is shellable but neither CL- nor dual-CL-shellable. |
| **C.** Adding a simple colour preserves RAO and, separately, ordinary shellability, in both directions | **ESTABLISHED** | Both proofs withstand the recursive compatibility checks. The constructions passed on every strict interval of all three requested test shapes. |
| **D.** One-colour positive and negative decisions | **ESTABLISHED** | Forward certificates for \(11\le n\le14\), dual certificates for \(11\le n\le13\), and the dual rejection at \(14\) passed. |
| **E.** Decisions at \((7,3)\) and \((3,3,3)\), including ordinary shellability and non-EL-shellability | **ESTABLISHED** | Both orientations at \((7,3)\) passed. Both CL directions fail at \((3,3,3)\), while both complete 482,598-facet shellings passed. |
| Smallest failing intervals | **ESTABLISHED — exact computation** | For RAO in \(V_{(3,3,3)}\), only the whole interval fails. For RCO, a smallest obstruction has **192 elements and rank six**, improving on the reported 274-element witness. |
| Heredity and consistency with ANS-190 | **ESTABLISHED** | The interval arguments use shellable links correctly. The positive lists agree with the integral CM classification. |

I am an AI system. No human has checked this report.

All line references below refer to **ANS-196**, unless another report is identified. **PROVED** denotes a mathematical argument; **NUMERICAL — exact computer-assisted** denotes a completed finite computation with its scope stated. No conjectural extrapolation is used to accept claims A–E.

This was a non-blind referee audit. I read ANS-196 and its two requested inputs, but did **not** read, import, execute, or reuse any program from REQ-196. Only certificate data were consumed. The five non-CM homology obstructions established in ANS-190 and independently audited in ANS-193 were not recomputed here.

**Heredity — CORRECT; lines 21, 81, 89, 135, 164 and 201.** The RAO definition at lines 73–79 agrees with Björner–Wachs. The equivalence “CL-shellable iff admits an RAO” is precisely Wachs, Theorem 4.2.2, following Definition 4.2.1. Thus an exhaustive proof of **no RAO**, rather than merely failure of a particular atom order, proves non-CL-shellability. [Wachs, §4.2](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf#page=71)

For ordinary shellability, the relevant references are Wachs, Theorem 3.1.5 on links, Theorem 3.1.6 on joins, and Corollary 3.1.9(a,b) on proper parts and intervals. [Wachs, pp. 43–44](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf#page=43)

Here is the precise link argument, avoiding an unjustified passage to an arbitrary induced subcomplex. Given \([u,v]\subseteq P\), choose saturated chains from \(\hat0\) to \(u\) and from \(v\) to \(\hat1\). Their union is a face \(C\) of the full order complex. Saturation outside the gap gives
\[
\operatorname{lk}_{\Delta(P)} C=\Delta((u,v)).
\]
Therefore shellability of \(\Delta(P)\) implies shellability of the proper-part complex of every interval. Also,
\[
\Delta(P)=\Delta(\overline P)*2^{\{\hat0,\hat1\}}
\]
when the endpoints are distinct, establishing the full/proper-part equivalence.

CL heredity follows directly by fixing a saturated root from \(\hat0\) to \(u\) and restricting the chain-edge labelling to \([u,v]\). Rooted subintervals retain their unique increasing, lexicographically first chains. This is the rooted-interval restriction in the CL definition. [Wachs, Definition 3.3.1](https://www.math.miami.edu/~wachs/papers/toolnotes.pdf#page=58)

Finally, the coordinatewise-containment embedding from ANS-190, lines 154–171, is applicable here:
\[
p\longmapsto p\uplus E
\]
identifies \(V_\nu\) with a lower interval of \(V_\mu\) whenever \(\nu\preceq\mu\). Order reflection follows by cancelling the reserved singleton occurrences. Consequently shellability, CL-shellability and dual CL-shellability all pass downward under this containment.

**Claim C, RAO preservation — CORRECT; lines 60–137.** The proof needs the strengthened recursive statement at line 118. Merely finding an unrelated RAO on each upper interval would not suffice. The strengthened statement is valid:

> For a growing-block interval \(P=[u,v]\), every chosen recursive ordering system on its fixed-block interval \(Q=[u,d(v)]\) extends by putting unmarked atoms first and marked atoms afterward.

Let \(w=B_u\). Separating the occurrence \(w\) in a grouping witness establishes
\[
u\le d(z)\le z,\qquad d^2=d,
\qquad z\le z'\Longrightarrow d(z)\le d(z').
\]
Moreover, if \(t\le z\) fixes \(w\), then
\[
t=d(t)\le d(z).
\]
Thus \(d(z)\) really is the greatest fixed-block element below \(z\). When \(z\) is nonfixed, detachment adds exactly one block, so it lowers its rank by one.

The detailed audit is:

| Lines | Verdict | Verification |
|---|---|---|
| 73–81 | **CORRECT** | Both RAO axioms are stated correctly. Rank-zero and rank-one cases are harmless base conventions. |
| 89 | **CORRECT** | If \(B_u=B_v\), the marked block stays fixed. Deleting it preserves and reflects grouping order and gives an interval in \(V_\nu\), \(\nu\preceq\mu\). |
| 93–109 | **CORRECT** | Detachment is valid, monotone and idempotent; its image is exactly \([u,d(v)]\). |
| 111–118 | **CORRECT** | Unmarked atoms are precisely the atoms of \(Q\). The chosen recursive system on \(Q\) must be retained during lifting. |
| 120 | **CORRECT** | For two unmarked atoms below \(y\), both lie below \(d(y)\). The RAO witness in \(Q\) is also a witness in \(P\). |
| 122–126 | **CORRECT** | A common upper bound of two distinct atoms has rank at least two. For a marked \(a_j\lessdot z\le y\), \(d(z)\) is an unmarked atom below \(z\), hence precedes \(a_j\). |
| 130 | **CORRECT** | Above an unmarked \(a_j\), a marked cover \(z\) has \(d(z)=a_j\). It cannot lie above an earlier unmarked atom. The required child prefix is therefore exactly the prefix prescribed in \([a_j,q]\). |
| 131 | **CORRECT** | Above a marked \(a_j\), every cover \(z\) lies above the earlier unmarked atom \(d(z)\). The required child prefix is the entire child atom set, imposing no restriction on its internal order. |
| 133–135 | **CORRECT** | Strong induction on interval rank closes the construction. The converse follows from the lower-interval embedding and CL heredity. |

In particular, the sentence at line 131,
> “all atoms of \([a_j,v]\) belong to the required initial set,”

is justified using detachment relative to the **parent’s** marked block \(w\). The recursively constructed child may then use its own marked block. These two uses are compatible because the parent imposes no child ordering restriction beyond placing the whole atom set first.

This proves
\[
V_{(\mu,1)}\text{ admits an RAO}
\iff
V_\mu\text{ admits an RAO}.
\]
It supplies no general RCO-preservation theorem, as line 137 correctly cautions.

**Claim C, ordinary shellability — CORRECT; lines 139–203.** This is a separate proof and does not assume that every shellable poset admits an RAO.

The cone-attachment fact at lines 154–160 is correct. Suppose \(F_1,\ldots,F_s\) shells the pure \((d-1)\)-dimensional complex \(L\subseteq K\). After shelling \(K\), append
\[
\{z\}\cup F_1,\ldots,\{z\}\cup F_s.
\]
For the \(j\)-th appended facet, its intersection with the preceding complex is
\[
2^{F_j}\ \cup\
\left(
\{z\}*
\left(2^{F_j}\cap\bigcup_{i<j}2^{F_i}\right)
\right).
\]
The first term is a full ridge. For \(j>1\), the second term is generated by ridges because \(F_1,\ldots,F_s\) shells \(L\). Hence the intersection is pure of codimension one. The first appended facet meets the previous complex in its base ridge.

For the growing-block interval \(P=[u,v]\), of rank \(r\), \(q=d(v)\) is a coatom. Start by shelling
\[
K_0=\Delta((u,q]),
\]
using a shelling of \(\Delta((u,q))\) and adjoining \(q\) to each facet.

Now process nonfixed vertices \(z\in(u,v)\) in decreasing rank. At the insertion of \(z\):

* Its already present lower elements are exactly \((u,d(z)]\).
* Every element of \((z,v)\) is already present.
* Same-rank vertices are incomparable with \(z\).

Consequently the attaching link is exactly
\[
L_z=\Delta((u,d(z)])*\Delta((z,v)).
\]
The first factor is a cone on a fixed-block interval complex, or \(\{\varnothing\}\) when \(d(z)=u\). The second factor is shellable by induction on interval rank.

If \(z\) has rank \(k\) above \(u\), then
\[
\dim L_z=(k-2)+(r-k-2)+1=r-3.
\]
Thus every insertion satisfies the cone-attachment fact.

An explicit facet order is therefore:

1. Shell \(K_0\).
2. For each nonfixed \(z\), in decreasing rank, take a lexicographic product of shellings of the two factors of \(L_z\).
3. Append \(z\) to each resulting link facet.

Every appended facet meets its predecessors in a pure codimension-one subcomplex. The empty-complex conventions handle atoms and coatoms; rank-one and rank-two intervals cause no exception.

Thus lines 162–199 are **CORRECT**, and line 201 correctly obtains the converse from interval heredity:
\[
V_{(\mu,1)}\text{ shellable}
\iff V_\mu\text{ shellable}.
\]

**Tests of both constructions — NUMERICAL, exact computer-assisted.** I constructed the claimed RAO lift with both increasing and decreasing choices for the arbitrary marked-atom order. A separate checker verified both RAO axioms recursively. I also constructed the ordinary shelling by the cone-attachment procedure and checked its intersections directly, face by face.

| Shape | Elements | Strict intervals tested | Fixed-block intervals | Growing-block intervals | Facets in the whole proper part |
|---|---:|---:|---:|---:|---:|
| \((2,2,1)\) | 26 | 127 | 35 | 92 | 61 |
| \((3,2,1)\) | 52 | 425 | 120 | 305 | 353 |
| \((3,3,1)\) | 109 | 1,481 | 418 | 1,063 | 2,739 |
| **Total** | | **2,033** | **573** | **1,460** | |

Every test passed. The checks also covered detachment’s interval membership, monotonicity, idempotence and rank change, and the fixed-block deletion maps as actual order isomorphisms. There were 30,146 recursive RAO checks across the two marked-order choices.

**Positive certificates — CORRECT; lines 207–229, 281 and 355–363.** My independent constructor enumerates sorted multisets of nonzero vectors. For each target partition, it independently refines every target-block occurrence and takes multiset unions. This gives the exact lower set without assuming that a lower interval is a product.

Certificate vertex numbers were translated through their actual vector partitions. The checker verified atom-set completeness, required prefixes, every recursive child, and the quantified RAO witness condition.

| Shape | Elements | Forward RAO records verified | Dual RAO records verified |
|---|---:|---:|---:|
| \((11)\) | 56 | 102 | 121 |
| \((12)\) | 77 | 208 | 191 |
| \((13)\) | 101 | 379 | 308 |
| \((14)\) | 135 | 596 | No RCO; rejection verified |
| \((7,3)\) | 257 | 814 | 1,055 |
| \((3,3,2)\) | 300 | 697 | 989 |

The additional dual certificates also passed:

| Shape | Elements | Dual recursive records verified |
|---|---:|---:|
| \((13,1)\) | 373 | 2,500 |
| \((7,3,1)\) | 1,097 | 7,992 |
| \((3,3,2,1)\) | 1,311 | 6,594 |

Both orientations at \((2,2,2)\) and \((3,2,2)\) were verified as well. Altogether, **18 positive certificates containing 23,385 records** passed. Together with three rejection certificates, this reproduces the reported total of **21 certificates**.

The forward certificate at \((14)\) proves the forward statements for all smaller one-colour shapes by interval heredity. The dual certificate at \((13)\) similarly proves dual CL-shellability for every \(n\le13\).

**Negative certificates and exhaustive searches — CORRECT; lines 231–245 and 249–289.** The search formulation correctly retains the prescribed child prefix. For a state \((x,F)\), let \(A\) be its atom set and \(S\subseteq A\) the chosen prefix set. Put
\[
E_S=\bigcup_{b\in S}\uparrow b,
\qquad
B(a,S)=\operatorname{Cov}(a)\cap E_S.
\]
Appending \(a\) is legal precisely when it respects \(F\), satisfies
\[
\uparrow a\cap E_S
\subseteq
\bigcup_{z\in B(a,S)}\uparrow z,
\]
and permits the recursive child state \((a,B(a,S))\).

These conditions depend on the set \(S\), not on its internal order. Consequently memoizing failed prefix sets loses no possible continuation.

The rejection checker examined every eligible next atom from every recorded failed prefix. A transition had to fail the quantified witness condition, enter a separately certified failed child, or enter another failed prefix. The empty prefix was present and the complete prefix absent. Induction on interval rank and remaining prefix length therefore proves rejection; a search timeout is not involved in these conclusions.

All three supplied rejection certificates passed:

| Rejected state | Failed recursive states | Failed prefix sets |
|---|---:|---:|
| Whole \(V_{(3,3,3)}\), forward | 550 | 8,898 |
| \([\hat0,abc\mid a^2b^2c^2]\), dual | 118 | 1,221 |
| Whole \(V_{(14)}\), dual | 87 | 377 |

Independent searches established the following sharper minimality statements.

* **Forward \(V_{(3,3,3)}\):** all **27,218 strict intervals** were decided. Exactly one lacks an RAO: the whole 686-element, rank-eight interval. Every proper strict interval admits an RAO. The positive recursive states were independently replayed.
* **Dual \(V_{(3,3,3)}\):** a smallest failing interval is
  \[
  \boxed{
  [\,a\mid a\mid b\mid b\mid c\mid c\mid c\mid ab,\;
     abc\mid a^2b^2c^2\,].
  }
  \]
  It has **192 elements**, rank **six**, and rank sizes
  \[
  (1,9,36,72,57,16,1).
  \]
  There are three cardinality-minimal failing intervals, obtained by choosing the merged pair \(ab,ac,\) or \(bc\). The exhaustive scan decided all **27,160 strict intervals having at most 192 elements**: 27,157 admit RCOs and these three do not. Separately, all **26,839 intervals of rank at most five** admit RCOs. Thus the displayed obstruction is minimal both in cardinality and rank.
* **Dual \(V_{(14)}\):** all **5,173 strict intervals** were decided. Fifteen lack RCOs. The two smallest have 88 elements and rank seven:
  \[
  \boxed{
  [(1,1,1,1,2,2,2,4),(14)],
  \qquad
  [(1,1,1,2,2,2,2,3),(14)].
  }
  \]

The new 192-element rejection certificate has **143 failed states and 1,372 failed prefixes**. The first 88-element rejection certificate has **45 failed states and 226 failed prefixes**. Both passed independent rejection replay.

ANS-196 did not claim that its 274-element witness was smallest. The smaller witness therefore strengthens the report without requiring a correction.

**The ordinary shellings — CORRECT; lines 295–335.** Both full binary certificates were decoded and verified independently:

| Certificate | Facets verified | Faces, including the empty face | Result |
|---|---:|---:|---|
| `shell_1_1.bin` | 482,598 | 4,994,304 | PASS |
| `shell_2_1.bin` | 482,598 | 4,994,304 | PASS |
| `shell_dual_obstruction.bin` | 25,221 | 198,500 | PASS |

For each certificate, the verification checked:

* Every encoded facet is a saturated chain between the intended endpoints.
* No facet is repeated.
* Its length is the required rank minus one.
* The number of distinct facets equals an independently computed maximal-chain count.
* Every facet after the first satisfies the shelling condition.

For the last check, let
\[
R(F)=\{v\in F:F\setminus\{v\}\text{ is already present}\}.
\]
An old face \(G\subseteq F\) lies in no old ridge exactly when it contains \(R(F)\). Therefore the previous intersection is generated by ridges exactly when \(R(F)\) is new. The checker retained all old faces and tested this condition at every step. Thus lines 310–319 give a valid criterion.

Both full shellings reproduced exactly
\[
(1,677,21766,131602,214767,101594,12001,190)
\]
as their restriction-size counts.

I also checked the stronger encoding assertion behind line 333: filtering `shell_1_1.bin` for facets containing \(abc\mid a^2b^2c^2\), then removing that coatom, gives `shell_dual_obstruction.bin` **byte for byte**.

The reported principal hash agrees:
```text
7e32e056f623213b11d1d510294f5f4a1f80f26c03e93d96ffdd94c9aeda0877
```

**Claims A and B — ESTABLISHED; lines 23–58.** The general deductions are now complete.

For ordinary shellability, the verified bases are
\[
(14),\qquad(7,3),\qquad(3,3,3).
\]
Containment heredity and the ordinary simple-colour theorem give every shape in their core downward closure. Conversely, pure shellability implies integral CM. The five inherited non-CM obstructions
\[
(15),\quad(8,2),\quad(4,4),\quad(4,2,2),\quad(2,2,2,2)
\]
exclude precisely the remaining shapes, by ANS-190/193. Hence
\[
\boxed{
V_\lambda\text{ shellable}
\iff V_\lambda\text{ CM over }\mathbb Z
\iff c(\lambda)\preceq(14),(7,3),\text{ or }(3,3,3).
}
\]

For CL-shellability, the verified positive bases are
\[
(14),\qquad(7,3),\qquad(3,3,2).
\]
The RAO-preservation theorem handles arbitrarily many simple colours. Among the CM cores, the sole remaining core is \((3,3,3)\), which has no RAO. Therefore
\[
\boxed{
V_\lambda\text{ CL-shellable}
\iff c(\lambda)\preceq(14),(7,3),\text{ or }(3,3,2).
}
\]

Every \(V_{(3,3,3,1^k)}\) contains \(V_{(3,3,3)}\) as an interval. Failure of both CL directions propagates by interval heredity, while ordinary shellability propagates by the separately proved preservation theorem.

**Consistency with ANS-190 — CORRECT.** Every verified RAO-positive shape lies in its integral CM list. The added dual-positive shapes do also.

As a finite comparison of the classification formulas, enumeration of all 138 shapes through total size ten gives **111 shellable/integral-CM shapes** and **109 CL-shellable shapes**. The only differences are
\[
(3,3,3)\quad\text{and}\quad(3,3,3,1).
\]
The integral-CM counts by total size reproduce ANS-190, lines 399–411:
\[
1,2,3,5,7,11,15,19,23,25.
\]
This is a consistency check of the formulas, not a claim to have rerun all the homology calculations in ANS-190.

**Dual and EL scope — CORRECT; lines 339–390.** The verified RCO bases and obstructions establish the stated dual classification for shapes without simple colours, and the additional three certificates establish its extension to shapes with at most one simple colour. Sufficiency with arbitrarily many simple colours remains unproved here, exactly as ANS-196 states.

The EL conclusions follow:

* No RAO for \(V_{(3,3,3)}\) implies no forward EL-labelling.
* No RCO implies no dual EL-labelling.
* These failures propagate to every shape containing \((3,3,3)\).
* The RCO obstruction at \((14)\) excludes dual EL-shellability for every shape containing \((14)\).

The set-partition-lattice statement at lines 381–385 is also correct. Its usual merge label removes the larger of the two block minima. Within an interval, the removed minima form a fixed set. Reversing edges and negating labels turns the unique increasing chain into the uniquely increasing chain of the dual; its sorted label sequence is lexicographically first.

I independently tested the described restricted family: all \(4!\,2^4=384\) signed lexicographic permutations of
\[
(\text{merged size},\text{smaller size},\text{larger size},\text{source rank}),
\]
under both strict and weak rising conventions, for each of
\[
(11),(12),(13),(14),(7,3),(3,3,2).
\]
All **768 tests per shape** failed; every retained witness has rank two. This confirms the limited search statement at line 388. It does **not** establish non-EL-shellability for those CL-positive shapes.

**Reproducibility and limitations.** The retained independent programs and evidence are in the designated work folder:

| Artifact | Purpose |
|---|---|
| `independent.py`, `certificate_audit.json` | Definition-based order construction; RAO solver; independent positive and rejection replay |
| `pointed_audit.py`, `pointed_*.json` | Both simple-colour constructions on all 2,033 requested intervals |
| `shell_audit.py`, `shell_*.audit.json` | Complete facet-by-facet shelling verification |
| `interval_scan.py`, `3_3_3_rao_interval_scan.json`, `14_dual_interval_scan.json` | Completed all-interval decisions |
| `minimum_scan.py`, `333_dual_minimum.json` | Completed cardinality- and rank-minimality audit |
| `*_minimal_rejection.json`, `333_dual_smallest_rejection.json` | Independently generated rejection certificates |
| `*_positive_states.jsonl.gz` | Replayable positive states supporting the interval and minimality audits |
| `el_rules.py`, `el_*.json` | Explicit failing intervals for every tested restricted EL rule |
| `crosscheck.py`, `crosscheck.json` | Independent construction and solver cross-checks; classification comparison |
| `final_verify.py`, `final_verification.json`, `manifest.json` | Final consistency checks and source/artifact hashes |

The order constructor was cross-checked against independently implemented binary-merge reachability on **15 shapes**, covering **3,763,781 ordered vertex pairs**. The prefix-set solver was also compared with literal permutation recursion on **2,120 prescribed-prefix cases**, covering every rank-three bounded poset with three atoms, three coatoms and no isolated intermediate vertex. All comparisons agreed.

Two broader exploratory dual scans were interrupted and provide **no exhaustive-completion claim**. The completed ascending-size scan and its positive and negative certificate replays establish the stated minimum independently of those partial runs.

The five non-CM homology computations remain explicit inherited inputs from ANS-190/193. No new priority claim is made. The literature verification here concerns the precise shellability, CL and RAO facts in Wachs’s survey; it is not a new exhaustive literature search.

`nice` priority adjustment was refused; execution continued at ordinary priority as the request permits. An attempted address-space-limit setup was unavailable; subsequent programs used time and resident-memory monitoring. The largest recorded peak RSS among completed shelling replays was **468,271,104 bytes**, and the longest such replay took approximately **8.75 seconds**. No Lean, prohibited web sources, or outward writes were used.

The final consolidation returned **PASS** at **2026-12-14 11:17:38 JST**, read with the prescribed date command. **No correction to claims A–E is required.**