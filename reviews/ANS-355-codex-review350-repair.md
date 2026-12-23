# REQ-355: referee report on the repair of ANS-350

**The objection is correct. The proposed repair proves the required \(n=6\) exclusion, with the valid target-injectivity arguments of ANS-350 retained. Together with the stated corrections for \(n=5\), R3 is PROVED by hand plus [P5].**

There is one wording qualification: the sentence in Section C about rank-three collisions being only \(\Delta\) collisions must be restricted to the multiplicity patterns under consideration. It is false as a general statement. The restricted assertion suffices, and is justified below.

References:

- **F**: the frozen `review350.md`, with its numbered lines.
- **A350**: `ANS-350-codex-remaining-computer.md`.
- **[P5]** and **[P6]**: `papers/intervals/paper.md` and `papers/general-intervals/paper.md`.

| Item | Verdict | Status |
|---|---|---|
| Objection to source value-injectivity | **CORRECT**; the original assertion is **WRONG** | **PROVED** |
| Repair of the representatives issue, F:49–56 | **CORRECT** | **PROVED** |
| Coatom-count repair, F:123–141 | **CORRECT**, with the qualification above | **PROVED** |
| R3 for \(n=4,5,6\), after correction | **CORRECT** | **PROVED using [P5]** |
| R2 and R4 | The report’s assessments are correct | **PROVED using the retained hand inputs and [P5]** |
| R1 within ANS-350 | Unchanged by this repair | **COMPUTER-ASSISTED** |
| Additional conjectural premise | None required | **None** |

“Using [P5]” treats its stated results as permitted inputs; it does not claim that every argument inside [P5] is independent of computation.

## 1. The objection is correct

**A350:443 — WRONG:** “The source is also value-injective.”

For \(T=\{2,2,2,2,3,3\}\), the different families
\[
\{2222,33\},\qquad \{222,233\}
\]
have the same content and the same sums \(\{8,6\}\).

For \(T=\{3,3,3,3,4,5\}\), the different families
\[
\{3333,45\},\qquad \{333,345\}
\]
have the same sums \(\{12,9\}\).

Both examples are sum-free: every sum of at least two entries exceeds the largest entry. Thus these are genuine counterexamples under Definition 2.4.

**A350:443–445, 463 — GAP/invalid application.** The proposed alternative justifications do not establish source value-injectivity. In particular, [P5, Theorem 2.14] classifies upper intervals against other upper intervals. It cannot be applied directly to an arbitrary formal down-set \(\downarrow\{G,\pi\}\). Likewise, [P5, Theorem 4.1] cannot classify the numerical source as a formal single-block poset before its value-injectivity has been established.

The objection in F:58–65 is therefore correct.

## 2. The representatives repair is correct

**F:49–56 — CORRECT; PROVED.**

Work in the reduced target presentation. The type-A deletion supplies a representative
\[
R=\{G,\pi\},\qquad |G|=5,\quad |\pi|=2,
\]
with \(G\) of shape \((5)\), \((3,2)\), or \((3,1,1)\).

The type-B deletion supplies
\[
Y=[\{pp,p^3q\}],\qquad p\ne q.
\]
Its content has six entries, whereas \(R\) has seven. By Lemma 1.1, coarsening the prescribed representative of \(Y\) produces **some** representative \(R'\) of \(Z\). Since \(Z\) has two merged outputs, the possibilities are precisely
\[
R'=\{pph,p^3q\}
\quad\text{or}\quad
R'=\{pp,p^3qh\}.
\]
This avoids the unjustified assumption at A350:430 that the prescribed \(R\) itself refines the prescribed representative of \(Y\).

### Excluding \(\{pph,p^3q\}\)

Because \(R\) and \(R'\) represent the same element, their contents and output sums agree. Consequently, the pair \(\pi\) must have sum \(2p+h\) or \(3p+q\).

The available pair types are \(pp,pq,ph,qh\), including coincidences when \(h=p\) or \(q\). Comparing their sums gives either an impossible nonempty sum equal to zero, or one of
\[
q=p+h,\qquad q=2p,\qquad h=3p,\qquad h=2p+q.
\]
These contradict sum-freeness: the corresponding groups \(ph,pp,ppp,ppq\) occur inside the displayed members of \(R'\).

### Analyzing \(\{pp,p^3qh\}\)

The sum \(3p+q+h\) exceeds every available pair sum, so
\[
\sigma(\pi)=2p.
\]
Hence either \(\pi=pp\), or
\[
\pi=qh,\qquad q+h=2p.
\]

In the second case, cancellation of contents gives \(G=p^5\), so this can occur only for the source pattern \(a^5b\). Here \(h\) is distinct from \(p,q\), and the target has the four atoms
\[
pp,\quad pq,\quad ph,\quad qh,
\]
whereas \(U(a^5b)\) has only two. This is impossible.

Thus necessarily
\[
\boxed{\pi=pp,\qquad G=p^3qh.}
\]
A monochromatic \(G\) is now impossible. The remaining shapes force
\[
G=p^3q^2
\quad\text{or}\quad
G=p^3qr,
\]
respectively. This proves the corrected form of (12) and excludes \(a^5b\).

## 3. Target value-injectivity remains valid

**A350:443, 451–457 — CORRECT for the target; PROVED.**

These arguments must be retained when inserting Section C.

For \(R=\{pp,p^3q^2\}\), the only group of \(W=p^5q^2\) with sum \(2p\) is \(pp\). The possible alternative \(pqq\) would require \(p=2q\), forbidden because \(qq\) is available. Other alternatives contradict positivity, distinctness, or sum-freeness.

The recognizable-pair cancellation argument therefore applies. Since \(U(p^3q^2)\) is value-injective, so is \(\downarrow Z\).

For \(R=\{pp,p^3qr\}\), first exclude \(q+r=2p\). Otherwise
\[
\{p^5,qr\}
\]
is another top realization, giving the target a rank-four coatom \(\langle p^5\rangle\) with one atom below it. No such coatom exists in \(U(a^4bc)\): its four copies of \(a\) cannot support a monochromatic family of rank four, and its single occurrences of \(b,c\) cannot support the required repeated nonsquare pairs.

Thus \(q+r\ne2p\). Again \(pp\) is the unique group of sum \(2p\): the other potentially relevant alternatives \(qr,pqr\) require \(q+r=2p\) or \(q+r=p\), respectively. The latter violates sum-freeness. Since \(U(p^3qr)\) is value-injective when \(q+r\ne2p\), cancellation proves target value-injectivity.

Consequently, both targets are the formal ideals
\[
\downarrow\{pp,p^3q^2\},
\qquad
\downarrow\{pp,p^3qr\}.
\]

## 4. The coatom repair is correct

### 4.1 Source \(T=a^4b^2\)

**F:123–129 — CORRECT; PROVED.**

Consider the coatom
\[
X=[\{aab,aab\}].
\]
Every representative partitions the full content \(a^4b^2\) into two groups of sum \(2a+b\).

If one group contains both \(b\)'s, writing it as \(a^kb^2\) gives
\[
b=(2-k)a.
\]
The only positive possibilities are \(b=2a\) and \(b=a\), both excluded. Thus each group contains one \(b\), and then exactly two \(a\)'s. The representative is unique.

Its lower covers are exactly
\[
[\{aa,aab\}],\qquad [\{ab,aab\}].
\]
Their contents differ, so Lemma 2.5 makes their values distinct. Therefore \(X\) has exactly two lower covers.

By direct splitting, the target’s coatoms are:

| Coatom of \(\downarrow\{pp,p^3q^2\}\) | Lower covers |
|---|---:|
| \(\langle p^3q^2\rangle\) | 5 |
| \(\{pp,p^2q^2\}\) | 5 |
| \(\{pp,p^3q\}\) | 4 |
| \(\{pp,pp,pq^2\}\) | 3 |
| \(\{pp,pq,p^2q\}\) | 4 |
| \(\{pp,qq,p^3\}\) | 3 |

None has two lower covers. Hence the source and target are not isomorphic, regardless of whether \(2b=3a\).

### 4.2 Source \(T=a^4bc\)

**F:131–141 — CORRECT; PROVED.**

First \(b+c\ne2a\). Otherwise the source contains the rank-three \(\Delta\) element
\[
[\{aaa,bc\}]=[\{aa,abc\}].
\]
The rank-three classification distinguishes this from every value-injective presentation, whereas the target is value-injective.

The formal source coatoms are the three simple families
\[
\langle a^3bc\rangle,\quad
\langle a^4b\rangle,\quad
\langle a^4c\rangle
\]
and the following six two-member families:
\[
\begin{array}{lll}
A=\{aaaa,bc\},&
B=\{aaab,ac\},&
C=\{aaac,ab\},\\
D=\{aabc,aa\},&
E=\{aab,aac\},&
F=\{aaa,abc\}.
\end{array}
\]

The simple families have different contents, so they collide with neither each other nor these two-member families. For completeness, the pairwise comparisons of the latter give:

| Pair | Necessary equality, in one of the two matchings |
|---|---|
| \(A,B\) | \(b=a\) or \(c=3a\) |
| \(A,C\) | \(c=a\) or \(b=3a\) |
| \(A,D\) | \(b+c=2a\) or \(a=0\) |
| \(A,E\) | \(b=2a\) or \(c=2a\) |
| \(A,F\) | \(a=0\) or \(b+c=3a\) |
| \(B,C\) | \(b=c\) or \(a=0\) |
| \(B,D\) | \(c=a\) or \(a+b=0\) |
| \(B,E\) | \(a=0\) or \(c=a+b\) |
| \(B,F\) | \(b=0\) or \(c=2a\) |
| \(C,D\) | \(b=a\) or \(a+c=0\) |
| \(C,E\) | \(b=a+c\) or \(a=0\) |
| \(C,F\) | \(c=0\) or \(b=2a\) |
| \(D,E\) | \(c=0\) or \(b=0\) |
| \(D,F\) | \(a=b+c\) or \(a=0\) |
| \(E,F\) | \(b=a\) or \(c=a\) |

Positivity, distinctness, sum-freeness, and \(b+c\ne2a\) exclude everything except
\[
A\approx F\quad\Longleftrightarrow\quad b+c=3a.
\]

If \(b+c\ne3a\), the source therefore has nine coatoms, while the target has eight.

Suppose \(b+c=3a\). The combined coatom \([A]=[F]\) has exactly the six lower covers
\[
\{aaaa\},\quad
\{aaa,bc\},\quad
\{aa,aa,bc\},\quad
\{aa,abc\},\quad
\{aaa,ab\},\quad
\{aaa,ac\}.
\]
Different contents distinguish all except the two families with content \(a^3bc\). Their sums are \(\{3a,3a\}\) and \(\{2a,4a\}\), which differ.

The remaining coatoms have lower-cover counts
\[
7,\ 4,\ 4,\ 4,\ 4,\ 6,\ 4.
\]
Thus no source coatom has three lower covers. The target coatom
\[
\{pp,ppp,qr\}
\]
has exactly three, obtained by splitting each of its three members. This excludes the final case.

These arguments use cancellation and nonzero sums in \(\mathbb N^c\), so they apply to vector values as required.

### 4.3 Qualification to F:121

The statement

> “Splits of one representative have pairwise different values in rank three, unless there is a Delta collision”

is **WRONG if read as a general lemma**.

For example, the sum-free single-group interval on
\[
\{4,6,9,11,12\}
\]
has the rank-three collision
\[
\{\{4,11\},\{6,9,12\}\}
\approx
\{\{6,9\},\{4,11,12\}\},
\]
with sums \(\{15,27\}\). This is type A, rather than \(\Delta\).

For the patterns actually used in Section C, the needed restricted statement is **PROVED**:

- With two distinct values, distinct disjoint pairs cannot have equal sums.
- In \(a^4bc\), the only possible distinct disjoint equal-sum pairs are \(aa\) and \(bc\). A five-entry rank-three collision then uses the remaining \(a\), giving precisely \(\Delta\), with \(b+c=2a\).
- A three-pair collision is impossible. The possible three-pair families are \(\{aa,aa,bc\}\) and \(\{aa,ab,ac\}\), and equality of their sums forces equality of letters.

Hence, after excluding \(b+c=2a\), the rank-three splits counted above have distinct values. The proof does not require the false general formulation.

## 5. Other remarks in Sections A–B

| Location in F | Assessment |
|---|---|
| A, R2 discussion, lines 23–36 | **CORRECT.** The four cover operations are exhaustive. The selectors are intrinsic. R2-a and R2-b correctly identify distinctions that must remain explicit. |
| R2-c, line 36 | **CORRECT as a retained hand input.** The core \(c^3xe\), with \(x+e=2c\), follows from the rank-three classification of \(\Delta\); the numerical assertion is supporting evidence only. |
| G3-1, line 40 | **CORRECT repair.** Lemma 2.5 excludes changes of content, and two pairings of four entries with the same sums give the same multiset family. This excludes first collisions in ranks at most two. |
| Cancellation, line 41 | **CORRECT.** Copies of the recognizable pair are indistinguishable as multiset groups, so cancellation remains well defined when that pair also packs into \(G\). |
| Deletion lists, line 42 | **CORRECT.** The only remaining nonmonochromatic patterns are those listed in A350: \((4,1),(3,2),(3,1,1)\) for five entries and \((5,1),(4,2),(4,1,1)\) for six. |
| Sections 3.3–3.5, line 43 | **CORRECT**, using [P5]. |
| G3-2, line 44 | **CORRECT repair.** Exclude (10) first using its one-atom coatom, establish top uniqueness from the table, and only then conclude that every coatom refines the displayed representative. |
| Use of [P5, Theorem 2.14], line 45 | **CORRECT** for the two simple deletion intervals. Its nonfree exception violates sum-freeness. |
| R4, lines 71–78 | **CORRECT.** Restrictions are to complete ideals below proper elements; the normalization and twin arguments apply there. The qualification about degree-two gluings in line 75 is necessary and correct. |
| Section 5, lines 82–84 | **CORRECT**, with the rank-three lifting input made explicit below. The example \(\{aaa,aaa\}\) has the stated five-element proper ideal and twin-swapping automorphism. |
| Section B | **COMPUTER-ASSISTED evidence.** The stated finite ranges must remain attached to the computational claims. |

The fifteen-pair list at F:138 should also mention \(b=c\), symmetric forbidden equalities, and impossible zero sums. The explicit table above supplies these details; they do not change its conclusion.

### The rank-three lifting input

F:82 correctly asks for an explicit hand justification rather than a citation to computer-assisted Proposition 9.43.

Here is such a justification from the retained rank-three models. By Theorem 9.27, all proper fibres are singletons. Thus Theorem 9.41 reduces lifting to preservation of the collection of realization boundaries.

- For value-injective classes, lifting is immediate.
- For types A and B/C, each three-atom rank-two coatom identifies a realization boundary: its three atoms have a unique external atom joined to all three by two-atom rank-two coatoms. Those three edges, together with the three-atom coatom, form the boundary. In B/C, the other boundary is the triangle formed by the remaining two-atom coatoms and the shared edge.
- For type E, the two-atom-coatom graph is \(K_4\) with one edge removed. Its two triangles are exactly the two realization boundaries.
- For the two-realization three-pair class, that graph consists of two disjoint triangles, again identifying the boundaries.
- For \(\Delta\), the small boundary is \(\{u,k+m\}\); the large boundary is intrinsically distinguished. The boundary collection is preserved exactly when the actual mark \(m\) is preserved, as also shown in ANS-349, Section 7.2.

Therefore every mark-preserving rank-three isomorphism lifts by hand. This supplies the input required at A350:616 without invoking the computer-assisted rank-four proposition.

## 6. Independent computations and final dependency statement

**COMPUTER-ASSISTED checks, used only as confirmation.**

I wrote `check_repair.py` independently from multiset partitions and one-group splits, without importing the referee’s implementation. It reproduced:

- the counterexample cardinalities \(28\) and \(37\);
- their rank profiles, including their equality with the respective formal target profiles;
- all four lower-cover-count lists in F:114–117.

For integer letters in \(1,\ldots,12\), filtering by sum-freeness, distinctness, and the stated exclusions, it checked:

| Family | Presentations |
|---|---:|
| Source \(a^4b^2\) | 113 |
| Source \(a^4bc\), \(b<c\), \(b+c\ne2a\) | 398 |
| Target \(\{pp,p^3q^2\}\) | 116 |
| Target \(\{pp,p^3qr\}\), \(q<r\), \(q+r\ne2p\) | 423 |

All **1,050** presentations matched the asserted counts and injectivity conditions.

A second script, `check_r2_samples.py`, reproduced the cardinality, atom count, and coatom-type multiset for one presentation of each of Section B’s nine rows. The report’s \(V\) denotes the `aaaa` type. I did **not** independently rerun its full bounded automorphism and all-isomorphism census.

Both scripts completed successfully. Scripts and logs remain in the assigned working folder. No network access was used.

**Final verdict:** replace the invalid source-injectivity arguments in A350:443–445 and 459–463 with the coatom arguments above, replace A350:430–437 with the representatives repair, and apply the \(n=5\) reordering at F:44. Then **R3 for \(n=4,5,6\) is PROVED by hand plus [P5]**. No conjectural assumption or new computational input is needed.

Within the dependency analysis of ANS-350, **R1 remains the separate computer-assisted input**. This review does not assess the subsequent proposed proof of R1.