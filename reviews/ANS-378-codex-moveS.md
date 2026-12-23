**Referee report for REQ-378: `moveS.md`**

**Verdict.** Proposition S.1, Corollary S.2, Lemma S.5, and Theorem S.6 are **CORRECT**, under the reduced, positive-integer, sum-free conventions inherited from `moves.md`. Example S.4 is **CORRECT**, including uniqueness of the diagram isomorphism, which I independently recomputed.

The principal additions needed are explicit explanations of locality in Lemma S.5 and Theorem S.6. There is also a **GAP in the description of computational coverage**: `testAD.py` does not check the universal-realization conclusion of Proposition S.1(2).

All unqualified line references below refer to the version of the working note `moveS.md` that was submitted for this review (not included; its results are now in Section 36 of [`moves.md`](../papers/general-intervals/moves.md): part (2) of Proposition S.1, corrected, is 36.8 (1), Corollary S.2 is 36.8 (2), Lemma S.5 is 36.2, Theorem S.6 is 36.3; the examples are 36.10, 36.11 and 36.13).

| Item | Verdict |
|---|---|
| Example 35.14 as a replacement (ii), lines 7–13 | **CORRECT** |
| Proposition S.1(1), lines 19 and 24–28 | **CORRECT** |
| Proposition S.1(2), lines 20 and 30–35 | **CORRECT** |
| Corollary S.2, lines 37–39 | **CORRECT** |
| Example S.3, line 41 | **CORRECT** |
| Example S.4, lines 57–62 | **CORRECT**; fixed numerical assertions independently reproduced |
| Lemma S.5(1), line 83 | **CORRECT** |
| Lemma S.5(2), line 85 | **CORRECT**; shared-\(uv\) justification supplied below |
| Lemma S.5(3), line 87 | **CORRECT** |
| Lemma S.5(4), line 89 | **CORRECT**; inverse locality justified below |
| Theorem S.6, lines 93–107 | **CORRECT**, for the given map \(\alpha\) |
| Computational totals in the supplied AD/AF/AG/AH logs | **CORRECT as log summaries**, with the scope qualifications below |
| “Proposition S.1 held in all,” line 46, as a description of the implemented test | **GAP**, repairable by correcting the coverage statement |

**Proposition S.1 — PROVED.** The proof of part (1) correctly extends the exchange argument to T3b without assuming that \(g\) occurs in every realization.

Suppose \(C\ne g\) contains \(uu\). Condition (A) excludes \(g\) from that realization. Unique sources exclude both \(uu\) and \(uuv\) from its rewritten realization. If \(C\in X\), its apex must be \(u\), and its expansion contains \(uu\), contradicting source uniqueness. Thus \(C\) is unexpanded.

The exchange on the target side gives
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{uu,e'\},
\qquad d\subsetneq e'.
\]
The new \(uu\) forces source \(g\), so the new \(uuv\) must be \(e'\). The only proper groups contained in \(uuv\) are \(uu\) and \(uv\). Since \(uu\) was absent, \(d=uv\).

The argument that every other expanded class occurs on both sides is valid. An expansion lost entirely would have to be \(\{C,uv\}\), which is impossible for the allowed shapes because \(C\) properly contains \(uu\). An expansion gained entirely would have to be \(\{uu,uuv\}\), which determines \(g\). Any expansion with a surviving member has the same source on both sides.

Consequently the expanded content gains exactly one \(u\). Comparing this with the displayed exchange gives
\[
uu+uuv=C+uv+u,
\]
hence \(C=uu\), contradicting \(uu\subsetneq C\).

For part (2), the preliminary exchange is also valid. A group \(m\subseteq g\) outside the four listed groups must be \(uv\). Equality with one of their sums forces \(u=v\) or \(v=2u\); the latter contradicts sum-freeness because \(uu\in M\).

Otherwise choose a realization containing \(m\) inside a class \(C\ne g\). Since \(g\) is common to all realizations, exchanging \(t\) and \(m\), then applying part (1), gives
\[
C=(g-t)+m.
\]
Condition (A) ensures that \(C\) contains \(u\) at most once.

The four cases in lines 32–35 are complete:

| \(t\) | Verification |
|---|---|
| \(uu\) | Equality of expansion counts forces \(C\in X\). Its shape must be \(vvvu\), with \(m=vv\), giving \(2v=2u\). |
| \(uuu\) | Here \(uuu\in X\). If \(m\in X\), (N2) forces \(m=aaa\), and equality of sums gives \(a=u\). Otherwise both \(m,C\notin X\). Cancelling the common image \(\psi(uu)\) produces the forbidden equivalence between \(\{uuv,m\}\) and \(\{uu,C\}\). Their sum multisets differ: \(3u+v\) exceeds both entries on the other side. |
| \(uuv\) | Since \(uuv\notin X\), counting forces \(C\in X\) and \(m\notin X\). The alternatives are \(C=aau,m=aa\) or \(C=aaau,m=aaa\). The second violates (N3); the first forces \(\psi(uu)=\psi(au)\), contradicting injectivity. |
| \(g\) | The equation gives \(C=m\). Repeating the exchange in each realization proves that \(m\) is a class of every realization. |

The counting argument is legitimate here because this is a move without units:
\[
|\alpha(f)|=|f|+x(f).
\]
Equivalent families and their images have equal numbers of members, so equivalent families have equal \(x\).

Part (1) excludes other classes containing \(uu\); it does **not** exclude another class containing \(uv\). This distinction is essential.

**Corollary S.2 and Example 35.14 — PROVED.** Proposition S.1(1), together with common occurrence of \(g\), gives (C1). Part (2) says that a failure of (C2) requires another realization class with sum \(\sigma(g)\), which the corollary excludes.

Condition (b) supplies exactly the target realizations
\[
R-\{g\}+\{uu,uuv\}.
\]
Their remaining classes contain \(u\) at most once, and \(M'\subseteq M\). Therefore the required sum separation is inherited, giving (C3). This proves the corollary.

For Example 35.14, the lists in lines 9–11 are correct. The type-\(G\) sums are
\[
32,\ 48,\ 59,\ 75,
\]
whereas the other group sums are
\[
43,\ 54,\ 54,\ 65,\ 81,\ 81.
\]
Thus the example is directly a replacement (ii). Independently, I obtained 127 families and two realizations on each side, exactly one diagram isomorphism, and no source units.

**Example S.3 — CORRECT.** Independently, both the original scaled pair and its perturbed version have 254 families, two realizations, and exactly one diagram isomorphism, equal to the stated expansion.

Before perturbation, the only type-\(G\) sum collision is
\[
\sigma(g)=7500=3701+3799.
\]
After replacing \(3799\) by \(3805\), that collision disappears.

The additional pair is a class in every realization. Before perturbation, its two residues modulo \(100\) must occur together; their sum is already too large to admit another entry in that class. After perturbation, the same argument uses the unique target sum congruent to \(6\pmod{100}\). Changing this pair therefore gives the stated local gluings, and the middle step is replacement (ii).

**Example S.4 — CORRECT; numerical assertions independently reproduced.** I obtained:

| Presentation | Families | Realizations |
|---|---:|---:|
| Source \(A\) | 1,524 | 2 |
| Intermediate presentation after changing the first factor | 1,524 | 2 |
| Target \(B\) | 1,524 | 2 |

There is exactly one diagram isomorphism \(A\to B\). Each of the two successive comparisons also has exactly one diagram isomorphism.

The intermediate presentation is
\[
W_C=\{16^5,27^6,38,1000^4,1700\},
\qquad
y_C=\{32,54^2,59,81,5700\}.
\]

The second factor alone has 12 families on each side and exactly one diagram isomorphism. Its top maps as claimed:
\[
\{1000^4\!\cdot1700\}
\longmapsto
\{1000^2,1000^3\!\cdot1700\}.
\]

The move classifications also have direct proofs:

- **A move (R):** expand the first factor with \(X=\{16^3,16^3\!\cdot27\}\), and use the whole second factor as the stated unit.
- **No move (N\*):** \(1000^4\!\cdot1700\) has shape \((4,1)\), so cannot belong to an admissible expansion set. An unexpanded simple family remains simple after the kernel bijection and decoding, whereas its actual image is non-simple.
- **No single move (B′):** exhaustive enumeration gives exactly one source unit, namely \(\{1000^4\!\cdot1700\}\). It does not contain the first-factor group \(16^3\!\cdot27\), whose image is non-simple.
- **A two-move chain:** \(A\to C\) is (N\*) on the first factor, and \(C\to B\) is (B′) on the second factor.

The factors are separated in both realizations and equivalence: all first-factor group sums are at most \(81\), whereas all second-factor group sums are at least \(2000\). The small target sums consume exactly the first-factor content. Thus taking their product introduces no additional mixing that could invalidate this construction.

**Lemma S.5(1) — PROVED.** The nine exceptional component types in P5, Theorem 1.2, are correctly used:
\[
\begin{gathered}
\langle u^5\rangle,\quad
\langle u^3,u^2\rangle,\quad
\langle u^3,u^3\rangle,\quad
\langle u^4,u^2\rangle,\\
\langle u^2v,u^2\rangle,\quad
\langle u^2v,uv\rangle,\quad
\langle u^2v,uv^2\rangle,\quad
\langle u^2v,u^2w\rangle,\quad
\langle u^2v,u^2v\rangle .
\end{gathered}
\]
Their only members of degree at least four have shapes \((4)\) and \((5)\).

Because both \(m_i\) are groups, \(|G|\ge4\). The relevant splitting table, up to interchanging the parts, is:

| Shape of \(G\) | Splitting into two groups | Equal-sum consequence |
|---|---|---|
| \(u^3v\) | \(u^2+uv\) | \(u=v\) |
| \(u^4\) | \(u^2+u^2\) | Allowed; excluded by hypothesis |
| \(u^4v\) | \(u^2+u^2v\) | \(v=0\) |
| \(u^4v\) | \(u^3+uv\) | \(v=2u\), forbidden by sum-freeness |
| \(u^5\) | \(u^2+u^3\) | \(u=0\) |

This excludes every possible rewriting of \(G\), and every exceptional normal-form component containing \(G\). For precision, the latter assertion concerns \(N(R)\): since \(G\) survives normalization as a member, its presence rules out all nine listed component types.

**Lemma S.5(2) — PROVED, including shared \(uv\).** The crucial sentence in line 85 is:

> “the other members, including members \(uv\), are carried along unchanged, by equivariance.”

This is correct, but the following explicit formulation would make the proof safer.

For a step rewriting \(T=u^kv^\varepsilon\), write \(P_u(f)\) for the subfamily of members containing \(u\) at least twice. The chosen equivariant R2 isomorphism has the form
\[
F(f)=S_u(P_u(f))+\bigl(f-P_u(f)\bigr).
\]
All members with \(u\)-multiplicity at most one, including every copy of the shared pair \(uv\), are retained literally. Equivariance is what permits this formula without assigning shared copies of \(uv\) to a particular class.

Since \(G,m_1,m_2\) each contain \(u\) at most once,
\[
P_u(\{G\}+k)
=
P_u(\{m_1,m_2\}+k)
=
P_u(k).
\]
Their images are consequently
\[
\{G\}+F(k),\qquad
\{m_1,m_2\}+F(k).
\]
This remains true if an \(m_i\) itself equals \(uv\), or if \(k\) contains shared copies of \(uv\).

The isolated \(u^2v\) product rule presents no additional difficulty: that rewritten class overlaps no other class, so its factor is separate from \(G\).

**Lemma S.5(3)–(4) — PROVED.** Both \(m_i\) belong to the component containing \(G\). The exceptional automorphism is the identity on that component and cannot affect the local replacement.

The gluing restricts on \(G\), whose degree is at least four, to a colour bijection by P5, Proposition 3.7. Therefore it preserves its shape and gives
\[
\theta(G)=\theta(m_1)+\theta(m_2).
\]

A newly produced normal-form member of degree at least four can only be \(u^3v\), produced from \(u^4v\). Thus, if \(\theta(G)\) were newly produced, \(G\) would have shape \((3,1)\), already excluded.

Hence \(\theta(G)\) is an untouched class of \(R'\). Every inverse normalization step involving another class has apex multiplicity at most one in \(\theta(G)\), and therefore in each \(\theta(m_i)\). The inverse maps have the same equivariant locality property just established. They preserve the two displayed local alternatives and give the same transformed remainder.

The two final images therefore differ by replacing one member by two. This proves the claimed difference of exactly one.

The exclusion \(G=zzzz\) is necessary. For
\[
W=\{7^4\},\qquad y=\{28\},
\]
a diagram automorphism exchanges
\[
\{7^3\}\quad\text{and}\quad\{7^2,7^2\}
\]
and fixes the top \(\{7^4\}\). The resulting difference is \(0\), rather than \(1\).

Equal sums are also necessary for the stated general result. In Example 35.14, take \(G=u^3v\) and the unequal-sum splitting \(u^2+uv\). Its image still has two members, as does the image of \(\{G\}\), giving difference \(0\).

**Theorem S.6 — PROVED.** The extension to unrestricted units is valid. It establishes a single (B′) whose map is the given \(\alpha\).

The initial reduction in line 97 is correct. If either \(uu\) or \(uuu\) belongs inside a unit member, Lemma 33.2(1) makes it a member of that unit. Their overlap and (U1) force both into the same unit. Otherwise both are kernel groups, and the expansion vertex is isolated in the closure graph.

Every other component has only pair kernel expansion members. The proof of Theorem 33.20 applies to those components, including components containing T4a expansions wholly inside original units.

For an isolated kernel T4a expansion, put
\[
V=\{u^4\},\qquad V'=\{\psi(u^2),\psi(u^3)\}.
\]
Every subgroup of \(\psi(u^3)\) is a kernel group: otherwise (U1) would make \(\psi(u^3)\) itself a unit member. Condition (a) then shows that its only non-unit subgroups are \(\psi(u^2)\) and itself. Consequently
\[
\psi(u^2)=t^2,\qquad \psi(u^3)=t^3.
\]

The transfer of Steps 3 and 5 needs the following precise reading.

- **Step 3:** a class overlapping either \(t^2\) or \(t^3\) contains \(t^2\). Its kernel preimage contains \(u^2\); by \((*)\), its source is \(g\). It must therefore be one of the two expansion members. This gives (U1), including the required multiplicities.
- **Step 5:** although \(t^3\) is not a pair, its only proper group is \(t^2\). Thus any kernel image entering \(V'\) has preimage \(u^2\) or \(u^3\). No outside group can enter the component. This proves the restriction formula.

For lines 103–105, it is useful to state the stronger locality formula supplied by the definition of the move:
\[
\alpha(f)=a_g(f|_V)+\alpha\bigl(f-f|_V\bigr),                 \tag{L}
\]
where
\[
a_g:\quad
\varnothing\mapsto\varnothing,\quad
u^2\mapsto t^2,\quad
u^3\mapsto t^3,\quad
\{u^2,u^2\}\mapsto\{t^2,t^2\},\quad
u^4\mapsto\{t^2,t^3\}.
\]
Indeed the rewritten local part consists entirely of kernel groups, so it contributes to no original unit restriction. Arbitrary, potentially nonadditive unit maps therefore receive exactly the same input from the complementary part. Formula (L) justifies the claim that the outside image remains unchanged.

Cases (i)–(iv) of Theorem 35.15 transfer correctly. Their dependency list in line 101 should also mention \((*)\), or equivalently (U1) for the singleton \(V\), which is used in case (iii). That property has already been proved, so this is an omitted dependency, not a substantive gap. These cases use ordinary-system exchanges and cancellation; they do not assume cancellation for transported rewritten equivalence.

The replacement for counting in cases (v) and (vi) is sound. For all equivalent families, including realizations,
\[
f\approx h\quad\Longrightarrow\quad
|\alpha(f)|=|\alpha(h)|.                                  \tag{C}
\]
For non-realizations this follows from \((\mathrm c_{\mathrm{full}})\) and (E); realizations all map to realizations and have \(|y'|\) members. Including realizations matters because \(F,H\) can become realizations after merging.

In case (v), formula (L) gives
\[
|\alpha(F)|=|\alpha(f)|.
\]
Using the two equivalences and (C) gives
\[
|\alpha(H)|=|\alpha(h)|.
\]
But \(h\) is obtained from \(H\) by splitting the realization class \(G=m_1+m_2\), with both parts of sum \(2u\). Lemma S.5 forces \(G=z^4\). Since both parts are groups, they are \(z^2,z^2\); equality of sums gives \(z=u\), contradicting \(h|_V=\varnothing\).

In case (vi), the corresponding argument gives
\[
|\alpha(F)|=|\alpha(f)|.
\]
Lemma S.5 forces \(N=z^4\), and the partner sums give \(z=u\). The two partner groups come from a different class of \(R\) than the class occupied by \(a=g\): their sums are \(2u\), whereas \(\sigma(g)=4u\). Thus \(N=g\) is a second occurrence of \(g\), contradicting (A).

This proves (U2) for \(V\). Its target \(V'\) satisfies (U2) by transporting restrictions through \(a_g\) and \(\alpha^{-1}\). The remaining component units and kernel bijection satisfy the conditions of (B′) exactly as in Step 7 of Theorem 33.20.

**Computational audit — numerical evidence and coverage.** I inspected the supplied programs and logs; I did not rerun the random searches or the 482-comparison census.

The following totals agree arithmetically with the supplied logs:

| Reported quantity | Audited total |
|---|---:|
| `testAD.py`, accepted random expansions | \(10{,}714+10{,}418=21{,}132\) |
| Their cases with a type-\(G\) sum collision | \(126\) |
| `testAF.py`, \(A\cong B\) cases | \(3{,}157\), including \(3\) with several realizations |
| `testAG.py`, \(A\cong B\) cases | \(189\), all with several realizations |
| `testAH.py`, random source presentations | \(1{,}761+1{,}600=3{,}361\) |
| Equal-sum, non-\(z^4\) lemma cases | \(29{,}407\) |
| Such cases with a simple-to-non-simple image | \(8{,}095\) |
| Unequal-sum controls with difference other than \(1\) | \(16{,}365\) |
| \(z^4\) controls with difference other than \(1\) | \(91{,}045\) |
| Kernel-T4a presentations with nonempty forced units | \(4{,}974\), including \(351\) with several realizations |

The following qualifications should accompany those numbers.

1. **GAP — line 46 overstates the implemented universal check.** The sentence is:

   > “Proposition S.1 held in all.”

   In `testAD.py`, lines 25–26 form
   ```python
   cls = {C for R in A.R for C in R}
   ```
   and test whether \(m\in\texttt{cls}\). This checks that \(m\) is a class of **at least one** realization, not every realization.

   Repair the test by checking `all(m in R for R in A.R)`, or describe the existing run as checking part (1), exclusion of proper type-\(G\) collisions, and the weaker class-membership conclusion. This does not affect the proved proposition.

2. **The AD sampling is narrower than Proposition S.1.** It uses \(X=\{u^3,g\}\), identity \(\psi\), common \(g\), no units, and at most 400 families. It does not test arbitrary mixed expansion sets or the non-common-\(g\) situation.

3. **The AH theorem sampling requires the designated \(u^4\) to be common.** Random targets are constructed only under that condition. The results therefore do not computationally establish the non-common kernel-T4a case covered by the proof.

4. **AH skips sources with more than 16 eligible expansion sets.** Its “smallest system of units” is the forced system returned by the pair-graph criterion. Optional systems of units are not enumerated.

5. **The AH lemma tests and theorem tests use different map samples.** Random lemma tests use at most six automorphisms of \(A\); random theorem tests use at most twelve isomorphisms \(A\to B\). The census lemma is tested in the stored direction with at most three maps; the theorem is tested in both directions with at most four maps.

6. **“Memberwise” labels need care.** The code detects whether some source simple family has a non-simple image. A positive detection certainly proves nonmemberwise behavior. In a comparison of different presentations, its absence alone does not establish memberwise behavior, because the inverse may send a simple family to a non-simple family. The reported 8,095 positive detections are valid.

7. **A minor diagnostic condition should be corrected.** In `testAH.py`, line 24 suppresses the failure message for every pure-power \(G\), rather than only \(G=z^4\). The statistics still classify other pure powers as “other,” and their supplied equal-sum rows contain no failures. Use the exact excluded condition in the diagnostic.

8. **The AC totals were not independently reproduced.** Its source confirms capped isomorphism searches and both directions, but I did not locate a corresponding saved output establishing the quoted 21 and 9 counts. They should remain attributed computational totals.

9. **Section 4 has the appropriately limited status.** The AF/AG logs support the reported 3,346 successful double-replacement cases and 192 cases with several realizations. They test only the stated common-class construction. The proposed explanation in line 75 remains a **conjecture/heuristic**, not a proved consequence.

**Independent verification — NUMERICAL.** The programs `verify.py` and `shared_checks.py` were written from multiset realizations, packing, splitting covers, and equivalence. They do not import the author's programs. Diagram isomorphisms were exhaustively enumerated using refinement and backtracking; source units were enumerated directly using (U1) and (U2). Both programs completed with exit code \(0\).

Besides Examples 35.14, S.3, and S.4, I tested the shared-pair issue using
\[
G=\{11,17,23,29\}
 =\{11,29\}+\{17,23\},
\qquad 11+29=17+23.
\]
For each \(T=11^k17\), \(k=3,4\), I compared
\[
A=(G+T,\{\sigma(G),\sigma(T)\})
\]
with its R2 replacement at \(T\). The pair \(11\cdot17\) is shared by \(G\) and \(T\).

The two comparisons have respectively 101 and 174 families, one realization on each side, and four diagram isomorphisms each. Across those maps and their inverses, all **152 equal-sum splitting/context cases** had difference exactly one. This includes the explicit context
\[
k=\{11\cdot17\}.
\]
The pure-four exception and unequal-sum failures were also reproduced.

These finite checks support the local mechanisms. The general conclusions rest on the proofs above and the cited P5 structure theorem, not on extrapolation from the samples. No network access or Lean run was used.