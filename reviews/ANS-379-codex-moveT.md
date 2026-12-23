**Referee report for REQ-379: `moveT.md`**

**Verdict.** The error identified in Proposition S.1(2) is real. Example T.6 independently reproduces it, and ANS-378’s acceptance of the universal-realization clause must be withdrawn. The corrected statement is **CORRECT**. Corollary S.2, Lemma S.5, and Theorem S.6 survive the correction.

Proposition T.3, Theorem T.4, and Corollary T.5 are **CORRECT**, under the inherited reduced, positive-integer, sum-free conventions and the cited P5 structure theorem. Example T.2 and the `repl2.py` defect are also confirmed. Some computational descriptions need additional scope qualifications.

Line references to T below mean the version of the working note `moveT.md` that was submitted for this review (not included; its results are now in Section 36 of [`moves.md`](../papers/general-intervals/moves.md): T.2 is Example 36.12, T.3 is Proposition 36.5, T.4 is Theorem 36.6, T.5 is Corollary 36.7, T.6 is Example 36.9); references to S mean the note `moveS.md` that was submitted for ANS-378.

| Item | Verdict |
|---|---|
| Original S.1(2), “\(m\) is a class of every realization,” S lines 20, 35 | **WRONG** |
| Example T.6, T lines 125–127 | **CORRECT**; independently recomputed |
| Corrected S.1(2), T line 129 | **CORRECT** |
| Corollary S.2, S lines 37–39 | **CORRECT**; uses only the corrected conclusion |
| Locality supplements, T lines 10–11 | **CORRECT** |
| Lemma S.5 and Theorem S.6 | **CORRECT**; independent of the false clause |
| Computational corrections, T lines 12–15 | **CORRECT**, with further qualifications below |
| Remark T.1 and Example T.2, T lines 23–31 | **CORRECT** |
| Proposition T.3, T lines 50–60 | **CORRECT** |
| Theorem T.4, T lines 79–104 | **CORRECT**; clarify the local wording of Claim 1 |
| Corollary T.5, T lines 106–108 | **CORRECT** |
| `repl2.py` defect and proposed repair, T line 133 | **CORRECT** |

**1. Proposition S.1(2): the old conclusion is wrong**

**NUMERICAL — independent recomputation.** For
\[
W=\{2,3,4,5,9^3,11,31\},\qquad y=\{7,38,38\},
\]
I obtained exactly the two stated realizations:
\[
R_1=\{2\cdot5,\;3\cdot4\cdot31,\;9^3\cdot11\},
\]
\[
R_2=\{2\cdot5\cdot31,\;3\cdot4,\;9^3\cdot11\}.
\]
There are exactly **112 families**.

Put
\[
g=9^3\cdot11,\qquad m=3\cdot4\cdot31.
\]
Then
\[
\sigma(m)=3+4+31=38=3\cdot9+11=\sigma(g),
\]
but \(m\) is a class of \(R_1\) only. In \(R_2\), its entries occur in different classes.

The target
\[
B=(\{2,3,4,5,9^4,11,31\},\{7,18,29,38\})
\]
also has 112 families and exactly the realizations obtained by replacing \(g\) with \(\{9^2,9^2\cdot11\}\).

For \(X=\{9^3,g\}\), I checked admissibility and verified that the stated expansion is a bijection on families, preserves splitting covers, and preserves and reflects equivalence. The identity kernel map has
\[
M\setminus X=M',
\]
so its packing condition is literal multiset containment. Thus this is indeed the claimed move \((N^*)\), not merely a counterexample outside the proposition’s hypotheses.

**PROVED — location of the error.** S line 35 says:

> “The argument applies to every realization, so \(m\) is a class of each of them.”

The argument applies to every realization **having a class containing \(m\)**. Membership \(m\in M\) guarantees at least one such realization; it does not guarantee one in every realization.

Accordingly, ANS-378’s verdict on the full statement of S.1(2), and its assertion that the computational coverage gap did not affect the proved proposition, were incorrect.

**PROVED — corrected conclusion.** The replacement in T line 129 is right:
\[
t=g,\qquad
\text{every realization class containing }m\text{ equals }m.
\]

The distinction can be expressed precisely as
\[
\forall R\;\forall C\in R,\qquad m\subseteq C\Longrightarrow C=m,
\]
rather than \(\forall R,\;m\in R\).

Once \(t=g\), take any realization \(R\) with \(m\subseteq C\in R\). Here \(C\ne g\), and \(g\in R\) by hypothesis. Exchanging \(g\) and \(m\) gives the classes
\[
m,\qquad C-m+g.
\]
The latter contains \(uu\), so S.1(1) forces it to equal \(g\). Consequently \(C=m\). This proves exactly the corrected quantification.

The exclusion of the three proper type-\(g\) collisions remains valid; it is also covered by Theorem T.4 below.

**2. Consequences for S.2, S.5, and S.6**

**Corollary S.2 — CORRECT.** Its extra hypothesis excludes every other realization class with sum \(\sigma(g)\). The corrected S.1(2) suffices: a collision would force \(t=g\) and make \(m\) a class of some realization, contradicting that hypothesis. Universal occurrence of \(m\) is unnecessary.

The remaining argument is unchanged: target realizations are the expanded source realizations, and \(M'\subseteq M\), giving (C3).

**Lemma S.5 — CORRECT.** Its proof uses the normalization and isomorphism structure from P5, positivity, and sum-freeness. It does not use S.1(2).

The supplement at T line 10 supplies the right locality statement. For an R2 step at \(u\),
\[
F(f)=S_u(P_u(f))+(f-P_u(f)).
\]
Since \(G,m_1,m_2\) each contain \(u\) at most once, they contribute nothing to \(P_u\). Therefore the two alternatives have the same transformed remainder, including when copies of \(uv\) are shared. The inverse step has the corresponding locality property.

**Theorem S.6 — CORRECT.** Its proof uses S.5, source uniqueness, the relevant non-overlap statements, and the earlier component-unit construction. It does not use the false clause of S.1(2).

The supplement at T line 11 correctly supplies
\[
\alpha(f)=a_g(f|_V)+\alpha(f-f|_V).
\]
The local part consists of kernel groups and contributes no input to an original unit map. Thus an arbitrary, potentially nonadditive unit map receives the same complementary input in the two local alternatives.

Adding \((*)\), equivalently the established (U1) property for \(V=\{u^4\}\), to the dependencies of case (iii) is also correct.

**3. Proposition T.3: units do not invalidate the source argument**

**CORRECT — PROVED.**

The proof in T lines 54–60 extends S.1(1) correctly.

Suppose \(C\ne g\) is a realization class containing \(uu\). Condition (A) excludes \(g\) from that realization. Unique sources then exclude both \(uu\) and \(uuv\) from its rewritten realization. If \(C\in X\), its apex is \(u\), and its expansion contains \(uu\), contradicting source uniqueness. Hence \(C\) is unexpanded and \(uu\subsetneq C\).

The kernel reduction is valid:

- If \(C\) belonged to a unit, its overlap with \(uu\) in the rewritten realization containing \(g\) would force that unit, and hence \(C\), into that realization. Unique sources would make \(C\) an original class there, contradicting (A).
- If \(uu\) lay inside a unit member, overlap with \(C\) would force \(C\) into that unit, giving the same contradiction.

The target exchange therefore takes place among kernel groups. As in Proposition 33.14, the exchange preserves the units, and the exchanged groups \(D,E\) are kernel groups. Pulling it back gives
\[
e_X(S)=e_X(R_0)-\{C,d\}+\{uu,e'\},
\qquad d\subsetneq e'.
\]

The new \(uu\) has source \(g\); hence the previously absent \(uuv\) must be \(e'\). Its proper group \(d\) cannot be \(uu\), which was absent, so \(d=uv\).

Unique sources show that the classes in \(X\) differ only by the addition of \(g\). Comparing contents therefore gives
\[
uu+uuv=C+uv+u,
\]
hence \(C=uu\), contradicting strict containment.

This reasoning does not assume additivity or preservation of member counts by unit maps.

**4. Theorem T.4**

**CORRECT — PROVED, using the cited P5 structure theorem.**

The theorem genuinely concerns an arbitrary diagram isomorphism with a non-simple image of \(g\). No move presentation or restriction on units is used.

The preliminary exchange in T line 83 is correct. A non-type group \(m\subseteq g\) would have to be \(uv\), and the possible equalities with a type-\(g\) sum contradict positivity, distinctness, or sum-freeness. Thus \(m\) lies in a class \(C\ne g\). Exchanging \(t\) and \(m\), then applying (C1), gives
\[
C=(g-t)+m.
\]
For \(t=g\), this already proves the corrected conclusion.

For proper \(t\), the normalization argument excludes all possibilities.

**Structure, T line 85 — CORRECT.** Under (C1), \(g\) normalizes to \(\{uu,uuv\}\). Inspection of P5’s nine exceptional component types shows that the component containing these members is exceptional only when it is exactly
\[
K=\{uu,uuv\}.
\]
Its residual automorphism is the identity or the stated flip. The definitions of \(U,V,P\), and their containment relations, follow.

**Claim 1, T line 87 — CORRECT as a local statement.**

An isolated product-rule replacement cannot affect these members: either pair \(U,P\) overlaps the member \(V\).

For an inverse R2 step at \(w\), a member containing \(ww\) must be one of the two pieces of that step. If \(U=ww\), the pair \(\{U,V\}\) recombines, making \(\alpha\langle g\rangle\) simple, contrary to hypothesis.

The remaining possibility affecting the local members is precisely
\[
P=ww,\qquad V=wwx,\qquad U=wx.
\]
The only changed local normal-form families for this step are
\[
\{ww,ww\},\qquad \{ww,wwx\}.
\]
Thus the restrictions “at most one \(P\)” and “not both \(P\) and \(V\)” are necessary and sufficient for avoiding this local recombination.

The assertion about source members containing \(uv\) follows by transporting containment through the gluing: only \(ww\) and \(wwx\) are target members containing \(ww\).

For precision, replace

> “a family … is still carried along unchanged”

with

> “this inverse R2 step fixes such a family; other normalization steps may transform its complementary part.”

This is a locality clarification, not a gap in the theorem.

**NUMERICAL — the exception occurs.** I independently enumerated all diagram isomorphisms between
\[
A=(\{3^4,5^2\},\{8,14\}),\qquad
B=(\{2^4,7^2\},\{9,13\}).
\]
Both diagrams have 12 families, and there are exactly two isomorphisms. One has
\[
uu\mapsto wx,\quad uv\mapsto ww,\quad uuv\mapsto wwx,
\]
with \(u=3,v=5,w=2,x=7\), and sends \(g\) to the non-simple family \(\{wx,wwx\}\).

For this map,
\[
\{uv,uuv\}\mapsto\{wwwx\},\qquad
\{uv,uv\}\mapsto\{www\}.
\]
These exhibit both excluded local patterns.

**Claim 2, T lines 89–96 — CORRECT, including \(C=v^4u\).**

Here
\[
C=uv+m,\qquad \sigma(m)=2u.
\]
The component \(K\) is not exceptional because \(C\) overlaps \(g\). Moreover \(C\), or its surviving normalization piece, properly contains \(uv\), excluding Claim 1’s exception.

For
\[
l=\{uu,uv,m\},\quad f=\{g,m\},\quad h=\{uu,C\},
\]
the equivalence \(f\approx h\) forces equal image member counts. Locality also gives equal counts for \(\alpha(f)\) and \(\alpha(l)\). It remains to show that merging \(uv,m\) decreases the image count by one.

If \(C\) is not rewritten, it has degree at least four, so its gluing map is a colour bijection. Its image could be a newly produced piece only in shape \((3,1)\). Then
\[
C=v^3u,\qquad m=v^2,
\]
and \(2v=2u\), impossible. Hence the inverse normalization preserves this local merge.

If \(C\) is rewritten, its only possible forms are \(v^3u\) and \(v^4u\). The former is excluded as above. For the latter,
\[
m=v^3,
\]
and the local alternatives become
\[
\{ww,wwwx\},\qquad \{wx,ww,ww\}.
\]
They have two and three members. If inverse normalization recombines them, they become
\[
\{w^4x\},\qquad \{wx,www\},
\]
with one and two members. The difference remains exactly one, completing the contradiction.

**NUMERICAL — the difficult shape is nonvacuous.** Taking \(u=3,v=2\),
\[
A=(\{3^4,2^5\},\{11,11\})
\]
has the unique realization
\[
\{3^3\cdot2,\;3\cdot2^4\},
\]
satisfies (C1), and has the proper collision
\[
\sigma(3^2)=6=\sigma(2^3).
\]
It has 78 families; its designated rewriting has 115 families. I also independently recovered the unique local \(v^4u\) R2 isomorphism and both displayed two-versus-three images.

**Claim 3 and the remaining cases, T lines 98–104 — CORRECT.**

For \(t=uuu\), if \(m\) contained \(u\), deleting that \(u\) would give a non-type group of sum \(2u\), contrary to Claim 2. A singleton remainder is excluded by sum-freeness. For \(t=uuv\), the same argument deletes \(v\) from \(m\). Thus neither \(m\) nor \(C\) contains \(uv\); neither contains \(uu\), by (C1).

This justifies the common remainders \(\Lambda(m)\), \(\Lambda(C)\), including under the flip and Claim 1’s exceptional inverse step.

After cancellation of common image members, the contradictions are exactly:

| Case | Source families forced to be equivalent | Contradiction |
|---|---|---|
| \(t=uuu\), no flip | \(\{uuv,m\}\), \(\{uu,C\}\) | Different sum multisets |
| \(t=uuu\), flip | \(\{uu,uv,m\}\), \(\{uu,C\}\) | Three versus two members |
| \(t=uuv\), no flip | \(\{uu,m\}\), \(\{C\}\) | Two versus one member |
| \(t=uuv\), flip | \(\{uu,uv,m\}\), \(\{uv,C\}\) | Three versus two members |

All these families lie below the chosen realization. Cancellation is performed using ordinary target content and sum multisets, followed by the diagram isomorphism; it does not assume cancellation for an artificial rewritten equivalence.

**Corollary T.5 — CORRECT.** Condition (A) gives uniqueness of the occurrence of \(g\); T.3 supplies the rest of (C1); T.4 then applies. The non-simple-image hypothesis is essential and is correctly retained.

**5. Remark T.1 and Example T.2**

**CORRECT.** Under separation, the stated \(k=3,4\) replacement has a family-level map and preserves the diagram.

The earlier \(u^2v\) extension is **WRONG**: P5, Lemma 5.3 concerns a lower interval and does not supply compatibility with the diagram equivalence.

**NUMERICAL — independent recomputation.** For T.2 I obtained:

| Presentation | Families | Realizations |
|---|---:|---:|
| \(A=(\{7^4,10^5,23\},\{27,37,37\})\) | 84 | 1 |
| Designated \(C_1\) | 117 | 2 |

The source realization is exactly
\[
\{7^2\cdot23,\;7\cdot10^2,\;7\cdot10^3\}.
\]
The two target realizations are
\[
\{7^2,\;7^2\cdot23,\;7\cdot10^2,\;10^3\},
\]
\[
\{7^2,\;7\cdot10^2,\;7\cdot10^3,\;7\cdot23\}.
\]

No other source class overlaps \(G=7^2\cdot23\). Nevertheless
\[
\{G,10^3\}\approx\{7\cdot10^3,7\cdot23\},
\]
with common content and sums \(\{30,37\}\). Their restrictions to \(\{G\}\) are respectively
\[
\{G\},\qquad \{7\cdot23\}.
\]
These violate (U2). The difference in family counts independently proves that the diagrams are not isomorphic.

**6. Computational descriptions**

**CORRECT — T lines 12–15.** The corrections accurately describe the AD and AH programs:

- AD checks membership in the union of realization classes, not universal occurrence.
- Its sampling fixes \(X=\{u^3,g\}\), identity kernel map, common \(g\), no units, and the stated family cap.
- AH’s theorem generator requires common \(u^4\), skips sources with more than 16 eligible expansion sets, and uses the stated isomorphism caps and forced unit systems.
- Its diagnostic suppresses all pure powers, rather than just \(z^4\).
- Detecting a simple-to-non-simple image proves failure of memberwise action; failure to detect one does not establish memberwise action.
- The saved AC log contains the reported \(8+9+4=21\) cases, including nine not single \((B')\).
- The proposed explanation for intermediate presentations remains **conjecture/heuristic**.

The old suggested repair `all(m in R for R in A.R)` would test the now-refuted claim. A direct test of the corrected conclusion should instead check
```python
all(C == m for R in A.R for C in R if contains(C, m))
```
together with exclusion of proper type-\(g\) collisions.

**NUMERICAL AUDIT — saved logs, not rerun searches.** The following reported totals agree with the supplied logs:

| Quantity | Audited arithmetic |
|---|---:|
| AL unit cases | \(3,686+4,263=7,949\) |
| AL unit cases with several realizations | \(377+304=681\) |
| AL unit cases failing (C2) | \(13+9=22\) |
| AK unit cases not single \((B')\) | \(81+103=184\) |
| AM qualifying cases | \(1,312+1,272+14=2,598\) |
| AM qualifying maps | \(5,229+4,984+29=10,242\) |
| AM maps also having non-simple image of \(uuv\) | \(2,059+1,924+8=3,991\) |
| AN (C1),(C2) cases with the specified automorphism | \(144+153=297\) |
| AN controls satisfying (C1),(C2) | \(1,334+1,222=2,556\) |

Two additional coverage qualifications are needed.

**GAP — omitted skip rule in T line 64.** Both AK and AL return without testing a source when it has more than 16 eligible expansion sets (`testAK.py`, lines 14–15; `testAL.py`, lines 11–12). Add this restriction to the scope statement. Traversing all 482 comparisons does not mean testing every admissible presentation within them.

**GAP — negative factorization wording in T line 68.** AK tries at most **24** isomorphisms \(\rho:A\to Q\) through the intermediate replacement (`testAK.py`, line 26). Thus “the rest is neither a gluing nor a single \((B')\)” is established only for the tested choices of \(\rho\), unless exhaustion is separately demonstrated.

Repair the negative description to:

> “For none of the at most 24 tested intermediate isomorphisms was the remaining map a gluing or a single \((B')\).”

Positive discoveries of such a factorization remain valid.

AM’s collision classifier also checks class membership only somewhere, rather than directly checking the conditional containment conclusion. Under (C1), the exchange argument already makes that stronger conditional conclusion automatic once \(t=g\); nevertheless its implemented check should be described accurately.

These are gaps in computational coverage descriptions, not in T.3–T.5.

**7. `repl2.py`**

**CORRECT — reproduced defect and verified repair.** The published and working copies contain
```python
return contains(G,g) and g!=T((u,v)) and Counter(g)[u]>=2
```
at line 6.

For a pure power, \(v=\texttt{None}\), so constructing `T((u,v))` sorts an integer with `None`. Once (C1) passes, evaluating the type test on a subgroup of \(G\) reaches this expression and raises
```text
TypeError: '<' not supported between instances of 'NoneType' and 'int'
```

I reproduced this in the published module for the stated example
\[
W=\{3^3,5,7\},\qquad y=\{9,12\},
\]
and also for pure fourth powers. It stops the computation; it does not silently return a wrong classification.

The proposed repair is correct:
```python
return contains(G,g) and (v is None or g!=T((u,v))) and Counter(g)[u]>=2
```

Testing the repaired code in memory confirmed:

- acceptance of separated pure-cube and pure-fourth-power examples;
- rejection of a pure-fourth-power example with a (C2) collision;
- unchanged behavior on the tested \(u^3v\) and \(u^4v\) examples.

A search of the published scripts found no other program importing or referring to `repl2`; the only additional occurrence was its README entry. The earlier working uses named in T line 42 use mixed forms and are unaffected. AI and AJ contain the stated pure-power wrapper.

**Verification record.** The independent example checks used multiset realization enumeration, packing, splitting covers, and content/sum equivalence, reusing the referee’s definitions-based implementation from REQ-378. They did not import the author’s example or search programs. The defect check deliberately loaded the published `repl2.py`.

Both [check_examples.py](../scripts/general-intervals/v31/referee/ans379/check_examples.py) and [check_repl.py](../scripts/general-intervals/v31/referee/ans379/check_repl.py) completed with exit code \(0\). The random searches and full census were not rerun; their totals above are audits of saved records. No network access or Lean run was used.