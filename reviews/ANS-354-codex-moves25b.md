**Confirmation referee report on `moves25b.md`**

The requested mathematical statements are **CORRECT**. The ANS-352 corrections were applied correctly. Independent computation confirms that all 20 specified rank-seven pairs admit a single move (N*), exactly 17 admit a single move (N), and none admits a local gluing. Pair 1931716/1931718 admits a single move (N) and no single move (B′).

Line references below refer to the frozen `moves25b.md`. **PROVED** denotes a complete mathematical argument using the cited [P5] results; **COMPUTER-ASSISTED** denotes exact independent finite computation; **CONJECTURAL** denotes an unproved general statement.

| Item | Verdict | Status |
|---|---|---|
| Lemma 4.4, lines 99–105 | **CORRECT** | **PROVED** |
| Corollary 4.5, line 107 | **CORRECT** | **PROVED** |
| Section 5.0: corrected representatives and diagnosed cause, lines 115–117 | **CORRECT** | **COMPUTER-ASSISTED**, with scope specified below |
| Lemma 6.3, lines 179–181 | **CORRECT** | **PROVED** |
| Lemma 6.4(3), lines 189–194 | **CORRECT** | **PROVED** |
| Theorem 6.5, lines 196–198 | **CORRECT** | **PROVED** |
| Proposition 6.6, lines 202–204 | **CORRECT** | **PROVED** |
| Remark 6.7, line 206 | **CORRECT** | **PROVED** |
| Section 7.1, lines 240–265: the requested (N), (N*) and local-gluing claims | **CORRECT** | **COMPUTER-ASSISTED** |
| Section 7.2, line 291: pair 1931716/1931718 | **CORRECT** | **COMPUTER-ASSISTED**, with the obstruction justified below |

No GAP or WRONG verdict was found among these statements.

**1. Application of the ANS-352 corrections**

**PROVED — Lemma 4.4 and Corollary 4.5.** The missing necessity argument has been incorporated correctly.

For a move witnessed by \((Y,Y',\varphi)\), a group outside \(Y\) remains a singleton after applying \(\varphi e_Y\), and decoding cannot increase its number of members. Consequently \(X_0\subseteq Y\), so (N1) is inherited.

For (N2), the only nontrivial containment is
\[
u^3\in X_0,\qquad u^3\subset u^3v\in Y.
\]
If \(\alpha\langle u^3v\rangle\) were simple, the expansion identity and rank preservation would force its member to be another T3b group. The seven-element principal ideal identifies the cube intrinsically: it is the unique rank-two element with exactly one atom below it. Thus \(\alpha\langle u^3\rangle\) would also be simple, a contradiction.

The argument for automatic (N3) is valid. If a cube mapped to a simple cube but its T3b extension mapped to a non-simple element, that image would have to be \(\langle t^3,P\rangle\), with \(P\) a pair. Its principal ideal has five or six elements, rather than seven.

This supplies necessity; Theorem 4.2 supplies sufficiency. Corollary 4.5 also correctly distinguishes canonical data, determined by \(\alpha\), from arbitrary witnessing data, which need not be unique.

**COMPUTER-ASSISTED — Section 5.0.** I independently enumerated realizations allowing singleton classes, formed the family diagrams, and evaluated their fibres for all 120 revised presentations.

The results are:

| Check | Result |
|---|---:|
| Revised presentations checked | 120 |
| All reduced and sum-free, with the stated interval cardinality | 120 |
| Presentations changed from the original list | 13 |
| Changed presentations with old \(y\cap W\ne\varnothing\) | 8 |
| Further changed presentations violating sum-freeness | 5 |
| Changed selected representatives | 7 |
| Selected replacements exactly matching ANS-352 | 7 |

For each of the 13 replacements, I also constructed a local gluing between the revised diagram and the intended old diagram obtained by retaining the original realizations without singleton classes. This checked the entire diagram and fibre partition, beyond equality of cardinalities. The 36 representatives in `table18.txt` agree with the selected representatives in the revised class list.

The diagnosed cause in line 115 is accurate. The original enumerator required every realization class to have at least two entries, while the integer-selection procedure omitted both the reducedness and sum-freeness checks. Additional realizations containing singleton classes could therefore escape its acceptance tests. The revised constructor’s initial reducedness check makes its continued use of that specialized enumerator legitimate.

I did not independently repeat the 128-bit type-hash comparisons or the larger reclassification of 1,675 forms in 471 groups mentioned in line 117.

**2. Move (N*)**

**PROVED — Lemma 6.3.** The source argument handles multiset occurrences correctly.

Suppose \(\varepsilon(g)=\{p,q\}\) occurs inside \(e_X(f)\). If its two occurrences came from different original members \(s_1,s_2\), then
\[
\{p,q\}\preceq\{s_1,s_2\}\preceq f,
\]
contradicting (B). Therefore both come from one source. An unexpanded source supplies only one occurrence, so this source was expanded, and its entire expansion is \(\varepsilon(g)\).

The three possible expansion shapes determine their original groups uniquely. Hence the source is \(g\). Two decoding patterns cannot overlap in an occurrence: either they identify the same source expansion, or one would use different sources, contradicting the preceding argument. Simultaneous decoding therefore recovers \(f\), proving injectivity.

**PROVED — Lemma 6.4(3).** Both the individual expansion steps and their composition are valid.

Write the expanded realization classes as \(g_1,\ldots,g_s\), with apexes \(u_1,\ldots,u_s\). For \(i\ne j\), condition (A) gives
\[
(g_i)_{u_j}\le1.
\]
After earlier expansions, every member other than \(g_j\) remains a subgroup of an original class other than \(g_j\). Thus the hypothesis needed to expand \(g_j\) persists.

For T2, the intersection restriction in (A) separates the expanded class from the other components. The four-element square isomorphism extends by the component product theorem.

For T3a and T3b, every other member has apex degree at most one, exactly as required by [P5, Theorem 5.2]. In the T3b case the only possible shared non-unit subgroup is \(uv\). The seven-element isomorphism fixes \(uv\), fixes every family except those containing \(u^3\) or \(u^3v\), and is \(uv\)-equivariant. The two relevant additions are
\[
\varnothing\longmapsto\langle uv\rangle,
\qquad
\langle u^2\rangle\longmapsto\langle u^2,uv\rangle.
\]
Both commute with that isomorphism. Therefore the extended R2 map is precisely the stated \(E_j\).

Finally, by (N2), every original member belonging to \(X\) is either some \(g_i\), or the cube inside a T3b class \(g_i\). It is changed by \(E_i\). No other \(E_j\) changes it or its expansion, since those groups contain \(u_j\) at most once. Original members outside \(X\) are fixed, using (N3) for the internal cubes. Consequently
\[
E_s\circ\cdots\circ E_1=e_X.
\]

Thus the weakened T3b condition permitting another class to contain \(uv\) is justified.

As supplementary **COMPUTER-ASSISTED** checks, seven explicit universal branches—including shared-\(uv\) cases and simultaneous expansions—passed injectivity, decoding, equality of expanded ideals, every ordered-pair packing comparison, and every ordering of their class expansions.

**PROVED — Theorem 6.5 and Proposition 6.6.** The substitutions for the earlier proofs are sufficient.

Lemma 6.3 supplies the global inverse required to make branch maps agree on intersections, while Lemma 6.4 supplies the branch isomorphisms and the exclusion of expanded groups from their expanded group sets.

For canonical sets, \(X_0\subseteq Y\) still holds. Conditions (A) and (B) concern each individual group and the fixed presentation, so they pass to subsets. The proof of canonical (N2) uses the expansion identity and the seven-element ideals, rather than (N1). Canonical (N3) holds for every diagram isomorphism by the argument above. The converse follows from Theorem 6.5.

Therefore testing the canonical sets is necessary and sufficient, even when a move initially has noncanonical witnessing sets.

**PROVED — Remark 6.7.** The extension of the invariant \(P_5\) to (N*) is correct.

A witnessing class \(C\) of degree at least five is outside \(X\). Its singleton maps to \(\langle\psi(C)\rangle\), so rank preservation gives
\[
|\psi(C)|=|C|.
\]
The same holds for \(E\). Expansions and decodings introduce or remove only groups of degree at most four. Together with realization matching, this preserves occurrence and nonoccurrence of the two witnessing classes.

Choose a pair \(p\subseteq C\cap E\). It is outside \(X\), and condition (a) gives
\[
\psi(p)\subseteq\psi(C),\qquad
\psi(p)\subseteq\psi(E).
\]
Its image has degree two by rank preservation. Hence the image classes still overlap in at least two entries. Applying the inverse proves the converse.

The previous invariance under the other listed moves therefore extends to the enlarged system.

**3. The 20 rank-seven pairs**

**COMPUTER-ASSISTED.** I reconstructed all 40 integer presentations from `r7pairs.txt`, independently enumerated their realizations, families, covers and evaluation fibres, and exhaustively enumerated diagram isomorphisms.

Every presentation is reduced and sum-free and has rank seven. The following counts reproduce Section 7.1 exactly:

| Pair | Interval elements | \(|D|\) | Diagram isomorphisms | Moves (N) | Moves (N*) | Local gluings |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 213 | 233 | 12 | 12 | 12 | 0 |
| 2 | 330 | 348 | 1,152 | 1,152 | 1,152 | 0 |
| 3 | 309 | 331 | 1,152 | 0 | 1,152 | 0 |
| 4 | 301 | 333 | 192 | 192 | 192 | 0 |
| 5 | 332 | 350 | 6,912 | 6,912 | 6,912 | 0 |
| 6 | 244 | 262 | 1,440 | 1,440 | 1,440 | 0 |
| 7 | 254 | 268 | 240 | 240 | 240 | 0 |
| 8 | 345 | 381 | 4,608 | 4,608 | 4,608 | 0 |
| 9 | 298 | 318 | 2,880 | 2,880 | 2,880 | 0 |
| 10 | 288 | 302 | 576 | 576 | 576 | 0 |
| 11 | 284 | 302 | 1,152 | 1,152 | 1,152 | 0 |
| 12 | 300 | 333 | 12 | 0 | 12 | 0 |
| 13 | 356 | 395 | 12 | 0 | 12 | 0 |
| 14 | 233 | 253 | 144 | 144 | 144 | 0 |
| 15 | 254 | 274 | 12 | 12 | 12 | 0 |
| 16 | 266 | 284 | 144 | 144 | 144 | 0 |
| 17 | 249 | 269 | 1,152 | 1,152 | 1,152 | 0 |
| 18 | 220 | 238 | 72 | 72 | 72 | 0 |
| 19 | 220 | 238 | 72 | 72 | 72 | 0 |
| 20 | 220 | 238 | 72 | 72 | 72 | 0 |
| **Total** | | | **22,008** | **20,832** | **22,008** | **0** |

For every isomorphism, I checked canonical admissibility, the expansion identity on every family, decoding, every cover, realization matching and the exact fibre partition. For one certificate per pair, I additionally checked condition (a), equality of expanded branch ideals, and packing preservation on every ordered pair of families.

The three pairs requiring the relaxation are precisely 3, 12 and 13. Their selected right-hand expansion sets are
\[
\begin{array}{c|l}
3&\{11^2\!\cdot16,\ 11\cdot12^2\},\\
12&\{8\cdot19^2,\ 13^2\!\cdot20\},\\
13&\{5^2\!\cdot6,\ 6^2\!\cdot9\}.
\end{array}
\]
Their left-hand sets are empty. Respectively, the apex multiplicities of \(12\), \(13\), and \(5\) are three, violating (N1) for T2. All canonical sets satisfy the relaxed conditions.

By the canonical-set necessity result, the zero counts exclude arbitrary witnessing data for a single move (N). The absence of an isomorphism preserving simple elements in both directions excludes local gluing.

I also independently confirmed the Section 6.4 count for the 117-element example: 1,440 isomorphisms, 144 moves (N), and 720 moves (N*). The remaining 720 violate (N2); they also have failures of (A) and (B) across the two sides.

**4. Pair 1931716/1931718**

**COMPUTER-ASSISTED — CORRECT.** For the displayed integer representatives, both sides have
\[
|D|=558,\qquad |[W,y]|=528,
\]
four realizations, and interval rank numbers
\[
(1,20,79,151,161,92,23,1).
\]
There are exactly 48 diagram isomorphisms. Every one is a move (N), and none is a local gluing.

A verified certificate has the stated canonical sets
\[
X=\{35^2\!\cdot272,\ 73^2\!\cdot152\},
\qquad
X'=\{26^2\!\cdot40,\ 35^2\!\cdot42\}.
\]
The complete group bijection is retained in `1931716.json`.

Independent enumeration of every nonempty submultiset of realization classes, followed by exact tests of (U1) and (U2), gives **7 units on the left and 11 on the right**, as claimed.

There is also a concise obstruction using (U1). Let
\[
g=35^2\!\cdot272.
\]
It is a class of one left realization. Another left realization contains
\[
E=35\cdot73\cdot76\cdot272
\]
and does not contain \(g\). Their intersection contains the pair \(35\cdot272\).

Suppose \(g\) were contained in a class of a unit \(U\). Applying (U1) to the realization containing \(g\) forces \(g\in U\). Applying (U1) to the realization containing \(E\), which overlaps \(g\), then forces \(U\) into that realization. This would put \(g\) there, a contradiction. Thus \(g\) is contained in no unit class.

For all 48 diagram isomorphisms, the independently computed image of \(\langle g\rangle\) is non-simple. Under (B′), however, \(g\) must lie in \(M^K\), where its image is a singleton. This excludes every candidate isomorphism.

Hence the pair is connected by one (N) and by no single (B′). This is a single-move exclusion.

**5. Reproducibility and limits**

All programs and generated evidence are in the assigned working folder:

| File | Purpose |
|---|---|
| `independent.py` | Earlier independent referee definitions, copied locally |
| `graph_iso.cpp` | Exhaustive graph-isomorphism enumerator |
| `review.py` | Rank-seven reconstruction, move checks and unit enumeration |
| `rank7_results.json`, `review.log` | Complete results and certificates |
| `corrections.py`, `corrections_results.json` | Verification of the 120 revised presentations |
| `branch_checks.py`, `branch_results.json` | Seven explicit branch checks |
| `case117_results.json` | Additional 117-element comparison |
| `final_checks.py`, `final_checks.log` | Final consistency checks |

The completed main verification can be replayed with:

```sh
c++ -O3 -std=c++17 graph_iso.cpp -o graph_iso
python3 -B review.py > review.log
python3 -B corrections.py > corrections.log
python3 -B branch_checks.py > branch_checks.log
python3 -B final_checks.py > final_checks.log
```

The author’s mathematical computation code was not imported. No network or Lean was used.

The complete rank-seven census, the other twelve comparisons in Section 7.2, the random-test totals, and the twenty positive (B′) certificates were outside this independent replay. Sufficiency of the move system in every rank remains **CONJECTURAL**, as the manuscript states.