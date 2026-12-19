# Referee report: REQ-284 — Incense games and partitions of multisets

All line references below refer to `paper_draft.md`. The mathematical statements and numerical tables are substantially sound. The principal formal gap is an undefined case in T5; T4 has a false intermediate equivalence that does not affect its conclusion. The presentation of prior work needs strengthening, especially for T3 and T5.

**Status conventions:** **proved** means a mathematical argument is supplied; **numerical** means an exact finite computation in the stated range; bibliographical conclusions are limited to the sources actually consulted. No novelty claim is made.

## 1. Summary of verdicts

| Item | Lines | Verdict | Finding |
|---|---:|---|---|
| Lemma 4.1 | 118–122 | **CORRECT** | The sorted-capacity criterion is necessary and sufficient. |
| T1 | 124–129 | **CORRECT** | The labelled-product generating function correctly handles trials and removal under the stated full-support sampling model. |
| Corollary 4.2 | 131–134 | **CORRECT** | All three specializations follow, including the free-action argument when all multiplicities are positive. |
| T2, parts 1–5 | 158–178 | **CORRECT** | Surjectivity, fibres, order identification, both lifting statements, and the prime-power interval are valid. |
| T3 | 188–198 | **CORRECT** | Independent row and column permutations classify the simultaneous position-permutation orbits. This construction has direct prior literature. |
| T4 | 202–224 | **CORRECT statement; local proof correction required** | Both strict improvement moves are valid. At line 218, \(r^*=1\iff k=1\) is false when \(n=1<k\). |
| Corollary 7.2 | 228 | **CORRECT mathematically** | All three probabilities are reproduced. The chapter-name identification remains a cultural-source attribution. |
| T5 | 254–261 | **GAP, repaired below** | For general \(b\), terms with \(s_i>b_i\) invoke an undefined \(e_{b_i-s_i}\). The random-answer model also requires a nonempty answer set. |
| Expectation and weighted extension | 263, 272–274 | **CORRECT with qualifications** | The expectation formula assumes \(n>0\); a separate variable per kind gives additive weighted scores. |
| Proposition 9.1 | 278–280 | **CORRECT** | Equal capacities give an intersection of an upper set and a lower set. |
| Required numerical tables | 138–146, 196, 232–249, 267–296 | **CORRECT in the specified models** | Independent enumeration reproduces the answer counts, all 52 Genji probabilities, both hit distributions, orbit counts, convexity table, and all displayed Möbius values. |
| Rules-to-model correspondence | 59–108, 150 | **GAP in exposition** | Resolve the conflicting trial description, distinguish physical guest incense from first-appearance labels, and specify the random-answer experiment. |
| Prior-work assessment | 300–332 | **GAP** | T1 uses standard labelled enumeration; T3 has an explicit matrix construction in prior literature; T5 specializes classical rook theory. |
| Optional strengthening | Section 6 below | **PROVED; numerically checked** | A finite generating function computes the equal-capacity Möbius numbers. |

## 2. Gaps, repairs, and proof audit

### 2.1 Model, Lemma 4.1, T1, and Corollary 4.2

| Passage | Verdict | Reason |
|---|---|---|
| Lines 81–87: plays and answer classes | **CORRECT** | The classes are ambient orbits in \(K^n\), and an answer is possible when its class contains a feasible word. |
| Line 122: sufficient direction of Lemma 4.1 | **CORRECT** | Assigning the \(i\)-th largest block to the \(i\)-th largest capacity gives the required injection. |
| Line 122: necessary direction | **CORRECT** | The \(i\) largest blocks require \(i\) distinct capacities at least \(\lambda_i\), hence \(\gamma_i\ge\lambda_i\). |
| Line 129: decomposition of an answer | **CORRECT** | The labelled positions and their named word, together with the partition of the remaining positions, determine exactly one answer class. |
| Line 129: feasibility conditions | **CORRECT** | Labelled multiplicities must fit their individual capacities; unlabelled blocks must admit an injective assignment to the remaining kinds. These choices use disjoint kinds. |
| Line 129: multiplication of EGFs | **CORRECT** | The labelled product allocates the position labels between these structures and produces the factor \(n!\). |
| Line 132: complete-content formula | **CORRECT** | On words using every kind, the subgroup permuting unlabelled kinds of equal multiplicity acts freely. Every equivalence between two words of this content belongs to that subgroup. |
| Line 133: equal capacities | **CORRECT** | Feasibility is exactly “at most \(k\) blocks, each of size at most \(c\).” |
| Line 134: all kinds labelled | **CORRECT** | Each named kind contributes \(e_{m_i}(x)\). |

Two clarifications would improve the statement.

First, when unlabelled capacities are unequal, arbitrary renamings need not preserve the feasible-word set. The current ambient-orbit definition is correct; do not replace it by an action on feasible words without qualification.

Second, give an explicit expression for the otherwise implicitly defined \(F_\gamma\). If \(d_j(\lambda)\) is the multiplicity of the part \(j\), then

\[
F_\gamma(x)
=
\sum_{\lambda\text{ fits }\gamma}
\frac{x^{|\lambda|}}
{\displaystyle\prod_i\lambda_i!\prod_{j\ge1}d_j(\lambda)!}.
\]

The empty partition contributes \(1\). This follows by ordering the positions into blocks and dividing by internal block permutations and permutations of equal-sized blocks.

For equal capacities this simplifies to

\[
F_{(c^k)}(x)=e_k\!\left(e_c(x)-1\right).
\]

The conventions also give \(A(m,0,L)=1\). Zero capacities may be retained in T1; Corollary 4.2(1) already avoids the free-action issue caused by unused kinds by assuming positive multiplicities.

### 2.2 T2: the quotient really is a poset isomorphism

| Statement and proof | Verdict | Reason |
|---|---|---|
| Part 1, lines 165 and 172: surjectivity | **CORRECT** | Splitting each colour class into the prescribed coordinate counts constructs a preimage. Nonzero vectors give nonempty blocks. |
| Part 1: monotonicity | **CORRECT** | Content vectors add under disjoint unions. |
| Part 2, lines 166 and 173: fibres are orbits | **CORRECT** | Matching equal content vectors, then matching positions separately within each colour, constructs the required colour-preserving permutation. |
| Part 3, lines 167 and 174: lifting below every coarse representative | **CORRECT** | The given grouping of vectors can be realized inside each specified coarse block, colour by colour. |
| Part 3: lifting above every fine representative | **CORRECT** | Transport one comparable pair by a colour-preserving permutation carrying its fine member to the requested representative. |
| Part 3: equality of orders | **CORRECT** | Monotonicity gives one implication and lifting gives the other. Thus the existential orbit relation is a partial order. |
| Part 4, lines 168 and 175 | **CORRECT** | The vectors \(m_i e_i\) force precisely the whole colour classes as blocks. |
| Part 5, lines 169 and 176 | **CORRECT** | Refinement of \(\ker w\) means monochromatic blocks. Splitting each colour class independently gives the product of integer-partition refinement posets. |
| Edge cases, line 178 | **CORRECT** | One colour gives integer partitions; all multiplicities one gives the ordinary partition lattice. |

**Notation repair.** In Section 3, \(m\) denotes capacities before the main draw; in Section 5 it denotes the content of the actual word. These differ when packets are removed. Rename the Section 5 content \(a\), or explicitly announce the change. For a draw with actual content \(a\), the quotient is

\[
\Pi_n\big/\prod_i S_{a_i},
\]

with zero coordinates omitted.

The qualification at line 184 is essential: a diagram is an element of \(\Pi_n\), while its image in \(V_a\) generally forgets information. The quotient is not an injective encoding of every guest diagram.

### 2.3 T3: intersection matrices

Every step at lines 190–194 is **CORRECT**:

1. Position permutations preserve all intersection cardinalities.
2. Reordering blocks changes only row and column order.
3. Equal matrices after reindexing permit bijections between corresponding cells.
4. The union of the cellwise bijections is a permutation carrying both partitions simultaneously.
5. Any nonnegative matrix with no zero row or column is realized by disjoint cells of the specified sizes.
6. Zero padding and deletion give the stated equivalence with \(n\times n\) matrices.
7. Columns are multiset blocks, while rows are the underlying kinds; renaming rows gives multiset-partition isomorphism.
8. An invariant scoring rule therefore factors through these classes.

Keep truth and answer distinguished: **transposition is not an additional equivalence**.

The final sentence of line 194, “This is how T3 refines T2,” is potentially misleading. T3 introduces an additional forgetting of kind names. “This relates T3 to T2” would be more precise.

### 2.4 T4: maximization and uniqueness

The ordered-draw count at lines 202–206 is **CORRECT**. For a specified partition, its blocks are distinguishable by their position sets, so assigning distinct kinds contributes \(k^{\underline r}\), without division by multiplicities of block sizes.

The proof audit is:

| Passage | Verdict | Reason |
|---|---|---|
| Line 210: feasibility of the balanced type | **CORRECT** | Either every part is one, or \(r^*=k\) and \(\lceil n/k\rceil\le c\). |
| Lines 212–214: splitting | **CORRECT** | The ratio is \((k-r)c/(c-a+1)>1\), because \(k-r\ge1\) and \(2\le a\le c\). |
| Lines 215–216: balancing | **CORRECT** | The ratio is \((c-b)/(c-a+1)>1\) when \(a\ge b+2\). |
| Line 218: exclusion of every other feasible type | **CORRECT** | A type with too few blocks admits a split; one with the maximum block count but unequal parts admits a balancing move. |
| Line 218: final equivalence concerning \(r^*=1\) | **WRONG locally; readily repaired** | It overlooks \(n=1\). |
| Lines 220–224: listed boundary cases | **CORRECT** | They agree with the repaired proof. |

The incorrect text is:

> “\(r^*=1\), i.e. \(k=1\) (since \(n\ge1\)).”

The counterexample is \(n=1,\ k=2,\ c=1\): \(r^*=1\), but \(k\ne1\).

Replace it by

\[
r^*=1\iff n=1\ \text{or}\ k=1.
\]

The case \(n=1\) is already included in \(n\le k\), so the theorem’s final uniqueness criterion remains correct.

For completeness, a type determines only one set partition exactly when it is \((n)\) or \((1^n)\). Otherwise there is a nonsingleton block and an element outside it; exchanging an element of that block with the outside element changes the partition while preserving its type.

**Clarify the objective.** Equation (7.1) is the probability of **one specified diagram**, not the probability of the entire type. The latter is

\[
\Pr(\operatorname{type}(\Pi)=\lambda)
=
\frac{n!}{\prod_i\lambda_i!\prod_j d_j(\lambda)!}\,
P(\pi).
\]

For Genji-kō the most probable individual diagram is all-different, but the most probable type is \((2,1,1,1)\). The existing probability table already demonstrates this distinction.

The requested boundaries are covered as follows:

- \(c=1\): only the all-different diagram is possible.
- \(k=1\): only the all-equal diagram is possible.
- \(n>k\ge2\): the maximizing type is unique, but multiple diagrams have that type.
- \(n=kc\): every possible diagram has type \((c^k)\), and all have probability
  \[
  \frac{k!(c!)^k}{(kc)!}.
  \]
  There is a unique diagram precisely when \(k=1\) or \(c=1\).

### 2.5 T5: missing conventions and repaired statement

The inclusion–exclusion argument is correct, but the bounded-content statement is not fully defined.

At line 118, \(e_c\) is defined only for \(c\ge0\). At lines 258–259, the sum includes \(s\le m\) even when \(s_i>b_i\), producing \(e_{b_i-s_i}\) with a negative index.

For example, let

\[
w=(1,1),\qquad m=(2,0),\qquad b=(1,1).
\]

The answer set consists of \(12\) and \(21\), both with one hit, so its hit polynomial is \(2y\). The draft’s term \(s=(2,0)\) nevertheless invokes \(e_{-1}\).

**Repair.** For the bounded-content case, use

\[
\sum_{\tau\in\mathcal A^{\le b}}y^{h(\tau)}
=
\sum_{0\le s\le\min(m,b)}
\left(\prod_i\binom{m_i}{s_i}\right)
(y-1)^{|s|}
(n-|s|)!\,[x^{n-|s|}]
\prod_i e_{b_i-s_i}(x).
\]

Alternatively, retain the original summation range and define \(e_d(x)=0\) for \(d<0\).

Also specify:

- \(m,b\) are nonnegative integer vectors and \(n=|m|\);
- \(|b|\ge n\) when a uniform random bounded-content answer is discussed;
- \(R(s)\) counts answers agreeing **at least** on the selected positions, allowing additional hits;
- coefficients of the hit polynomial are divided by \(|\mathcal A|\) to obtain probabilities.

The fixed-content formula is already well-defined. At line 261, the subset expansion, exchange of finite sums, completion count, and factor \(\prod_i\binom{m_i}{s_i}\) are all **CORRECT**.

The expectation at line 263 is correct for \(n>0\). For \(n=0\), define the hit count to be zero instead of using the displayed quotient.

The weighted extension at line 274 is correct for additive weights: first replace \((y-1)^{|s|}\) by \(\prod_i(y_i-1)^{s_i}\), then substitute \(y_i=y^{a_i}\) for the desired integer weights.

### 2.6 Proposition 9.1 and the convexity assertions

Proposition 9.1 is **CORRECT**. Under refinement, the block-count condition is upward closed and the block-size condition is downward closed. Their intersection is order-convex.

For \(n\ge1\), containing all of \(\Pi_n\) requires the discrete partition and the one-block partition, hence \(k\ge n\) and \(c\ge n\); these conditions are also sufficient.

The type-based criterion at line 282 is also correct. If a forbidden type has feasible refinements and coarsenings represented using different middle partitions, a position permutation identifying those middle partitions transports one endpoint and produces an actual chain.

The assertion that no counterexample exists for \(n\le3\) can be **proved**, rather than left solely computational. For \(n\le2\), there is no three-element strict chain. For \(n=3\), such a chain must have the discrete and indiscrete partitions as endpoints. Their feasibility requires at least three positive capacities, one at least three; those capacities also accommodate every middle partition of type \((2,1)\).

## 3. Independent recomputations: values and commands

All programs use only the Python standard library. No author program was read, imported, or executed. Computations were run serially.

The independent files are:

- `referee_check.py`: bounded words, physical packet draws, partition orbits, convexity, and the defining Möbius recurrence.
- `referee_supplement.py`: additional theorem checks, exact entropy bounds, and the optional Möbius generating function.

**Environment limitation.** The probability command attempted `nice -n 15`. The environment printed `nice: setpriority: Operation not permitted`; the same invocation nevertheless ran the enumeration and exited successfully. No priority-change workaround or retry was attempted.

### 3.1 Possible answers for every rules-table row

Command:

```sh
python3 referee_check.py games
```

| Rules-table row | Independently counted possible answers |
|---|---:|
| Genji-kō | 52 |
| Keizu-kō | 15 |
| Sanshu-kō | 5 |
| Jitchū-kō, no trial | 2,800 |
| Jitchū-kō with trials | 16,800 |
| Kurabe-uma-kō A | 218,400 |
| Kurabe-uma-kō B | 218,400 |
| Kiku-awase-kō | 14 |
| Uji-yama-kō | 5 |
| Kotori-kō | 11 |
| Kagetsu-kō | **Underdetermined by the stated rules** |

For Kagetsu-kō, conditional on burning \(n\) of the six remaining distinct kinds, with no supplementary incense, the program gives:

| \(n\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Answers | 1 | 6 | 30 | 120 | 360 | 720 | 720 |

These are conditional mathematical counts, not a determination of the historical rules.

The same command independently verifies:

- **Kotori-kō:** 3,000 equally weighted exchange-and-order outcomes; the all-different diagram has probability \(1/5\), and each of the ten one-pair diagrams has probability \(2/25\).
- **Kiku-awase-kō:** white-incense counts \(1,2,3\) occur in \(3,9,3\) of the 15 four-packet subsets, giving \(1/5,3/5,1/5\).
- **Kurabe-uma-kō:** of 66 removed pairs, 12 have the same kind and 54 have different kinds; the former probability is \(2/11\).

### 3.2 All 52 Genji-kō probabilities

Executed command:

```sh
nice -n 15 python3 referee_check.py probabilities > referee_probabilities.txt
```

The enumeration uses distinguishable packets and directly traverses all **6,375,600 ordered draws**, then records the equality pattern. It does not obtain these probabilities from equation (7.1).

| Type | Number of diagrams | Physical draws per diagram | Probability per diagram | Probability of type |
|---|---:|---:|---:|---:|
| \((1^5)\) | 1 | 375,000 | \(625/10626\) | \(625/10626\) |
| \((2,1,1,1)\) | 10 | 300,000 | \(250/5313\) | \(2500/5313\) |
| \((2,2,1)\) | 15 | 120,000 | \(100/5313\) | \(500/1771\) |
| \((3,1,1)\) | 10 | 90,000 | \(25/1771\) | \(250/1771\) |
| \((3,2)\) | 10 | 24,000 | \(20/5313\) | \(200/5313\) |
| \((4,1)\) | 5 | 12,000 | \(10/5313\) | \(50/5313\) |
| \((5)\) | 1 | 600 | \(1/10626\) | \(1/10626\) |

For an explicit listing of every figure, encode its blocks by first appearance: equal digits mean equal incense, and new digits appear in increasing order. The following command groups the saved physical-enumeration output:

```sh
python3 referee_supplement.py figure_groups
```

```text
625/10626:
12345

250/5313:
11234, 12134, 12234, 12314, 12324, 12334, 12341, 12342, 12343, 12344

100/5313:
11223, 11232, 11233, 12123, 12132, 12133, 12213, 12231, 12233,
12312, 12313, 12321, 12323, 12331, 12332

25/1771:
11123, 11213, 11231, 12113, 12131, 12223, 12232, 12311, 12322, 12333

20/5313:
11122, 11212, 11221, 11222, 12112, 12121, 12122, 12211, 12212, 12221

10/5313:
11112, 11121, 11211, 12111, 12222

1/10626:
11111
```

The same physical enumeration gives the stated probabilities for the smaller games:

| Game | Type probabilities per individual diagram |
|---|---|
| Sanshu-kō | \((1^3):9/28;\ (2,1):3/14;\ (3):1/28\) |
| Keizu-kō | \((1^4):64/455;\ (2,1,1):48/455;\ (2,2):18/455;\ (3,1):12/455;\ (4):1/455\) |

The Genji collision probability is exactly

\[
\sum_\pi P(\pi)^2=\frac{622271}{18818646}.
\]

The entropy approximation was checked using rational bounds for logarithms:

```sh
python3 referee_supplement.py entropy
```

Output:

```text
Genji_entropy_certified_bounds 1297679/250000 5190717/1000000
log2_52_certified_bounds 5700439/1000000 142511/25000
```

Thus the draft’s rounded values, \(5.191\) and \(5.700\) bits, are correct.

### 3.3 Hit distributions for content \((3,3,3,1)\)

Command:

```sh
python3 referee_check.py hits
```

The program enumerates answer words and compares their positions directly with a fixed true word.

| Hits | Fixed content \((3,3,3,1)\) | Content bounded by \((3,3,3,3)\) |
|---:|---:|---:|
| 0 | 720 | 13,428 |
| 1 | 2,540 | 41,609 |
| 2 | 4,167 | 60,129 |
| 3 | 4,284 | 53,214 |
| 4 | 3,000 | 31,746 |
| 5 | 1,404 | 13,266 |
| 6 | 540 | 4,026 |
| 7 | 108 | 846 |
| 8 | 36 | 126 |
| 9 | 0 | 9 |
| 10 | 1 | 1 |
| **Total** | **16,800** | **218,400** |
| **Expected hits** | **\(14/5\)** | **\(5/2\)** |

Both rows of Table 8.1 are correct. Divide each column by its total for the probability distribution.

The command also confirms the T5 domain example: the two words with capacities \((1,1)\), compared with the true word \((1,1)\), each have one hit.

### 3.4 Relative-position orbit counts

Command:

```sh
python3 referee_check.py orbits
```

This enumerates all ordered pairs of set partitions and their orbits under simultaneous permutations of positions.

| \(n\) | Set partitions | Ordered pairs covered | Orbits |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 4 | 4 |
| 3 | 5 | 25 | 10 |
| 4 | 15 | 225 | 33 |
| 5 | 52 | 2,704 | 91 |
| 6 | 203 | 41,209 | 298 |

The requested sequence is reproduced exactly:

\[
1,\ 4,\ 10,\ 33,\ 91,\ 298.
\]

### 3.5 Convexity counterexample and table

Command:

```sh
python3 referee_check.py convexity
```

For \(n=4\), capacities \((4,1,1)\), the program finds \(|F|=11\) and confirms

\[
12|3|4\;<\;12|34\;<\;1234
\]

with membership flags

```text
[True, False, True]
```

It also independently reproduces the entire displayed capacity-list table. Feasibility is tested by assigning distinct kinds to blocks; coarsening is generated by grouping blocks.

| \(n\) | Capacity lists tested | Nonconvex |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 4 | 0 |
| 3 | 16 | 0 |
| 4 | 63 | 2 |
| 5 | 240 | 5 |
| 6 | 905 | 56 |
| 7 | 3,402 | 115 |
| 8 | 12,825 | 581 |
| 9 | 48,553 | 1,525 |

The range is exactly the draft’s convention: positive capacity lists with at most \(n\) entries, each at most \(n\), and total at least \(n\).

### 3.6 Möbius table

Command:

```sh
python3 referee_check.py mobius
```

The feasible partitions are obtained from bounded words. The program then takes their union with the **actual** bottom and top of \(\Pi_5\), without duplicating either endpoint, and uses

\[
\mu(\hat0,\hat0)=1,\qquad
\mu(\hat0,y)=-\sum_{x<y}\mu(\hat0,x).
\]

| \((k,c)\) | \(|F|\) | \(\mu_P(\hat0,\hat1)\) |
|---|---:|---:|
| \((2,3)\) | 10 | 9 |
| \((2,4)\) | 15 | 14 |
| \((3,2)\) | 15 | 14 |
| \((3,3)\) | 35 | \(-6\) |
| \((3,4)\) | 40 | \(-36\) |
| \((4,2)\) | 25 | \(-6\) |
| \((4,3)\) | 45 | \(-6\) |
| \((4,4)\) | 50 | 24 |
| \((5,2)\) | 26 | \(-6\) |
| \((5,3)\) | 46 | \(-6\) |
| \((5,5)\) | 52 | 24 |

Every displayed entry agrees.

### 3.7 Additional finite checks

| Command | Exact verification range and result |
|---|---|
| `python3 referee_supplement.py t1` | **2,973 cases passed:** \(k=0,\ldots,3\); each capacity \(0,\ldots,3\); \(0\le n\le\min(|m|,6)\); every trial subset. |
| `python3 referee_supplement.py quotient` | **29 content types passed:** every positive integer-partition content of total \(1,\ldots,6\). All five T2 assertions and both lifting directions were checked; 473,436 partition pairs were considered. |
| `python3 referee_check.py extremum` | **83 cases passed:** \(1\le k,c\le4\), \(1\le n\le\min(kc,8)\). Probabilities were constructed by counting available physical choices successively. |
| `python3 referee_supplement.py optional_formula` | **90 cases passed:** \(2\le n\le6\), \(1\le k,c\le n\), comparing the formula in Section 6 with the defining Möbius recurrence. |

The extremum command additionally prints:

| \((k,c,n)\) | Maximizing type | Number of maximizing diagrams | Probability each |
|---|---|---:|---:|
| \((2,1,1)\) | \((1)\) | 1 | 1 |
| \((4,1,3)\) | \((1,1,1)\) | 1 | 1 |
| \((1,4,3)\) | \((3)\) | 1 | 1 |
| \((2,3,4)\) | \((2,2)\) | 3 | \(1/5\) |
| \((2,2,4)\) | \((2,2)\) | 3 | \(1/3\) |

These are independent verification ranges, not a certification that the author’s separately reported test runs were executed as described.

## 4. Known results and references actually consulted

The indicated passages were consulted; this does not mean that every cited book or paper was read in full.

### T1: standard labelled enumeration and matching

The product of EGFs is the standard labelled-product construction. Restricted set partitions are also standard: restricting block sizes to \(1,\ldots,c\) and their number to \(0,\ldots,k\) gives \(e_k(e_c(x)-1)\). These constructions appear in Flajolet and Sedgewick, *Analytic Combinatorics*, Theorem II.1 and Proposition II.2, printed pages 103 and 110–111. The unequal-capacity and trial combination should be described as an application of this machinery. [Flajolet–Sedgewick](https://ac.cs.princeton.edu/home/AC.pdf)

Lemma 4.1 is also a nested-neighborhood instance of Hall’s matching criterion: larger blocks have smaller eligible-capacity neighborhoods, so the prefix inequalities suffice. A source actually consulted for Hall’s criterion is Goemans’s matching notes, Section 1.1.1, Theorem 1.5, page 6. [Goemans](https://math.mit.edu/~goemans/18453S17/matching-notes.pdf)

These sources do not establish that the specific incense-game counts have previously appeared. They do establish that the underlying enumeration tools are standard.

### T2: explicitly known as a quotient of the partition lattice

Babson and Hersh explicitly describe the Young-subgroup action and its quotient as multiset partitions under refinement in Section 5, printed pages 12–13. The hook-shaped hypothesis concerns their subsequent topological results, not the general quotient identification. The reference can be completed as:

E. Babson and P. Hersh, *Discrete Morse functions from lexicographic orders*, **Transactions of the American Mathematical Society 357** (2005), 509–534. [Paper](https://arxiv.org/pdf/math/0311265), [author bibliography](https://pages.uoregon.edu/plhersh/papers.html)

Ziegler’s paper is *On the poset of partitions of an integer*, **Journal of Combinatorial Theory, Series A 42**(2) (1986), 215–222. Only its indexed abstract was available in this review; the full text was not read. It supports attribution of the study of integer-partition refinement, not a claim that Ziegler originated the general multiset quotient. [Ziegler](https://doi.org/10.1016/0097-3165(86)90092-0)

The prime-factor notation is a useful application of unique factorization, rather than a new identification.

### T3: prior intersection-matrix construction

There is a direct reference beyond the OEIS. Duchamp, Blasiak, Horzela, Penson, and Solomon, *Feynman graphs and related Hopf algebras*, Section 2.4, pages 6–8, associate pairs of set partitions to intersection matrices, realize every packed matrix, and pass to independent row and column permutations when block orders are forgotten. They also describe the corresponding bipartite multigraph representation. Retain the draft’s short cellwise proof, but cite this construction. [Duchamp et al.](https://arxiv.org/pdf/cs/0510041)

OEIS A007716 explicitly gives both the nonnegative-matrix and non-isomorphic-multiset-partition descriptions. Its offset is zero; the requested list is its terms for \(n=1,\ldots,6\). [OEIS A007716](https://oeis.org/A007716)

Thus line 313 should distinguish the application to scoring incense games from the already known relative-position representation.

### T4: finite exchangeable partitions and log-concave weights

The sampling law is naturally a **finite exchangeable partition induced by sampling without replacement**. The labelled occupancy counts are multivariate hypergeometric:

\[
\Pr(A=a)=\frac{\prod_i\binom c{a_i}}{\binom{kc}n}.
\]

Pitman’s *Combinatorial Stochastic Processes*, Section 2.1, Proposition 2.1 and equation (2.7), treats sampling-without-replacement constructions and explicitly distinguishes the probability of a particular partition from the distribution of its block sizes. Apply the construction to the full population and restrict to the first \(n\) positions. [Pitman](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf)

The fixed-block-count balancing argument belongs to a broader theory. Lee and Sang, *Why the Rich Get Richer? On the Balancedness of Random Partition Models*, Definitions 2.3 and 3.1 and Theorem 3.2, relate balance preference to log-concavity of Gibbs weights. Here one can use

\[
W_s=\frac{c^{\underline s}}{c^s},
\qquad
V_{n,r}=\frac{c^n k^{\underline r}}{(kc)^{\underline n}}.
\]

Their framework supplies the fixed-\(r\) comparison. The draft should retain its explicit strict inequalities, splitting argument across different \(r\), and uniqueness analysis. [Lee–Sang](https://proceedings.mlr.press/v162/lee22j/lee22j.pdf)

I did not locate the complete T4 extremum statement in these sources. That is not evidence of novelty. “Ewens-like” is an analogy; the precise model here is finite-population sampling without replacement.

### T5: classical hit polynomials and multiset rencontres

The appropriate standard framework is rook theory. Haglund, Ono, and Wagner give the hit-polynomial identity

\[
T(y;A)=\sum_{j=0}^n r_j(A)(n-j)!(y-1)^j
\]

and its interpretation in Section 1, page 2. [Haglund–Ono–Wagner](https://www2.math.upenn.edu/~jhaglund/preprints/how.pdf)

For fixed answer content \(a\), distinguish the copies of each answer letter and use a board consisting of disjoint rectangles of sizes \(m_i\times a_i\). Selecting \(s_i\) rooks in rectangle \(i\) contributes

\[
\binom{m_i}{s_i}\binom{a_i}{s_i}s_i!.
\]

Divide the hit polynomial by \(\prod_i a_i!\) to forget the distinctions between equal answer letters. This gives the draft’s completion factor. Taking \(a=m\) yields its fixed-content formula; summing over feasible \(a\le b\) yields the capped formula.

Accordingly, T5 is a specialization of classical hit-polynomial inclusion–exclusion. The jitchū-kō tables are an application.

### Historical mathematics and the other OEIS references

Dou, Hwang, and Li support the draft’s historical mathematical account in Sections 1.2–1.3, 2.1–2.2, and 5.1–5.2: Matsunaga’s computation using first-kind Stirling numbers, Arima’s work, the fixed-type count, and the later local limit theorems. The Edo-period originals were not independently inspected in this review. [Dou–Hwang–Li](https://arxiv.org/pdf/2110.01156)

The indexed A102356 entry attributes the maximizing-type problem to Knuth, Section 7.2.1.5, Problem 66. The sequence records the **maximum number of set partitions of one type**, rather than the maximizing type itself or the maximizer in T4. Since Knuth was not read directly here, use “According to OEIS A102356…” for that attribution. [OEIS A102356](https://oeis.org/A102356)

The indexed A000110 entry includes a Genji-kō link, consistent with the draft’s statement. [OEIS A000110](https://oeis.org/A000110/internal)

**Search scope.** Searches were performed on **2026-12-19 JST**. They included the cited arXiv papers and OEIS entries, Japanese searches for Genji-kō probabilities and the specific jitchū-kō counts, English searches for Genji/incense probabilities, and the query `incense OR kumiko OR Genji` against issues in `the-omega-institute/trureturing` and pull requests in `lefttosolve2/open-math-agents`. The two GitHub searches returned no matches. This is a limited search record, not a priority determination. No MathOverflow or Stack Exchange pages were consulted.

## 5. Rules-table and wording remarks

1. **Trial packet bookkeeping must be consistent.**  
   At line 65, the listed preparation has thirteen packets. Three trials leave ten packets, as modelled. Four trials would leave nine, because the sole guest packet would also be consumed. The contradictory “four kinds” wording cannot be adopted alongside the existing preparation and main-round count. State explicitly that the model follows the three-trial table.

2. **The introduction’s twelve packets are post-trial packets.**  
   Line 33 says twelve packets are “prepared” for kurabe-uma-kō. The rules table lists fifteen or sixteen prepared packets, with twelve remaining after trials. Replace this by “twelve packets remain for the main round.”

3. **First-appearance names and physical guest incense are different notions.**  
   Lines 64 and 104 assign the fourth new kind the symbol 客. That symbol need not be the physical singleton incense. If the singleton appears first, it receives the first relative label, while the fourth kind encountered can occur three times. The count 2,800 remains correct for feasible equality patterns, but a scoring discussion must identify which meaning of 客 is intended. The quoted scoring phrase also concerns an unsettled interpretation; it does not establish a weight attached to the singleton scent.

4. **Possible answers are not automatically all admissible submissions.**  
   The distinction made at line 150 is useful and should be applied consistently. In particular, the no-trial count 2,800 counts feasible true patterns. The claim that arbitrary submitted cards encode “exactly \(\ker w\)” should instead refer to a **correct** card sequence.

5. **Uniform words and shuffled physical cards give different random-answer laws.**  
   T5 explicitly chooses a uniform answer word, so Table 8.1 is correct. It should not be described as the result of uniformly shuffling twelve distinguishable cards and taking ten. The command `python3 referee_check.py hits` gives, for the latter experiment:

   ```text
   uniform_physical_cards total 239500800 full_hit_outcomes 648
   full_hit_probability 1/369600
   ```

   This differs from \(1/218400\), the full-hit probability under uniform bounded words.

6. **Kotori-kō’s probabilities require the stated extra randomization.**  
   Its eleven possible patterns follow from the exchange model. The probabilities \(1/5\) and \(2/25\) additionally use independent uniform packet choices for the exchange and uniform ordering of the burned group. Preserve these as modelling assumptions.

7. **Kiku-awase-kō’s “true annotation” is not a random guest’s annotation.**  
   Line 248 is correct for the true draw. Under uniform choice among the fourteen answer words, `games` instead counts \(4,6,4\) words with one, two, or three white-incense entries. Specify which annotation distribution is being discussed.

8. **Kagetsu-kō remains genuinely underdetermined.**  
   Neither the number of main burnings nor the supplementary guest-incense mechanism is fixed. The conditional counts in Section 3 do not resolve this. Retain the uncertainty rather than inserting a definitive answer count.

9. **Position-invariant scoring is an assumption.**  
   T3 classifies scoring rules satisfying simultaneous position invariance. It does not prove that historical scores satisfy that condition; a score depending on temporal order or special positions may not.

10. **Narrow unsupported generalizations.**  
    Replace “Usually” and “Most kumikō differ…” at lines 11 and 31 with statements about the examples studied. “Eleven game descriptions or variants” is more precise than “eleven kumikō.” At line 108, \((m,n,L)\) retains the main-round information used by this model, not every detail of a structural formula, such as trial order. At line 324, maximum entropy is a proposed mathematical design criterion; it does not by itself establish perceptual difficulty.

The cultural sources were not independently authenticated in this review. In particular, the modern transcription’s statement about school practice should remain attributed to that text, not generalized into a claim about all periods or present-day schools.

## 6. Optional strengthening: a finite generating function for the Möbius numbers

The following supplies a formula for the equal-capacity posets of Section 9. It is derived from standard Möbius and labelled-set identities; no originality claim is made.

**Theorem [proved].** Let \(n\ge2\), \(k,c\ge1\), and let

\[
F_{n;k,c}
=
\{\pi\in\Pi_n:\ |\pi|\le k,\ \text{every block has size at most }c\}.
\]

Use refinement order and define

\[
P_{n;k,c}=F_{n;k,c}\cup\{\hat0,\hat1\},
\]

where the endpoints are the actual endpoints of \(\Pi_n\), included only once. Put \(h=\min(k,n-1)\), and define

\[
B_a(z)
=
\sum_{t=1}^{a}
S(a,t)(-1)^{t-1}(t-1)!\,z^t,
\]

\[
G_c(x,z)=\sum_{a=1}^{c}B_a(z)\frac{x^a}{a!}.
\]

Equivalently,

\[
G_c(x,z)
=
\left[\text{terms of \(x\)-degree at most \(c\)}\right]
\log\!\left(1+z(e^x-1)\right).
\]

Then

\[
\boxed{
\mu_{P_{n;k,c}}(\hat0,\hat1)
=
-1+
n!\sum_{s=2}^{h}
[x^n z^s]\left(\exp(G_c(x,z))-1-G_c(x,z)\right).
}
\]

An empty sum is zero.

**Proof.**

Let

\[
X=F_{n;k,c}\setminus\{\hat0,\hat1\}.
\]

By Proposition 9.1, \(X\) is order-convex in \(\Pi_n\). Therefore

\[
\mu_X(\alpha,\beta)=\mu_{\Pi_n}(\alpha,\beta)
\qquad(\alpha\le\beta,\ \alpha,\beta\in X).
\]

The chain expansion of the Möbius function gives

\[
\mu_{P_{n;k,c}}(\hat0,\hat1)
=
-1+\sum_{\alpha\le\beta,\ \alpha,\beta\in X}
\mu_X(\alpha,\beta).
\tag{1}
\]

Indeed, the chain with no interior element contributes \(-1\). Every other chain has first and last interior elements \(\alpha\le\beta\); deleting its two exterior edges preserves its sign. When \(\alpha=\beta\), the contribution is \(1\).

For \(\alpha\le\beta\) in the partition lattice, let \(t_B\) be the number of blocks of \(\alpha\) inside \(B\in\beta\). The interval decomposes as

\[
[\alpha,\beta]\cong\prod_{B\in\beta}\Pi_{t_B},
\]

so

\[
\mu_{\Pi_n}(\alpha,\beta)
=
\prod_{B\in\beta}
(-1)^{t_B-1}(t_B-1)!.
\tag{2}
\]

For completeness, the usual value
\(\mu_{\Pi_t}(\hat0,\hat1)=(-1)^{t-1}(t-1)!\)
follows from the defining recurrence: summing the candidate products over set partitions counts permutations by their cycles with their signs. That sum is zero for \(t\ge2\), by cancellation under multiplication by a transposition, and is one for \(t=1\).

A specified coarse block of size \(a\) has \(S(a,t)\) refinements into \(t\) fine blocks. Its contribution to (2), with \(z\) recording the fine-block count, is therefore \(B_a(z)\). The restriction \(a\le c\) gives \(G_c\).

Taking an unordered set of coarse blocks gives \(\exp(G_c)\). Subtracting \(1+G_c\) requires at least two coarse blocks. Extracting \(z^s\) for \(2\le s\le h\) requires

\[
2\le|\beta|\le|\alpha|=s\le\min(k,n-1).
\]

Thus neither partition is an endpoint, both have at most \(k\) blocks, and every fine block satisfies the size bound because it lies in a coarse block of size at most \(c\). Conversely, every pair \(\alpha\le\beta\) in \(X\) occurs exactly once.

Multiplication by \(n!\) assigns the position labels, so the coefficient expression is precisely the sum in (1). This proves the formula. \(\square\)

**Numerical verification.** The command

```sh
python3 referee_supplement.py optional_formula
```

compared this expression with the defining Möbius recurrence for all ninety triples

\[
2\le n\le6,\qquad 1\le k,c\le n,
\]

including empty feasible sets. Every comparison passed. For the eleven displayed \(n=5\) columns it returned

```text
[9, 14, 14, -6, -36, -6, -6, 24, -6, -6, 24]
```

The formula addresses the equal-capacity Möbius problem posed in the draft. It does not supply a convexity characterization or a corresponding formula for arbitrary unequal capacities.