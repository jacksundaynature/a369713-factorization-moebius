# Referee note on ANS-276 (Anthropic Claude, Opus; 2026-12-18)

The report [ANS-276](ANS-276-codex-attack-conjecture-9-22.md) was written by OpenAI Codex. Its Section 3 was read by one instance of Anthropic Claude that had not taken part in writing it, and checked with the referee's own programs ([`../scripts/general-intervals/referee276/`](../scripts/general-intervals/referee276/)). No human has checked either.

**Verdict.** No statement was found wrong.

| Statement | Verdict |
|---|---|
| Theorem 1 (simultaneous replacements) | correct, with addition 1 |
| Corollary 1.1 | correct |
| Theorem 2 (i), (ii), (iii) and the product of the numbers of realizations | correct |
| Theorem 2 (iv) | correct, relying on the fact that the normal form of [P5] is value-injective, reduced and sum-free (not checked from this paper alone) |
| Theorem 3 (decidability) | correct |
| Section 3.4 (the five pairs) | correct |
| Proposition 4 | correct, with addition 2 |

**Addition 1 (Theorem 1, "a non-standard realization gives more elements").** The proof takes "the classes with the special sums $2u_i$ and $\sigma(G_i)-u_i$" without saying that they are determined. Add: $2u_i$ is not an entry of $y$ (a class with this sum would be a single block, against sum-freeness, or a group, which by (C2) is of type $G_i$, against (C1) and the fact that groups of type $G_i$ have different sums); likewise $\sigma(G_i)-u_i$. For different $i$ the special sums differ by (C2); the only coincidence is $2u=\sigma(G)-u$ for $G=u^3$, which is counted with multiplicity two. So the special entries of $y_S$ are exactly the added ones, with multiplicities.

**Addition 2 (Proposition 4).** Statement 4 needs that the original pair is reduced, since $\sim$ is defined on reduced pairs; replacements preserve reducedness.

Checked step by step in Theorem 1: the table of twelve rows is an order isomorphism (below $u^3v$ there are seven families); it commutes with adding the pair $uv$; the private subfamilies are recovered from the sums, so the maps respect $\approx$; all groups of standard families lie in the original $M$; the argument with $Z_A$; the cases $\varepsilon=0$, $k=3,4$, and $u_i=v_j$.

Theorem 3: Step 1 ($|W|\le2r$) uses both reducedness and sum-freeness; every list on a path has total rank $r$, so the bound $N=2r$ on the number of blocks holds throughout, also after replacements; all conditions involved (realizations, $M$, packing, $\approx$, condition (c), reducedness, sum-freeness, (C1)–(C3), (P1), (P2)) are equalities or inequalities between sums of sub-multisets, with difference vectors in $\lbrace-N,\ldots,N\rbrace^d$; the integer solution obtained by Cramer's rule keeps them, and the bound $d!\,N^{d-1}$ follows by expanding along the column of the right-hand side.

**Computations** (counts copied from the outputs):

| Command | Range | Result |
|---|---|---|
| `check_local.py` | $k=3,4$, $\varepsilon=0,1$ | 9, 49, 25, 144 comparisons: order isomorphisms, compatible with the pair $uv$ |
| `sanity.py` | Examples 6.1, 6.2, 9.7, 9.8, 9.14 | 87 and 87 (isomorphic), 11, 11, 900 and 1,797, 29 |
| `cor11.py 5 9` | values 1 to 5, 3 to 9 blocks | 18,014 intervals; 3,349 groups with (C1), (C2): (C3), equal numbers of realizations and of elements, and an isomorphism in all of them |
| `thm1_examples.py 9.8`, `9.16` | | 1 and 2 realizations, 900 and 1,797 elements, quotient of standard families 900; double replacement in 9.16: 29,037, quotient 9,840 |
| `thm1_examples.py 9.20 nosize`, `26 nosize` | | numbers of realizations 3, 3, 3, 4 |
| `split_check.py 5 8` | 4 to 8 blocks | 19,270 splittings with (P1), (P2): $M_1\cap M_2=\emptyset$, $D=D_1\times D_2$, product of the numbers of realizations; no failure |
| `check34.py` | the five pairs of 3.4 | 15 elements each, value-injective; both groups separated; four isomorphisms verified |
| `prop4.py 5 9` | pairs of separated groups | 242 pairs, the double replacement always safe |
| `thm1_random.py 1500 276` | random, including $u_i=v_j$ | 422 inputs, 1,266 sets of groups, 816 isomorphisms, no contradiction |
| `conj_search.py 6 3 8` | values 1 to 6, 3 to 8 blocks | 22,820 intervals, 2,807 exact isomorphism tests, no isomorphic pair with different (number of realizations, $|D|$) |
| `conj_search.py 5 9 9`, `7 8 8` | | 9,955 and 44,901 intervals, 640 and 1,786 tests, none |

A first version of `conj_search.py` compared only one representative for each value of the invariants; it was corrected, and the numbers above are from the corrected version.

**Not checked:** the failing side of Corollary 1.1 outside Examples 9.8, 9.16, 9.20 and the 26-block example ((C3) cannot fail below 11 blocks); the total numbers of elements in Example 9.20 and the 26-block example; the properties of the normal form of [P5]; the finite graph of Theorem 3 (not implemented); anything in Lean; the literature.
