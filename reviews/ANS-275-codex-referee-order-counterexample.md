# Referee report on REQ-275

**Conjecture 7.1, “only if,” is false as stated.** The proposed example survives independent verification. Its two terminal presentations are isomorphic but admit no local gluing.

I also obtained a smaller example: **27 blocks before replacement and 28 blocks in each terminal presentation**. Separately, inverse replacement terminates but is **not confluent, even up to local gluing**; a nine-block example proves this.

Throughout, **NUMERICAL** means an exact finite computation with the stated program and range. **PROVED** identifies a deductive argument. The supplied example’s realization and separation data were checked computationally, not formalized in Lean.

## 1. Verdicts on claims 1–7

References below are to the supplied `paper6.md`, version 11.

| Claim | Verdict | Reason |
|---|---|---|
| 1. The original presentation is reduced and sum-free, has three realizations, and both groups are separated. | **CORRECT** | Independent enumeration verifies all these assertions, including both clauses of (C3). The hypotheses of the Lean theorem match the checks; see §2.3. |
| 2. Each terminal presentation has three realizations, is reduced, sum-free and not value-injective, and has no separated group. | **CORRECT** | The only groups satisfying (C1) and (C2) are the stated remaining groups. Each fails (C3). Candidate enumeration was not restricted to \(k=3,4\). |
| 3. Neither terminal presentation splits by Proposition 2.6. | **CORRECT** | Each has 31 unordered splittings satisfying (P1), and every such splitting has a group common to both factor group sets. This explicitly makes the product map noninjective. |
| 4. Steps 1–3 leave both presentations unchanged. | **CORRECT** | There is no replacement, no permitted splitting, and no value-injective factor to normalize. See lines 206–209. |
| 5. There is no local gluing between them. | **CORRECT** | A short invariant of inclusion and realization incidence distinguishes them. A separate direct bijection search also returns no solution. |
| 6. The conjecture’s “only if” direction and independence of replacement order fail. | **CORRECT** | Theorem 5.2 supplies the isomorphisms, while claims 2–5 give distinct terminal results without local gluing. |
| 7. The three intervals have \(70,2172,39658\) elements in ranks \(1,2,3\). | **CORRECT — NUMERICAL** | Independently reproduced by enumerating actual value multisets, thereby identifying coincident representatives. |

There is also a **repairable omission** in Definition 5.1: its opening sentence should explicitly impose \(k\in\{3,4\}\). Without that restriction, Theorem 5.2 is false; see §2.3.

## 2. Independent verification

### 2.1 Programs, methods and commands

The independent programs are:

| File | Purpose |
|---|---|
| `verify.py` | Realizations, \(M\), reducedness, sum-freeness, separation, splitting obstructions and ranks \(0\)–\(3\). |
| `obstruction.py` | The explicit local-gluing invariant and a direct constraint search for a bijection. |
| `shrink.py` | Search for smaller examples by merging selected blocks, rechecking each candidate. |
| `verify_smaller.py` | Full verification of the smaller example. |
| `inverse_tests.py` | Exact inverse moves and exhaustive small-case testing of inverse confluence. |
| `extra_certificates.py` | Certificates for the smaller example, inverse nonconfluence and the missing \(k\)-restriction. |
| `sanity.py` | Positive control for the bijection search and recomputation of saved finite data. |

All use standard-library Python. No author code was imported or executed. I read `chk3.out` and `chk3.py` only after constructing the independent verifier and obtaining its original-example results.

The realization algorithm enumerates every submultiset with a prescribed target sum by meet-in-the-middle enumeration, then solves the remaining exact-cover problem recursively. Repeated values are handled by multiplicities. Every group in \(M\) is obtained by enumerating all submultisets of every realization class.

For low ranks, the program repeatedly merges pairs inside each realization class, combines the resulting local value multisets, and deduplicates the final value multisets. Thus it counts interval elements, not families before quotienting.

Commands, run sequentially in the working folder:

```sh
python3 verify.py > verify.out
python3 obstruction.py > obstruction.out
python3 shrink.py > shrink.out
python3 verify_smaller.py > smaller_verify.out
python3 inverse_tests.py > inverse_tests.out
python3 extra_certificates.py > extra_certificates.out
python3 sanity.py > sanity.out
```

The final recheck printed:

```text
direct_search_self_check PASS
dataset verified.json
O blocks 30 realizations 3 groups 556 P1_unordered 15 ranks [1, 70, 2172, 39658]
F1 blocks 31 realizations 3 groups 554 P1_unordered 31 ranks [1, 70, 2172, 39658]
F2 blocks 31 realizations 3 groups 554 P1_unordered 31 ranks [1, 70, 2172, 39658]
dataset smaller_verified.json
O blocks 27 realizations 3 groups 345 P1_unordered 15 ranks [1, 57, 1316, 17097]
F1 blocks 28 realizations 3 groups 343 P1_unordered 31 ranks [1, 57, 1316, 17097]
F2 blocks 28 realizations 3 groups 343 P1_unordered 31 ranks [1, 57, 1316, 17097]
saved_data_recheck PASS
```

An attempted OS address-space limit failed with `ValueError: current limit exceeds maximum limit`. I did not pursue that setting. The programs use a CPU limit and small finite search spaces; the final main verification reported a peak RSS of `57049088` bytes. No Lean compilation or external publication was attempted.

### 2.2 The complete realization certificate

Write
\[
\begin{aligned}
G_1&=\{3551,8166^3\},&
G_2&=\{376,9432^3\},\\
D&=\{1678,7572,9230,12546\},&
E&=\{376,636,2520,3344,5028,5034,9230,17562\}.
\end{aligned}
\]

Their sums are respectively \(28049,28672,31026,43730\).

The independently enumerated realizations of the original presentation are exactly
\[
R_i=\{A_i,B_i,G_1,G_2,D,E\}\qquad(i=0,1,2),
\]
where:

| \(i\) | \(A_i\), sum \(17598\) | \(B_i\), sum \(24288\) |
|---|---|---|
| 0 | \(\{8166,9432\}\) | \(\{376,636,1678,2127,3344,3346,3551,9230\}\) |
| 1 | \(\{376,636,1678,2127,3551,9230\}\) | \(\{3344,3346,8166,9432\}\) |
| 2 | \(\{1678,3344,3346,9230\}\) | \(\{376,636,2127,3551,8166,9432\}\) |

The realizations of \(F_1\) are exactly these three with
\[
G_1\longmapsto
\bigl\{\{8166,8166\},\{3551,8166,8166\}\bigr\}.
\]
Those of \(F_2\) are exactly these three with
\[
G_2\longmapsto
\bigl\{\{9432,9432\},\{376,9432,9432\}\bigr\}.
\]

For all three presentations, `verify.out` reports:

```text
sum_free True reduced True multiple_realizations True
```

The three distinct realizations are distinct families representing the same top element. Consequently, all three presentations are **not value-injective**.

### 2.3 Separation and the actual range of \(k\)

The independent output is:

```text
O:
 C1_C2_all_k [(8166, 3, 3551), (9432, 3, 376)]
 C3 (8166, 3, 3551) True replacement_realizations 3 bad 0 collisions []
 C3 (9432, 3, 376) True replacement_realizations 3 bad 0 collisions []

F1:
 C1_C2_all_k [(9432, 3, 376)]
 C3 (9432, 3, 376) False replacement_realizations 4 bad 1 collisions [18864, 19240]

F2:
 C1_C2_all_k [(8166, 3, 3551)]
 C3 (8166, 3, 3551) False replacement_realizations 4 bad 1 collisions [16332, 19883]
```

This candidate search is exhaustive over exponents: a group satisfying (C1) must be an entire class in the first realization. The program examines every such class having shape \(u^kv^\varepsilon\), without imposing \(k\in\{3,4\}\). An exponent exceeding the multiplicity of \(u\) in \(W\) is impossible. Thus no additional exponent can supply a missed separated group.

**Match to the formal theorem.** I inspected `GenSep.lean`, lines 1037–1056. Its theorem `separated` explicitly assumes:

- nonzero entries of \(W,y\) and sum-freeness;
- \(k=3\) or \(k=4\), and \(\varepsilon\le1\);
- \(u\ne v\), the required membership of \(u,v\), and \(\sigma(G)\in y\);
- (C1), with one copy of \(G\) erased;
- (C2);
- (C3a), requiring the two prescribed classes with their multiplicities and at most one \(u\) in every remaining class;
- (C3b), the separation of their type-\(G\) sums in the new \(M\).

These are exactly the relevant checks above. The additional ambient additive-map hypotheses specialize to the identity map on \(\mathbb N\).

**Required textual correction.** Line 174 states the restriction \(k\in\{3,4\}\), but Definition 5.1 at line 176 omits it. The formal theorem includes it. It should be repeated explicitly in Definition 5.1.

This is substantive, not merely stylistic. If the definition is read literally for \(k=5\), take
\[
W=\{1^5\},\quad y=\{5\},\quad G=\{1^5\}.
\]
All three separation conditions hold, but the proposed replacement gives
\[
W'=\{1^6\},\qquad y'=\{2,4\}.
\]
The computation prints:

```text
k5_C1_C2 (True, True) C3 True
k5_rank_counts [1, 1, 2, 2, 1] [1, 1, 2, 3, 1]
```

A direct proof is equally short: the first interval consists of the seven integer partitions of \(5\); the second consists of
\[
1^6,\ 21^4,\ 2^21^2,\ 31^3,\ 2^3,\ 321,\ 41^2,\ 42,
\]
so it has eight elements.

### 2.4 An explicit certificate for both failures of (C3)

Formally performing both replacements produces
\[
W_{12}=W+\{8166,9432\}
\]
and
\[
y_{12}=
\{16332,17598,18864,19240,19883,24288,31026,43730\}.
\]

Besides the three expected realizations, there is exactly one additional realization:

| Sum | Class |
|---|---|
| \(16332\) | \(\{3551,3551,9230\}\) |
| \(17598\) | \(\{8166,9432\}\) |
| \(18864\) | \(\{636,5028,5034,8166\}\) |
| \(19240\) | \(\{1678,17562\}\) |
| \(19883\) | \(\{376,376,2127,7572,9432\}\) |
| \(24288\) | \(\{3344,3346,8166,9432\}\) |
| \(31026\) | \(\{1678,2520,8166,9230,9432\}\) |
| \(43730\) | \(\{376,636,3344,8166,9230,9432,12546\}\) |

This directly violates the prescribed-class clause of (C3) for either second replacement.

It also violates the sum-separation clause:

- For the second replacement in \(F_1\), the non-type groups of sums \(18864\) and \(19240\) collide with \(9432^2\) and \(9432^2\,376\).
- For the second replacement in \(F_2\), the non-type groups of sums \(16332\) and \(19883\) collide with \(8166^2\) and \(8166^2\,3551\).

Thus the obstruction is not an artifact of checking only part of (C3).

### 2.5 Why every proposed product splitting fails

**PROVED from the realization certificate.**

First, the common-group argument is valid. Suppose (P1) holds and
\[
g\in M(W_1,y_1)\cap M(W_2,y_2).
\]
Then the distinct product elements
\[
(\langle g\rangle,W_2),\qquad (W_1,\langle g\rangle)
\]
have the same image
\[
(W-g)\uplus\{\sigma(g)\}.
\]
The product map is therefore noninjective. Since (P1) makes it surjective, (P2) fails.

Here all target values are distinct, so assignment of realization classes to a selected submultiset of \(y\) is forced.

The two targets \(17598,24288\) must stay together in any (P1) splitting: selecting exactly one gives different contents in the three realizations. Every other target has a fixed class. Consequently, the original presentation has five independently selectable units, and each terminal presentation has six. The program obtains:

```text
O  P1_splits 15 all_common_group True
F1 P1_splits 31 all_common_group True
F2 P1_splits 31 all_common_group True
```

These are unordered cuts; they agree with the author’s ordered counts \(30,62,62\).

There is a compact certificate covering every cut. Let \(C\) denote the unit consisting of the targets \(17598,24288\). The following shared groups connect the units:

| Units | Shared group |
|---|---|
| \(C\) and the \(G_1\) unit, or its \(8166^2\,3551\) replacement class | \(\{3551,8166\}\) |
| \(C\) and the \(G_2\) unit, or its \(9432^2\,376\) replacement class | \(\{376,9432\}\) |
| \(C\) and \(D\) | \(\{1678,9230\}\) |
| \(C\) and \(E\) | \(\{376,636\}\) |
| The two replacement classes in \(F_1\) | \(\{8166,8166\}\) |
| The two replacement classes in \(F_2\) | \(\{9432,9432\}\) |

The resulting graph is connected in each presentation. Every nontrivial cut crosses an edge, hence has a common group and fails (P2).

### 2.6 A short proof that no local gluing exists

**PROVED from the realization certificate.**

Only condition (a) with \(r=1\), and condition (b), are needed. They require preservation of inclusion and realization incidence.

The size of a group is itself determined by inclusion: the maximum number of elements in a chain ending at \(g\) is \(|g|-1\), because \(M\) contains every submultiset of \(g\) of size at least two.

The following objects are therefore intrinsically identifiable:

1. \(E\): the unique eight-element class occurring in every realization.
2. \(T\): the unique four-element class occurring in every realization and having exactly two atoms below it.
3. \(a\): the unique atom below \(T\) that lies below exactly one three-element subgroup of \(T\).

They are:

| Object | In \(F_1\) | In \(F_2\) |
|---|---|---|
| \(E\) | \(\{376,636,2520,3344,5028,5034,9230,17562\}\) | Same |
| \(T\) | \(\{376,9432^3\}\) | \(\{3551,8166^3\}\) |
| \(a\) | \(\{376,9432\}\) | \(\{3551,8166\}\) |

Consider the invariant
\[
I=\#\left\{
h\in M:\ |h|=3,\ a\subseteq h,\
\text{some atom }p\subseteq E\text{ satisfies }p\subseteq h
\right\}.
\]

In \(F_1\), the group
\[
h=\{376,636,9432\}\subseteq B_2
\]
qualifies, using \(p=\{376,636\}\).

In \(F_2\), \(a=\{3551,8166\}\) is disjoint from \(E\). A group containing both \(a\) and an atom of \(E\) needs at least four elements. Therefore no three-element group qualifies.

The independent computation gives the stronger exact statement:

```text
F1 ... invariant 1 witnesses [(376, 636, 9432)]
F2 ... invariant 0 witnesses []
```

Hence no bijection satisfying even these necessary parts of (a) and (b) exists. Condition (c) need not be examined.

**Separate direct search — NUMERICAL.** The backtracking search assigns images to groups, preserving sizes, principal-ideal size profiles, inclusion relations, realization frequencies and pairwise realization co-occurrence. These are necessary conditions for a local gluing. It exhausts the search:

```text
direct_search bijection_found False nodes 7 assignments_tried 7
first_empty_domain (376, 636, 9432)
```

As a positive control, the same search on \(F_1\) against itself finds a bijection; `sanity.py` verifies its full inclusion relation and its action on realization families.

## 3. Item 8: consequences for Section 9

### 3.1 Required changes

| Location | Status and required action |
|---|---|
| Proposition 9.4, line 254 | **Unaffected.** Forward termination does not imply confluence. Keep the proposition for the existing procedure. It does not extend to arbitrary bidirectional chains, which can immediately retrace a move. |
| Sentence after 9.4, line 256 | **REFUTED as an open question.** Replace the assertion that independence is open with the counterexample. The specifically attributed historical statement about computations in [A, §4.3] may remain, qualified by the later failure. |
| Proposition 9.11, line 280 | **Unaffected.** Formal commutation is compatible with failure of both second moves to be permitted. The example realizes exactly the simultaneous failure described there. |
| Proposition 9.12, line 282 | **Unaffected.** It concerns compatibility with a splitting that already exists. Here no permitted splitting exists. |
| Paragraph after 9.12, line 284 | **REFUTED.** The final list can depend on replacement order. Replace the last open question by that conclusion. |
| End of Example 9.16, line 312 | **Outdated.** Delete or qualify “We have no example in which the final factors differ.” |
| Theorem 9.17, lines 316–320 | **Unaffected.** It explains an obstruction satisfied by this example; see below. |
| Remark 9.19, line 324 | **REFUTED in its proposed universal conclusion.** There are corresponding isomorphic terminal factors for which no isomorphism satisfies both conditions of 9.17. |
| Section 9 introduction, line 244 | **Outdated.** “The conjecture stays open” must change. |
| Restricted results 9.5, 9.6, 9.9, 9.13 and 9.18 | **Not contradicted.** Their restricted classification statements remain separate from the false general conjecture. |

The earlier numerical results, including the 69 types in Remark 9.19, are not invalidated by this example. I did not rerun those earlier searches.

Outside Section 9, Conjecture 7.1 at line 211 must be marked false or replaced. The abstract’s statement that it is merely unproved also needs updating. Definition 5.1 needs the explicit exponent restriction described above.

### 3.2 Which condition of Theorem 9.17 fails?

**PROVED.**

Let
\[
\phi_i:[W,y]\longrightarrow F_i
\]
be the replacement isomorphisms of Theorem 5.2, and set
\[
\Psi=\phi_2\phi_1^{-1}:F_1\longrightarrow F_2.
\]

The first inverse replacement leaves the family \(\{G_2\}\) unchanged. The second replacement sends its local top to the two prescribed classes. Therefore
\[
\Psi(\langle G_2\rangle)=
\left[\left\{
\{9432,9432\},\{376,9432,9432\}
\right\}\right].
\]
The input is simple; the output is non-simple.

Likewise,
\[
\Psi^{-1}(\langle G_1\rangle)=
\left[\left\{
\{8166,8166\},\{3551,8166,8166\}
\right\}\right]
\]
is non-simple.

Thus **condition 1 of Theorem 9.17 fails in both directions** for this specific isomorphism. Condition 2, as written, uses the bijection of \(M\) supplied by condition 1; that bijection is unavailable here.

More generally, §2.6 and Theorem 9.17 imply that **no** isomorphism between these terminal presentations can satisfy both conditions simultaneously.

## 4. Item 9: repair and canonical forms

### 4.1 A precise replacement conjecture

**Status: OPEN. Soundness of the proposed moves is PROVED.**

Changing “whatever choices are made” to “for some choices” is insufficient: \(F_1,F_2\) themselves have no available steps.

A natural minimal repair is to replace comparison of terminal outputs by equivalence generated by the known isomorphisms.

Let an object be a finite list of reduced sum-free presentations, interpreted as the product of their intervals. Define \(\sim_{\mathrm{gen}}\) to be the smallest equivalence relation, compatible with adjoining unchanged factors, generated by:

1. A local gluing between two factors.
2. A replacement of Theorem 5.2 with \(k\in\{3,4\}\), in either direction.
3. A splitting or recombination satisfying both (P1) and (P2) of Proposition 2.6.
4. Replacement of a value-injective factor by its normal form, or the reverse operation.

For an inverse replacement, the reconstructed predecessor must satisfy **all hypotheses of the forward theorem**. Merely finding classes \(u^2\) and \(u^{k-1}v^\varepsilon\) does not suffice.

> **Revised conjecture.** For reduced sum-free presentations \(P,Q\),
> \[
> [P]\cong[Q]
> \quad\Longleftrightarrow\quad
> (P)\sim_{\mathrm{gen}}(Q).
> \]

**Proof of the reverse implication.** Each generating move induces an interval isomorphism by Theorem 2.3, Theorem 5.2, Proposition 2.6 or the value-injective normal-form theorem. Applying such an isomorphism in one factor preserves the whole product. Composition along a finite chain proves the implication. \(\square\)

This is “minimal” in the precise closure sense: \(\sim_{\mathrm{gen}}\) is the smallest equivalence relation containing those certified moves. Completeness of the generators is still an additional conjecture.

The present counterexample passes this revised test through
\[
F_1\ \longleftarrow\ (W,y)\ \longrightarrow\ F_2.
\]
The smaller example below passes by the same two-edge chain.

### 4.2 Inverse replacement terminates

**Status: PROVED.**

Every inverse replacement removes one copy of \(u\), decreasing \(|W|\) by one. Therefore a sequence consisting only of inverse replacements is finite.

For a list of factors, use \(\sum_i|W_i|\). Splitting leaves this sum unchanged, while each inverse replacement decreases it. Splitting itself cannot continue indefinitely because its parts are nonempty.

This argument does not claim termination of arbitrary mixtures of forward and inverse replacements.

### 4.3 Inverse replacement is not confluent, even up to local gluing

**Status: REFUTED by an explicit nine-block example; the following argument is complete.**

Take
\[
S=\bigl(\{3^5,4^4\},\{6,8,8,9\}\bigr).
\]
Its unique realization is
\[
\{3^2,3^3,4^2,4^2\}.
\]

There are two valid inverse moves:
\[
\begin{aligned}
S&\longrightarrow
A=\bigl(\{3^5,4^3\},\{6,9,12\}\bigr),\\
S&\longrightarrow
B=\bigl(\{3^4,4^4\},\{8,8,12\}\bigr).
\end{aligned}
\]

The first reverses replacement at \(4^3\); the second reverses replacement at \(3^4\).

Their unique realizations and group sets are:
\[
\begin{array}{c|c|c}
 &\text{realization}&M\\ \hline
A&\{3^2,3^3,4^3\}&\{3^2,3^3,4^2,4^3\}\\
B&\{3^4,4^2,4^2\}&\{3^2,3^3,3^4,4^2\}.
\end{array}
\]

All forward hypotheses for \(A\to S\) and \(B\to S\) hold. In particular, the relevant type-group sums are separated, and the displayed realization of \(S\) is precisely the prescribed replacement realization.

Neither endpoint has a valid inverse move. The only possible further move from either reconstructs
\[
P=\bigl(\{3^4,4^3\},\{12,12\}\bigr).
\]
At \(P\), condition (C2) fails because
\[
\sigma(3^4)=\sigma(4^3)=12.
\]
There are no other candidates: an inverse move requires a target \(2u\), and inspection of the displayed targets leaves only the moves just considered.

Finally, \(M(A)\) contains no four-element group, whereas \(M(B)\) does. Group size is determined by inclusion, so there is no local gluing between \(A\) and \(B\).

Hence inverse replacement has two terminal descendants not related by local gluing. \(\square\)

The computation confirms:

```text
S  inverse_moves 2 all_ranks [1, 2, 4, 4, 3, 1]
T0 inverse_moves 0 all_ranks [1, 2, 4, 4, 3, 1]
T1 inverse_moves 0 all_ranks [1, 2, 4, 4, 3, 1]
```

These presentations are value-injective. Consequently, this example refutes an **inverse-only** canonical form, including confluence up to local gluing, but does not refute a procedure that additionally splits and normalizes value-injective factors.

### 4.4 Finite tests and their limits

**Status: NUMERICAL only.**

`inverse_tests.py` exhaustively enumerated all reduced sum-free scalar presentations with:

- values in \(\{1,2,3,4\}\);
- between two and nine blocks;
- every target multiset arising from a partition of those blocks.

For every input it enumerated all valid inverse successors and all inverse-terminal descendants.

Final output:

```text
completed_n 9 counts {'intervals': 4125, 'with_inverse': 395,
'branching': 9, 'nonconfluent': 1}
```

The nonconfluent input is exactly \(S\) above. Here “nonconfluent” initially means distinct literal terminal presentations; the proof above additionally excludes local gluing for its two endpoints.

For both the supplied and smaller counterexamples, the inverse search found:

```text
verified.json O inverse_moves 0 terminal_counts 1 terminal_block_counts [30]
verified.json F1 inverse_moves 1 terminal_counts 1 terminal_block_counts [30]
verified.json F2 inverse_moves 1 terminal_counts 1 terminal_block_counts [30]
smaller_verified.json O inverse_moves 0 terminal_counts 1 terminal_block_counts [27]
smaller_verified.json F1 inverse_moves 1 terminal_counts 1 terminal_block_counts [27]
smaller_verified.json F2 inverse_moves 1 terminal_counts 1 terminal_block_counts [27]
```

Thus inverse replacement repairs these particular forward forks, but fails as a general canonical procedure.

I did **not** exhaustively test the revised conjecture’s converse with all four kinds of generators. Completeness of those generators, and a useful canonical form incorporating them, remain **OPEN**.

## 5. Item 10: a smaller counterexample and a lower bound

### 5.1 A 27-block starting presentation

**Status: REFUTED with explicit smaller example; finite hypotheses independently checked.**

Keep the same \(y,G_1,G_2\), and replace the original \(W\) by
\[
\begin{aligned}
\widetilde W=\{&
376^3,\ 636,\ 1678^2,\ 2127,\ 3344^2,\ 3346,\ 3551^2,\ 7572,\\
&8166^4,\ 9230^2,\ 9432^4,\ 10698,\ 11750,\ 12546,\ 17562
\}.
\end{aligned}
\]
It has 27 blocks.

The three realizations are the same \(R_i\) from §2.2, except that \(E\) is replaced by
\[
\widetilde E=\{376,3344,10698,11750,17562\}.
\]
Indeed, this combines within \(E\)
\[
636+5028+5034=10698,\qquad 2520+9230=11750.
\]

Let \(\widetilde F_1,\widetilde F_2\) be the replacements at \(G_1,G_2\). Each has 28 blocks.

The independent output gives:

| Presentation | Blocks | Realizations | \(|M|\) | Unordered (P1) cuts | Ranks \(0,1,2,3\) |
|---|---:|---:|---:|---:|---|
| \((\widetilde W,y)\) | 27 | 3 | 345 | 15 | \(1,57,1316,17097\) |
| \(\widetilde F_1\) | 28 | 3 | 343 | 31 | \(1,57,1316,17097\) |
| \(\widetilde F_2\) | 28 | 3 | 343 | 31 | \(1,57,1316,17097\) |

All three are reduced, sum-free and not value-injective. Both original groups are separated. Each endpoint has only the other group satisfying (C1) and (C2), and that group fails (C3). Every (P1) cut has a common group.

For the connected-graph splitting certificate in §2.5, change only the edge between \(C\) and \(E\): its shared group is now
\[
\{376,3344\}\subseteq B_0\cap\widetilde E.
\]

The exceptional realization after both replacements is obtained from the table in §2.4 by replacing its classes of sums \(18864\) and \(31026\) by
\[
\{8166,10698\},\qquad
\{1678,8166,9432,11750\},
\]
respectively. All other displayed classes remain unchanged.

The search was limited: it tested eight candidate coarsenings and accepted three successive merges. It does not establish minimality.

### 5.2 A local-gluing obstruction for the smaller example

**PROVED from its realization certificate.**

Define \(T,a\) intrinsically as in §2.6. Also identify:

- \(E=\widetilde E\), the unique five-element class occurring in every realization;
- \(B=B_0\), the unique eight-element realization class;
- \(p=\{376,3344\}\), the unique atom below both \(E\) and \(B\).

Count atoms \(h\subseteq B\) satisfying both:

1. Some three-element group in \(M\) contains \(a\) and \(h\).
2. Some three-element group contained in \(B\) contains \(p\) and \(h\).

This count uses only inclusion, sizes and realization incidence.

For \(\widetilde F_1\), \(a=\{376,9432\}\). The qualifying atoms are exactly
\[
\{376,636\},\quad \{376,2127\},\quad \{376,3551\}.
\]
For \(\widetilde F_2\), \(a=\{3551,8166\}\). The only qualifying atom is
\[
\{376,3551\}.
\]

To check completeness directly, the only realization class other than \(T\) containing either relevant \(a\) is
\[
B_2=\{376,636,2127,3551,8166,9432\}.
\]
Its intersection with \(B\) is
\[
\{376,636,2127,3551\}.
\]
For \(\widetilde F_1\), condition 1 forces \(h\) to contain \(376\), giving the three atoms above; all satisfy condition 2. For \(\widetilde F_2\), condition 1 forces \(h\) to contain \(3551\), while condition 2 forces its other entry to be \(376\).

Thus the invariant is \(3\) versus \(1\), proving nonexistence of local gluing.

The program prints those exact witness lists. The separate direct search also fails:

```text
direct_search bijection_found False nodes 28 assignments_tried 28
first_empty_domain (636, 2127, 3551, 8166)
```

Therefore \(\widetilde F_1,\widetilde F_2\) give a counterexample to Conjecture 7.1 with **28 blocks on each side**.

### 5.3 A lower bound for this mechanism

**Status: PROVED, specifically for two competing replacements with mutual failure of (C3).**

Suppose a reduced sum-free starting presentation has \(q\) targets and two separated groups
\[
G_i=u_i^{k_i}v_i^{\varepsilon_i},
\]
and performing either replacement makes the other fail (C3). Let \(m_i\) be the multiplicity of \(u_i\) in the original \(W\).

By Proposition 9.11, \(u_1\ne u_2\). After replacing \(G_1\), the multiplicity of \(u_2\) is still \(m_2\), while the number of targets is \(q+1\). Proposition 9.1 therefore gives
\[
q\ge m_2+1.
\]
The reverse order similarly gives \(q\ge m_1+1\).

Every class in every realization of a reduced sum-free presentation has at least two elements. Indeed, a singleton class would give a target belonging to \(W\); reducedness would also realize that target by a group, contradicting sum-freeness.

Both \(G_1,G_2\) occur in every realization. Hence
\[
\begin{aligned}
|W|
&\ge k_1+\varepsilon_1+k_2+\varepsilon_2+2(q-2)\\
&\ge k_1+k_2+\varepsilon_1+\varepsilon_2
   +2\max(m_1,m_2)-2.
\end{aligned}
\]

In particular, for two mixed groups \(u_1^3v_1,u_2^3v_2\),
\[
|W|\ge12,
\]
so each one-replacement endpoint has at least 13 blocks.

This is a lower bound for the specified competing-replacement mechanism. It is **not** a universal lower bound for every possible counterexample to Conjecture 7.1. The minimum size remains **OPEN**.

## 6. What I would try next

1. **Add the 27-block example and its short certificates to the paper.** Explicit realization lists, the connected graph excluding products, and the \(3\)-versus-\(1\) invariant make the conclusion independently inspectable.
2. **Formalize the finite hypotheses.** Theorem 5.2 already supplies the isomorphisms; the remaining targets are realization completeness, separation, and the terminal obstructions.
3. **Search below 27 starting blocks using prescribed realization patterns.** Preserve the shared groups that prevent splitting while shortening the exceptional realization responsible for both failures of (C3).
4. **Test completeness of the revised generators.** Compare interval isomorphism classes with connected components under all certified moves, including products and value-injective normal forms. Neither orientation of replacement alone supplies the desired canonical form.