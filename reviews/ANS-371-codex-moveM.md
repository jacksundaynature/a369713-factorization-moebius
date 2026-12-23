# Referee report for REQ-371: `moveM.md`

**Verdict: accept the main mathematical results, with corrections to the computational coverage and Section 6.**

Theorem M.1, Corollary M.2, Example M.3, Observation M.4, and the conditional Construction M.5 are **CORRECT**. Example M.6 was independently reproduced.

Two substantive corrections are required:

1. The four search logs whose map counts reproduce Section 5 record **468 processed pair comparisons**, not 482.
2. Section 6 incorrectly infers that an arbitrary group with a non-simple image is a **member** of a unit. It need only be contained in a member. With the literal unit-membership interpretation implemented in `testN.py`, the proposed inclusion \(N\subseteq X\) is false for general moves (R).

Positive “cancellative” labels in Section 2 also need either a stronger test or a justification of the test used.

All manuscript line references below refer to the version of the working note `moveM.md` that was submitted for this review (not included; its results are now in Section 34 of [`moves.md`](../papers/general-intervals/moves.md): M.1 is Theorem 34.8, M.2 is Corollary 34.9, M.3 is Example 34.10, M.4 is Observation 34.14, M.5 is Construction 34.15, M.6 is Example 34.16).

## 1. Theorem M.1

**CORRECT — PROVED, lines 13–27.**

### Expansion units and their union

**CORRECT, lines 15–17.**

Theorem 33.20 applies separately to the two given one-sided expansions. Thus
\[
\{g\},\quad E_g=\beta(\{g\}),\qquad
\{g'\},\quad F_{g'}=\gamma(\{g'\})
\]
are units in the stated systems. Their target families consist of two pairs, counting multiplicities.

The component construction handles multiplicities correctly. If two units contain the same pair \(P\), (U1) forces both to account for **all** occurrences of \(P\) in any realization containing either unit. Their occurrence sets and the required multiplicity of \(P\) therefore agree. This propagates along a connected component.

Consequently \(V_\kappa\) satisfies (U1). Its distinct pair types form non-overlapping pair blocks, so Lemma 33.17 gives (U2). Different components have no overlapping classes.

### Pullback to \(A\)

**CORRECT, lines 19–23.**

The description of \(U_\kappa\) follows from decoding: a whole expansion is replaced by its source class, and pair occurrences outside these expansions remain pair classes.

The (U1) argument uses the one-sided results legitimately:

- Proposition 33.14 isolates every expanded class.
- Corollary 33.7 excludes an expansion pair from also being an ordinary realization class.
- Condition (A) and the prescribed pair multiplicities exclude additional overlapping copies.

For (U2), the essential identity is
\[
\beta(f)|_{V_\kappa}
=\beta(f|_{U_\kappa}).
\]
The proof accounts for both expanded and unexpanded members. In particular, every contribution to a pair of \(V_\kappa\) comes from the corresponding part of \(U_\kappa\). The global order isomorphism restricts to
\[
{\downarrow}U_\kappa\cong{\downarrow}V_\kappa.
\]
Equivalence preservation and (U2) for \(V_\kappa\) then give (U2) for \(U_\kappa\).

### Pullback to \(B\) and reconstruction

**CORRECT, lines 25–27.**

The symmetric argument constructs the units \(U'_\kappa\). The assertion that every pair subgroup of a T2 or T3a group occurs in its expansion is exactly what is needed to exclude overlaps between different pulled-back units.

Outside these units, the composite maps groups to groups through the two kernel bijections. Condition (a) is inherited, the realization correspondence gives (b), and equivalence preservation gives (c).

The reconstructed formula is the given map
\[
\alpha=\gamma^{-1}\beta.
\]
Thus the conclusion concerns **one move (B′) realizing this particular map**, not merely another connection between the presentations.

## 2. Corollary M.2 and Example M.3

### Corollary M.2

**CORRECT — PROVED, lines 29–37.**

Items 1–3 follow from the one-sided source, overlap, and unit results. The equivalence of crossings on the two sides is justified by Corollary L.4. Item 5 follows from Theorem M.1.

Item 4 correctly uses cancellation in the ordinary intermediate pair \(C\), rather than assuming cancellation in a rewritten system. The images of \(k\) and \(l\) remain non-realizations: they lie below the non-realization images of \(k+r\) and \(l+r\). Therefore \(\mathrm c_{\mathrm{full}}\) applies when reflecting the cancelled equivalence.

### Example M.3

**CORRECT — PROVED; independently verified numerically, lines 39–43.**

Direct enumeration gives exactly
\[
R=\{2\cdot2\cdot12,\;2\cdot7\cdot7\}
\]
as the realization, with **6 groups and 16 families**.

The indicated exchange gives an admissible move (N*). I checked the map against packing order and equivalence on all \(16^2=256\) ordered pairs of families.

The displayed equivalence
\[
\{2\cdot12,\;2\cdot7\cdot7\}
\approx
\{2\cdot2\cdot12,\;7\cdot7\}
\]
has sums \(\{14,16\}\) and leaves one \(2\) single on both sides. Both families are non-realizations.

For \(g=2\cdot2\cdot12\), its restrictions violate (U2) for both possible subfamilies of \(R\) containing \(g\): \(\{g\}\) and \(R\). Hence no unit can contain \(g\). The non-simple image
\[
\alpha(\{g\})=\{2\cdot7,\;2\cdot12\}
\]
therefore excludes a single (B′). Independent enumeration in fact found **no units at all** in this pair.

The rewritten cancellation witness is also valid. Thus conditions 3, 4, and 5 of Corollary M.2 hold, while 1 and 2 do not.

The qualification in line 43 is essential and correct: this obstructs a factorization of the **specified automorphism**; it does not distinguish the two presentations, which are equal.

## 3. Balance, Construction M.5, and Example M.6

### Observation M.4

**CORRECT — PROVED, lines 71–73.**

Rearranging Lemma 33.3 gives
\[
\delta(R)=|y'|-|y|-|X\cap R|+|X'\cap R'|.
\]
Therefore \(\delta\) is nonconstant exactly when
\[
|X\cap R|-|X'\cap R'|
\]
is nonconstant.

For (N*), \(\delta\equiv0\), so this difference is constant. Nothing in the balance identity forces \(\delta\) to be constant for an arbitrary presentation as (R).

### Construction M.5

**CORRECT as a conditional construction — PROVED, line 75.**

The phrase

> “If the other conditions of Definition 29.2 hold”

must remain. The construction does not assert that removing \(h\) automatically preserves all admissibility and kernel conditions.

The assertion that the specified target unit has two members is justified by the hypotheses. Since \(\alpha(\{h\})\) belongs to the target rewritten system, none of its members is expanded by \(X'\). Hence
\[
\alpha(\{h\})
=e_{X'}(\alpha(\{h\}))
=\psi(\varepsilon(h)),
\]
which has two members.

The singleton source unit ensures that \(h\) occurs somewhere; the hypothesis that it does not occur everywhere makes
\[
\delta(R)=[h\in R]
\]
nonconstant.

Once the reconstructed formula is the same map \(\alpha\), its diagram-isomorphism property supplies \(\mathrm c_{\mathrm{full}}\). This does not remove the need to check the other data.

### Example M.6

**CORRECT — NUMERICAL, independently reproduced, line 77.**

Independent enumeration found:

| System | Realizations | Groups | Families |
|---|---:|---:|---:|
| \(A\) | 3 | 15 | 201 |
| \(B\) | 3 | 13 | 201 |

I enumerated all **12 diagram isomorphisms** between these presentations. Eight have the displayed canonical expansion sets. For one such map I checked:

- admissibility of both expansion sets;
- the complete (N*) formula;
- packing order and equivalence on all **40,401 ordered pairs** of families;
- admissibility after removing \(h=75^3\);
- both specified rewritten units;
- the reconstructed (R) formula on all **201 families**.

A kernel certificate for this map is:

| Source group | Image |
|---|---|
| \(10\cdot49\) | \(92\cdot133\) |
| \(10\cdot49\cdot88\) | \(51\cdot92\cdot133\) |
| \(10\cdot88\) | \(51\cdot133\) |
| \(36^2\) | \(51^2\) |
| \(36\cdot75\) | \(138^2\) |
| \(36\cdot88\) | \(51\cdot97\) |
| \(49^2\) | \(92^2\) |
| \(49^3\) | \(92^3\) |
| \(49\cdot75\) | \(56\cdot92\) |
| \(49\cdot88\) | \(51\cdot92\) |
| \(75^2\) | \(56\cdot138\) |
| \(88^2\) | \(97^2\) |

In the realization order printed in `testN_2.log`, the new presentation has
\[
\delta(R)=1,0,1.
\]
The original (N*) presentation of exactly the same map has \(\delta\equiv0\).

The candidate quantity using the sets \(N,N'\) displayed in line 83 takes values
\[
0,1,0.
\]
Thus the example also reproduces that computational observation.

### Presentation dependence and the proposed division

**CORRECT conclusion, with an endpoint correction — lines 64 and 81.**

The nonconstancy obstruction applies only to the stipulated division that retains the realization correspondence and the specified unit exchanges. It is not an invariant obstruction to other presentations or longer chains.

The displayed equation in line 64 needs its order specified. Under the stated assumptions:

- If the (B′) step is \(A\to C\), its balance is
  \[
  |y_C|-|y|=\delta(R).
  \]
- If the (B′) step is \(C\to B\), its balance is
  \[
  |y'|-|y_C|=\delta(R).
  \]

Both imply the required constancy, so the obstruction survives this correction.

## 4. Audit of the computational claims

### Section 2: table and negative (B′) certificates

**CORRECT as a transcription of the supplied logs, subject to the cancellation qualification below — lines 47–58.**

The census and random rows aggregate to the displayed numbers, including:

- 207 census moves, of which 123 fail the single-(B′) test;
- 312 random negative cases;
- 227 additional random cases involving T3a and T3b.

The negative cases are recorded as “no unit for” failures. Such a failure is a necessary-condition certificate: the required non-simple image, or inverse image of a target group, must be supported inside a unit of any (B′) presentation. Exhaustive unit enumeration can therefore certify these particular negative answers.

This supports the reported negative cases without requiring a general completeness proof for every greedy choice made inside `bprime`.

I did **not** independently repeat the aggregate random or census runs. Their counts are audited log results.

### Positive cancellation labels

**GAP — computational method, lines 49–56.**

`testM.py:13–22` subtracts the **entire common submultiset** from each pair of equivalent families. Corollary M.2(4), however, concerns arbitrary common subfamilies:
\[
k+r\approx l+r\quad\Longrightarrow\quad k\approx l.
\]

The program does not explicitly test cancellation by every submultiset of the intersection. No justification is supplied that maximal-common cancellation suffices for transported rewritten equivalence. Such a justification cannot simply assume that this equivalence is an additive congruence.

The negative labels have genuine witnesses. Before treating the positive labels as full cancellativity, either:

1. enumerate every common subfamily to cancel; or
2. prove that the implemented maximal-common test is equivalent here.

Pending that, label the positive column “passes maximal-common cancellation test.”

My independent checker tests **every common subfamily**. It confirms noncancellativity for M.3 and full cancellativity for both canonical rewritten systems of M.6. This does not validate all aggregate positive entries.

### Section 4: construction counts

**CORRECT as limited computational statements — lines 79 and 83.**

The supplied logs support 654 successful one-sided construction attempts and 157 successful two-sided attempts. They also support the stated candidate-invariant counts: 649 one-sided moves and 270 two-sided moves, with 44 nonconstant two-sided cases.

These are filtered attempts. In particular, `testN.py:27–29` selects eligible singleton units and, in the two-sided run, skips certain images meeting expansion members. The one-sided log records 411 pair comparisons before its time limit. The text should not be read as asserting exhaustive one-sided coverage of all 482 comparisons.

## 5. Direct census search

### Claimed coverage

**WRONG as a description of the supplied four-run record — line 87.**

The four logs reproducing the manuscript’s map totals are:

| Log | Processed comparisons | Cap reached | Below cap | (N*) | Additional (B′) | Unrecognized |
|---|---:|---:|---:|---:|---:|---:|
| `testO_0a.log` | 161 | 84 | 77 | 2,968 | 5 | 3 |
| `testO_1a.log` | 168 | 83 | 85 | 2,913 | 4 | 3 |
| `testO_0b.log` | 75 | 35 | 40 | 1,321 | 6 | 0 |
| `testO_1b.log` | 64 | 17 | 47 | 782 | 3 | 4 |
| **Total** | **468** | **219** | **249** | **7,984** | **18** | **10** |

Thus:

- the map totals in lines 91–94 match these logs;
- “all 482 pairs” is not supported;
- 220 capped and 262 complete comparisons should not be reported from these logs.

I independently inspected the census data: it does contain 482 qualifying comparisons. Therefore at least 14 census comparisons are not accounted for by the four-run record. Establishing distinct coverage additionally requires comparison identifiers, rather than aggregate totals alone.

There is a relevant restart hazard in the program. `testO.py:7` applies the resume offset to **census records**, whereas `done` at line 19 counts **pair comparisons**. A record can contain several comparisons: the data contain nine records with three qualifying comparisons and one with six. Consequently a pair-count offset is not generally a valid record offset.

This identifies a concrete indexing hazard; without the invocation arguments, I do not claim to have reconstructed the exact omitted set.

**Repair:** flatten the census into identified pair-comparison records before partitioning or resuming. Alternatively, record both the outer record and comparison key. Supply the missing coverage and update the totals, or report the present 468-comparison aggregate with its qualification.

### Classification limits

**CORRECT — lines 87 and 106.**

The manuscript correctly states that:

- only the first 30 isomorphisms are sampled, in search order;
- `classify` uses expansion sets contained in the canonical sets;
- valid noncanonical presentations can have expanded groups outside those sets;
- an unrecognized map has not thereby been proved to admit no (R) presentation.

A further useful clarification is that `classify` tests the **largest admissible subsets**, rather than explicitly trying every subset. Without an additional completeness argument, its negative output should remain a failure of this particular search procedure.

The table’s defensible conclusion is:

> Among the 8,012 map instances in the four logs, the search found no additional (R) witness beyond maps already recognized as a single (N*) or (B′).

It proves neither general non-existence nor exhaustive absence within the full rank-seven census.

### The five residual pairs

**CORRECT, with the stated map-versus-pair distinction — lines 98–106.**

Pair 1 is the previously established (R+) example; I did not repeat its full earlier obstruction proof.

For pairs 2–5, I independently enumerated the complete diagram-isomorphism lists:

| Pair in Section 5 | Families on each side | Isomorphisms | Maps that are (N*) |
|---|---:|---:|---:|
| 2 | 208 | 8 | 4 |
| 3 | 208 | 4 | 2 |
| 4 | 156 | 2 | 1 |
| 5 | 156 | 4 | 2 |

The canonical sets of the remaining maps fail admissibility as described. The containing-class obstruction is valid: for \(g=uuv\) inside a realization class \(uuuv\), (N2) fails, and
\[
\varepsilon(g)=\{uu,uv\}\preceq\{uuuv\},
\]
so (B) fails as well.

A presentation expanding \(uuuv\), together with the \(uuu\) required by (N3), lies outside the tested canonical-set restriction and was not excluded.

The composition statement in line 104 is correct. If \(\eta:A\to B\) is a known (N*) isomorphism and \(\alpha:A\to B\) is another isomorphism, then
\[
\alpha=\eta\circ(\eta^{-1}\alpha).
\]
The second factor is an automorphism of \(A\). This explains why these **pairs** do not require (R), without classifying that automorphism by the allowed moves.

## 6. Where the candidate-invariant argument actually stops

### The claimed unit membership

**WRONG in the stated generality — line 110.**

The problematic sentence is:

> “So \(g\) is a member of a unit \(U\) of the rewritten system of \(X\).”

The preceding kernel argument establishes only that \(g\) is **contained in a member** of a unit. Lemma 33.2(1) upgrades containment to membership for members of rewritten realizations, not for arbitrary groups.

### Explicit counterexample

**PROVED; independently checked on all 25 ordered family pairs.**

Take
\[
A=(\{1^4\},\{4\}),\qquad
B=(\{1^5\},\{2,3\}).
\]
Their family posets are
\[
D_A=\{\varnothing,\{11\},\{111\},\{11,11\},\{1111\}\}
\]
and
\[
D_B=\{\varnothing,\{11\},\{111\},\{11,11\},\{11,111\}\}.
\]
Define
\[
\begin{aligned}
\alpha(\varnothing)&=\varnothing,\\
\alpha(\{11\})&=\{11\},\\
\alpha(\{111\})&=\{11,11\},\\
\alpha(\{11,11\})&=\{111\},\\
\alpha(\{1111\})&=\{11,111\}.
\end{aligned}
\]

This is an order isomorphism: the two rank-two elements above the atom are exchanged. Each equivalence class is a singleton, so it is also a diagram isomorphism.

The only units are
\[
U=\{1111\}\quad\text{in }A,\qquad
U'=\{11,111\}\quad\text{in }B.
\]
They give a move (B′), hence a move (R) with \(X=X'=\varnothing\).

But \(g=111\) has a non-simple image and is not a member of any source unit. It is only a proper subgroup of the member \(1111\).

Moreover,
\[
X_0=\{111,1111\}.
\]
With the literal membership test used in `testN.py:23`,
\[
N=\{111\}\not\subseteq X=\varnothing.
\]
Thus the general inclusion is false under that interpretation, not merely unproved.

### Repairs

Two different repairs are available.

**Restrict the scope.** If the groups under consideration are known to be actual realization classes—for example, canonical admissible sets containing only T2 and T3a—then containment in a unit member does imply membership in the unit, by (U1). Insert that argument and state the restricted scope explicitly. The later lifting problem can still remain open there.

**Change the invariant.** Define
\[
N_{\mathrm{cont}}
=\{g\in X_0:\text{no paired unit has a class containing }g\}.
\]
Then replace “is a member” in Section 6 by “is contained in a member.” The counterexample above does not refute the resulting inclusion, but that inclusion still needs proof.

For actual realization classes, the containment and literal-membership definitions agree by (U1). Consequently this definitional change need not alter the reported T2/T3a admissible-sample counts, though its general meaning is different.

The later difficulty identified in line 110 is real: decoding a two-sided closure can produce blocks outside Lemma 33.17. The manuscript must first repair the earlier membership inference.

## 7. Optional proof route

**HEURISTIC — not a theorem established by this review.**

A useful restricted target for a two-sided analogue is a T2/T3a move (N*) in which every expanded singleton is already an ordinary unit on its respective side. This excludes M.3 through its explicit (U2) obstruction.

A possible route is:

1. Identify rewritten pair types through the kernel bijection.
2. Saturate components under whole source and target expansions.
3. Decode a component on both sides.
4. Establish simultaneous occurrence and (U1).
5. Decompose each decoded family into the assumed singleton unit blocks and ordinary pair blocks.
6. Apply Lemma 33.17, then prove the restriction identity and reconstruct (B′).

For general (R), existing unit maps must also be incorporated without assuming that they act member by member.

The uncompleted part is a general saturation-and-locality argument ensuring the required block decomposition after both decodings. Source uniqueness and \((*)\) alone cannot supply (U2), as M.3 demonstrates.

No pair genuinely requiring (R) rather than a chain of the other allowed moves is certified here. Nonconstant \(\delta\), the classifier’s negative outputs, and failure of a single (B′) do not provide such a certificate.

## 8. Verification record

The final independent verification execution exited successfully. Programs and results are retained in the assigned working folder (now [`v29/referee/ans371/`](../scripts/general-intervals/v29/referee/ans371/)):

- `check.py`, `check_results.json`;
- `audit.py`, `audit_results.json`;
- execution logs.

The programs import no author modules. Multiset and packing primitives adapt the referee’s earlier independent checker. Verification covered M.3, M.6, the Section 6 counterexample, and the complete isomorphism lists for residual pairs 2–5. Aggregate search counts were audited from logs rather than independently rerun.

No network access or external priority search was performed; no novelty claim is made. No answer file was written.