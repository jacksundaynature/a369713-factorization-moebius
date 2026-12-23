# ANS-336: From branchwise lifting to (A)

**Verdict.** The proposed route does not prove (A) in every rank.

- **PROVED:** Corrected transport holds for safe side realizations, assuming BL and the equivariance of \(E\).
- **PROVED:** Observation L is false for this corrected safe definition. A counterexample has rank five and 77 elements.
- **PROVED:** Equality of the entire slice data does not imply that two outer atoms are in the same pointed automorphism orbit. The smallest remaining example in the supplied rank-five/six catalogues has 69 elements.
- **PROVED:** There is an exact condition for a correction to preserve all currently correct marks and decrease the number of incorrect ones.
- **CONJECTURAL / UNRESOLVED:** Existence of these corrections for arbitrary actual arithmetic presentations.

None of the examples below disproves (A) or Conjecture 9.39: no second global arithmetic presentation with an incompatible marking is constructed.

## 1. Corrected definitions and transport

Write
\[
A_s=\{c_s^3,x_se_s\},\qquad B_s=\{c_s^2,c_sx_se_s\}.
\]
A realization is **safe** if no \(A_s\) packs into it, for any \(\Delta\) element \(s\).

For an unprotected \(t\), define
\[
\mathcal R_{\mathrm{side}}^{\mathrm{safe}}(t)
 =
 \{R:R\text{ is safe and contains no representative of }t\},
\]
and
\[
I_{\mathrm{side}}^{\mathrm{safe}}(t)
 =
 \left(\bigcup_{R\in\mathcal R_{\mathrm{side}}^{\mathrm{safe}}(t)}
 q(\downarrow R)\right)\setminus\{\hat1\}.
\]
Then put
\[
F_d^{\mathrm{safe}}
 =\{z\in P_0:E(d,z)\in I_{\mathrm{side}}^{\mathrm{safe}}(t)\},
\qquad
L^{\mathrm{safe}}
 =\{b\text{ outer}:F_b^{\mathrm{safe}}\ne\varnothing\}.
\]

These are branch images, not necessarily order ideals.

There is also a relative definition for a specified \(\beta:P\to P'\): retain exactly the side realizations belonging to \(D_\beta\). Denote the resulting sets by
\[
I_{\mathrm{side}}^\beta,\qquad F_d^\beta,\qquad L^\beta.
\]
The target uses \(D'_{\beta^{-1}}\). These relative sets depend on \(\beta\).

### PROVED — Corrected transport

For either definition,
\[
\beta(I_{\mathrm{side}}^*)=I_{\mathrm{side}}^{\prime *},
\qquad
\beta_0(F_d^*)=F_{\beta_\Delta d}^{\prime *},
\qquad
\beta_\Delta(L^*)=L^{\prime *}.                         \tag{1}
\]

Here the target asterisk means the corresponding safe definition or the inverse-admissible definition.

**Proof.** BL gives a bijection between admissible realizations and their target realizations, together with equality of their transported branch images. Containment of a representative of \(t\) is preserved by the commuting principal isomorphism, so side realizations correspond.

For the safe definition, safety is preserved as well. Otherwise a small representative below the target realization pulls back to a small representative below the source realization: among the two representatives of a \(\Delta\) element, its six-element principal poset distinguishes the small one.

This proves the first equality. Now use the assumed coordinate identity
\[
\beta E(d,z)=E'(\beta_\Delta d,\beta_0z)
\]
to obtain the second equality directly from membership. The third follows by taking nonempty outer slices. ∎

**Where the assumptions are used.** BL supplies the realization and branch-image correspondence. Equivariance of \(E\) supplies the coordinate transport. Neither assumption proves Observation L.

The status of the relevant frozen statements is therefore:

| Frozen location | Verdict |
|---|---|
| Lemma 10, lines 341–347 | **CORRECT — PROVED conditionally.** Its membership argument applies to the corrected definitions above. |
| Observation L, line 351 | **WRONG for the safe replacement.** The counterexample follows below. This does not refute the original, unrestricted numerical observation. |
| Corollary 11, lines 383–385 | **CORRECT as a conditional implication.** Its Observation L hypothesis is unavailable for the safe replacement. |
| Counts at line 387, transferred unchanged to corrected slices | **GAP.** Changing the realization collection changes the slices and requires new verification. |

## 2. Observation L fails for safe side realizations

### PROVED — A rank-five counterexample

Take
\[
W=(4,5,6^4,7^2,8),\qquad y=(11,12,14,18),
\]
and
\[
(c,x,e)=(6,5,7).
\]
Thus
\[
m=\langle57\rangle,\qquad h=\langle666\rangle,
\]
and
\[
W_0=(4,6,7,8),\qquad y_0=(11,14).
\]

All realizations are the following:
\[
\begin{aligned}
S_1&=\{468,56,66,77\},\\
T_B&=\{47,567,66,68\},\\
T_A&=\{47,57,666,68\},\\
S_2&=\{477,56,66,68\},\\
U&=\{48,56,666,77\}.
\end{aligned}                                                   \tag{2}
\]
Concatenation denotes entries of one group.

This list can be obtained by hand: the groups of sums \(11,12,14,18\) that can participate are respectively
\[
\{47,56\},\quad
\{48,57,66\},\quad
\{68,77\},\quad
\{468,567,666,477\}.
\]
Checking disjoint contents gives exactly (2).

The pair is reduced and sum-free: every permitted nontrivial group sum exceeds every input value.

The element \(t\) is unprotected:

- **U1:** \(6^2 57\) has sum \(24>18\), so it is not a group.
- **U2:** The distinguished output \(18\) cannot merge further. Once it occupies the output \(18\), attaching anything to \(12\) produces a value exceeding the other available outputs.
- **U3:** The residual realization is uniquely \(\{47,68\}\); neither pair has sum \(12\).

There are two \(\Delta\) cores, with outer pairs \(57\) and \(48\), both centred at \(6\). Consequently the safe realizations are exactly
\[
S_1,\quad T_B,\quad S_2.
\]
Of these, the safe side realizations for the chosen \(t\) are \(S_1,S_2\).

Now
\[
P_0=[(4,6,7,8),(11,14)]
\]
is the four-element Boolean interval, with elements
\[
0_0=(4,6,7,8),\quad
u=(6,8,11),\quad
v=(4,7,14),\quad
1_0=(11,14).
\]

First,
\[
E(m,1_0)=(6,6,6,11,12,14).
\]
It has the representative
\[
\{48,56,77\}\preceq S_1.
\]
Hence
\[
1_0\in F_m^{\mathrm{safe}}.                              \tag{3}
\]

On the other hand, every representative of each \(E(h,z)\), \(z\in P_0\), must contain the literal group \(666\):

| \(z\) | Required groups |
|---|---|
| \(0_0\) | \(666\) |
| \(u\) | \(666,47\) |
| \(v\) | \(666,68\) |
| \(1_0\) | \(666,47,68\) |

To justify the table, content uniqueness fixes the merged content. Whenever the sum \(11\) occurs, its group is forced to be \(47\); whenever the sum \(14\) occurs, its group is forced to be \(68\). The remaining merged content is \(666\).

Neither \(S_1\) nor \(S_2\) contains \(666\). Therefore
\[
F_h^{\mathrm{safe}}=\varnothing.                         \tag{4}
\]

Equations (3)–(4) prove
\[
\boxed{\quad
m\in L^{\mathrm{safe}}
\quad\text{but}\quad
F_h^{\mathrm{safe}}=\varnothing.
\quad}
\]

The unrestricted side realization \(U\) supplies the missing \(h\)-witness. It is excluded from the safe collection because it contains the small representative \(\{666,48\}\) of the other \(\Delta\) element.

This identifies the failure in transferring the original argument: constructions preserving “beside \(t\)” need not preserve safety with respect to other \(\Delta\) elements.

### COMPUTER-ASSISTED — Size and scope

Independent reconstruction gives
\[
|P|=77,\qquad
\text{rank sizes }(1,9,25,29,12,1).
\]

On the supplied complete rank-five catalogue, safe Observation L fails at **21 of the 235** unprotected points. Its smallest counterexamples have 77 elements. No safe counterexample occurred among the 194 supplied rank-six unprotected points with at most 77 elements.

These minimality statements depend on completeness of the supplied catalogues; the counterexample itself has the hand proof above.

### The admissible alternative

**CONJECTURAL / UNRESOLVED in every rank.**
The counterexample does not refute
\[
F_m^\beta\ne\varnothing
\iff
F_h^\beta\ne\varnothing.                                \tag{5}
\]
The removed realizations depend on the marks actually moved by \(\beta\), rather than on all small representatives.

**COMPUTER-ASSISTED.** Equation (5) held in all 16,538 pointed isomorphism cases tested between the rank-five presentations described below. I do not have an all-rank proof of (5).

## 3. The smallest remaining example: 69 elements

### PROVED — Even the full slice pattern can be symmetric outside the mark orbit

Take
\[
W=(3^2,4,5^3,6,7^2),\qquad y=(9,10,11,15),
\]
with
\[
(c,x,e)=(5,3,7).
\]
Write
\[
m=\langle37\rangle,\qquad
a=\langle35\rangle,\qquad
b=\langle57\rangle.
\]

The realizations are exactly
\[
\begin{aligned}
R_B&=\{357,36,47,55\},\\
R_A&=\{36,37,47,555\},\\
S&=\{357,37,45,56\}.
\end{aligned}                                                   \tag{6}
\]

One direct enumeration is to choose the classes of sums \(9\) and \(11\). The viable choices are \(36,47\), leaving either \(37,555\) or \(55,357\), and \(45,56\), leaving \(37,357\). The possible larger classes of sums \(9,10,11,15\) produce no additional complete partition.

The pair is reduced and sum-free. The potentially problematic small sums \(3+3=6\) and \(3+4=7\) never occur inside a class of (6).

Again U1–U3 hold:

- \(5^2 37\) has sum \(20>15\).
- Outputs \(10,15\) remain frozen.
- The residual pair
  \[
  P_0=[(3,4,6,7),(9,11)]
  \]
  has the unique realization \(\{36,47\}\), with no residual pair of sum \(10\).

There is only one \(\Delta\) element. The realization \(S\) is its only side realization and is safe. Thus ordinary and safe slices coincide here.

Let
\[
0_0=(3,4,6,7),\qquad 1_0=(9,11).
\]
A literal content-and-packing calculation gives
\[
\boxed{
F_m=F_a=F_b=\{0_0\},\qquad F_h=\{1_0\}.
}                                                            \tag{7}
\]
For example, all three outer pairs occur in the class \(357\) of \(S\), giving the bottom witnesses. The top \(h\)-witness is
\[
\{357,45,56\}\preceq S,
\]
whose value equals \(E(h,1_0)\).

In fact, the **entire collection** \((F_d)_{d\in\Delta}\) is symmetric under every permutation of the three outer atoms. Put
\[
k=\langle55\rangle,\qquad v=\langle357\rangle,
\]
and let \(k\sqcup r\) denote the core family \(\{55,\text{pair representing }r\}\). The complete table is
\[
\begin{array}{c|c}
d&F_d\\ \hline
0,\ m,\ a,\ b,\ v&\{0_0\}\\
k,\ h,\ k\sqcup m,\ k\sqcup a,\ k\sqcup b&\{1_0\}\\
t&\varnothing .
\end{array}                                                   \tag{8}
\]

Nevertheless, every automorphism fixing \(t\) fixes \(m\).

To see this without enumerating automorphisms, consider rank-two elements with exactly one lower atom. The family
\[
\{37,37\}\preceq S
\]
gives such an element over \(m\). There is no corresponding element over \(a\) or \(b\).

Indeed, a rank-two family is a triple or two pairs. A triple with only one lower atom is a pure repeated triple, whose atom is an equal-entry pair. Our three outer atoms are distinct-entry pairs. Therefore a rank-two element with sole lower atom \(a\) or \(b\) would require respectively
\[
\{35,35\}\quad\text{or}\quad\{57,57\}.
\]
Neither family packs into any realization in (6).

Thus the order property
\[
\exists u,\quad \operatorname{rk}u=2,\quad
\mathrm{LC}(u)=\{r\}                                     \tag{9}
\]
holds for \(r=m\), and fails for \(r=a,b\). It follows that
\[
\operatorname{Aut}(P)_t m=\{m\}.                          \tag{10}
\]

Equations (7)–(10) refute
\[
F_m=F_b
\ \Longrightarrow\
b\in\operatorname{Aut}(P)_t m.
\]
They also show that retaining every \(F_d\), including their positions inside \(P_0\), does not repair this implication.

### Why \(C(t)\) does not resolve this example

The proper upper elements above \(t\) are its two rank-four covers. Each has lower interval \(C_1\cong\Delta\times B_1\), whose automorphisms permute all three outer atoms. Hence
\[
C(t)=\{m,a,b\}.
\]
Observation L leaves all three candidates because \(F_h\ne\varnothing\) and \(L=\{m,a,b\}\).

The artificial marking \(n(t)=a\) therefore satisfies the separate proper-lower-interval conditions and the full slice pattern. It is not globally attainable by an automorphism, by (9).

**This is an obstruction to the proposed sufficient information, not a counterexample to (A).** The artificial marking has not been realized by a second global arithmetic presentation.

### COMPUTER-ASSISTED — Minimality

The reconstructed interval has
\[
|P|=69,\qquad
\text{rank sizes }(1,8,24,26,9,1),
\]
and eight automorphisms.

The complete supplied rank-five inputs reproduce exactly the stated **21** points left by \(C(t)\) and ordinary Observation L. Their smallest interval has 69 elements. Among these 21 points, **18** still have an atom outside the pointed mark orbit with exactly the same \(F\)-set as the mark.

I also reconstructed all **154** supplied rank-six unprotected points with at most 69 elements. None remains after the ordinary \(C(t)+L\) rule. Thus 69 is the minimum among the stated remaining rank-five/six cases, conditional on catalogue completeness.

I did not reconstruct all 1,275 remaining rank-six points.

## 4. “The same position in the admissible diagram” needs a precise meaning

The full diagram includes its quotient information. Forgetting that information is insufficient.

### PROVED — A safe-family-poset symmetry need not descend to \(P\)

Already take
\[
W=(1,2,3^3,4^3),\qquad y=(6,9,9),
\qquad(c,x,e)=(3,2,4).
\]
Its realizations are
\[
\{144,234,33\},\qquad \{144,24,333\}.                     \tag{11}
\]
There is one unprotected \(\Delta\) element, with mark \(m=\langle24\rangle\). There are no side realizations, so all \(F_d\) are empty.

On the safe-family poset, exchange the groups
\[
23\longleftrightarrow24
\]
and fix every other group. This is an order automorphism: it permutes two pair refinements of the class \(234\). It fixes
\[
B_t=\{33,234\},\qquad \langle333\rangle,
\]
and carries the mark atom to \(\langle23\rangle\).

But the safe families
\[
f=\{14,234\},\qquad g=\{144,23\}
\]
satisfy
\[
q(f)=q(g):
\]
their contents agree and their group sums are \(5,9\). The displayed permutation fixes \(f\) and sends \(g\) to \(\{144,24\}\), which has different content. Consequently their images no longer have equal quotient values.

The permutation does not preserve the fibre relation and does not descend to an automorphism of \(P\).

**COMPUTER-ASSISTED.** This interval has 42 elements. Its pointed mark orbit is
\[
\{\langle24\rangle,\langle34\rangle\},
\]
which excludes \(\langle23\rangle\).

Therefore:

- Equality of slices is insufficient.
- Symmetry of the retained family poset, even fixing the large representative and chain coatom, is insufficient.
- The quotient fibres and their incidence with the base poset must be retained.

If “the same position” means an automorphism of the complete admissible diagram **including its base \(P\)** that carries the relevant atom to \(b\), then the desired automorphism of \(P\) is already part of that hypothesis. That interpretation is sufficient by definition.

BL supplies an isomorphism between two relative diagrams. It does not turn it into a self-automorphism of one presentation with prescribed effects on marks.

In the 69-element example, information beyond the slices that distinguishes the pointed orbit is the simultaneous packing of two copies of an outer pair, equivalently (9). This information is preserved. I have not proved that it yields a presentation-independent marking rule in every rank.

## 5. Simultaneous correction: the exact equations

Let
\[
n(s)=\beta^{-1}\bigl(m'(\beta s)\bigr),
\]
and let
\[
S=\{s:n(s)=m(s)\}
\]
be the currently correct \(\Delta\) elements.

For \(\alpha\in\operatorname{Aut}(P)\), replace \(\beta\) by
\[
\gamma=\beta\alpha.
\]
Its pulled-back marking is
\[
n_\gamma(s)=\alpha^{-1}n(\alpha s).
\]
Consequently:

### PROVED — Exact preservation condition
\[
\boxed{
\gamma\text{ preserves the mark at }s
\iff
\alpha(m(s))=n(\alpha s).
}                                                            \tag{12}
\]

This specifies exactly what a correction must preserve. It need not literally fix every currently correct point if it satisfies the equations in (12).

For a correction that fixes the chosen \(t\), one needs
\[
\alpha(t)=t,\qquad \alpha(m(t))=n(t).                     \tag{13}
\]
To retain every currently correct mark, one additionally needs
\[
\alpha(m(s))=n(\alpha s)\qquad(s\in S).                   \tag{14}
\]

A convenient stronger requirement is
\[
\alpha(s)=s,\qquad \alpha(m(s))=m(s)\qquad(s\in S).       \tag{15}
\]
Thus a pointed correction must be sought in the stabilizer of the previously corrected marked pairs, not merely in \(\operatorname{Aut}(P)_t\).

If (13) and (15) hold, the correct set increases by at least \(t\), so the number of incorrect marks strictly decreases.

Separate memberships
\[
n(t)\in\operatorname{Aut}(P)_t m(t)
\]
do not establish existence inside these smaller stabilizers.

### COMPUTER-ASSISTED — Tests

Across the 16,214 rank-five isomorphisms tested, 9,440 moved a mark. For every moved point, an automorphism satisfying (13) and (15) existed. These comparisons had only one moved mark each, so this does not test a general interaction between several moved marks.

For an explicit two-mark test, I independently constructed
\[
\Delta\times\Delta
 =
[(1,3^3,5,100,300^3,500),(6,9,600,900)].
\]
It has 121 elements and 72 automorphisms:

| Moved marks | Automorphisms |
|---:|---:|
| 0 | 8 |
| 1 | 32 |
| 2 | 32 |

All 96 prescribed moved-point corrections succeeded while fixing both \(\Delta\) elements and retaining every already correct mark. This is a product example, not an all-rank independence theorem.

## 6. Exact remaining statements

### PROVED — The weakest monotone correction condition is equivalent to (A)

For two actual arithmetic presentations, consider:

> **Augmentation.** Whenever \(\beta\) has an incorrect mark, there are an incorrect \(t\) and \(\alpha\in\operatorname{Aut}(P)\) such that
> \[
> \alpha(m(s))=n(\alpha s)
> \qquad\text{for every }s\in S\cup\{t\}.                 \tag{16}
> \]

No pointwise fixing of the \(\Delta\) elements is required.

If augmentation holds, (12) preserves every correct mark and corrects at least one additional mark. Iteration terminates after at most the number of \(\Delta\) elements, proving (A).

Conversely, if (A) holds, choose a mark-preserving isomorphism \(\kappa:P\to P'\) and set
\[
\alpha=\beta^{-1}\kappa.
\]
Then (16) holds for every \(\Delta\) element. Thus augmentation is necessary and sufficient.

**CONJECTURAL / UNRESOLVED:** Existence in (16) in every rank. BL and the slice data do not supply it here.

### PROVED — A concrete equivalent compatibility problem under induction

The exact gluing reduction of ANS-334 remains applicable.

Assuming the lower-rank conjecture, choose a coatom bijection \(\pi\) and mark-preserving isomorphisms
\[
\kappa_z:[0,z]\longrightarrow[0,\pi(z)].
\]
What remains is to choose them so that
\[
\kappa_z(x)=\kappa_w(x)
\quad
\text{whenever }x\le z,w,\quad\operatorname{rk}x\le3.      \tag{17}
\]

Agreement through rank three implies agreement on each full overlap: above rank three, Theorem 3.5 determines an element from its lower covers. The local maps then glue. Their union is surjective on the proper part, hence bijective because the two intervals have equal size; it and its inverse preserve order. Adding the top gives one isomorphism preserving all marks.

Conversely, a global marked isomorphism supplies these compatible local maps.

**CONJECTURAL / UNRESOLVED:** For two actual arithmetic presentations, the individually nonempty local marked-isomorphism sets admit choices satisfying (17), for some coatom matching.

The 69-element example shows why one cannot replace actual global arithmetic realizability by separate proper-interval conditions plus all the slices.

## 7. Verification and limitations

All computations used programs in the designated working folder. The literal family checker was my independently written checker from REQ-335; no author enumeration implementation was imported. For the principal examples, a second checker from REQ-334, based on direct multiset merging, independently reproduced the realizations, cover graphs and automorphism counts.

Catalogue files were used as **input witnesses**, so catalogue-based completeness and minimality retain that explicit dependency.

| Check | Completed scope and result |
|---|---|
| Independent bounded generation | Values \(1,\ldots,7\), ranks four and five: 983 unprotected pointed presentations; ordinary L had no failure, safe L had six. |
| Complete supplied rank-five witnesses | 568 \(\Delta\) points; 235 unprotected points in 224 presentations. Reproduced the original 21 remaining points; safe L failed at 21 points. |
| Small rank-six witnesses | All 194 supplied unprotected points with at most 77 elements, including all 154 with at most 69; no remaining ordinary case or safe-L failure in this range. |
| Cross-presentation transport | 16,214 isomorphisms and 16,538 unprotected pointed cases; all 181,918 safe slice transports and all 181,918 admissible slice transports passed. |
| Admissible Observation L | Passed in all 16,538 pointed cases; no all-rank proof obtained. |
| Explicit obstructions | Rechecked the 77-element safe-L failure, all six symmetries of the complete slice table in the 69-element example, and the fibre-breaking safe-poset symmetry in the 42-element example. |
| Simultaneous corrections | Rank-five checks and all 96 moved-point corrections in \(\Delta\times\Delta\) passed. |

Reproduction commands, from the working folder:

```sh
python3 -B scan336.py 7
python3 -B catalog336.py
python3 -B small6_336.py
python3 -B transport336.py
python3 -B corrections336.py
python3 -B product336.py
python3 -B verify336.py
python3 -B final_checks336.py
```

The consolidated assertion check returned `PASS`.

No network was used. No Lean run was performed. Prior-work comparison was limited to the supplied local paper, frozen note and earlier reports; no external novelty claim is made.

**Final status:** The safe version of Observation L and the slice-equality orbit criterion are refuted. The admissible version of L and the simultaneous augmentation/compatibility statement remain unresolved in every rank. Therefore this work does not establish (A), and does not extend Conjecture 9.39 beyond the already established ranks.