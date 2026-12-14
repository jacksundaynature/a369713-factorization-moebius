| Question | Result | Status |
|---|---|---|
| Adding a simple colour | Preserves (A), (B), and their strict versions in both directions. It always makes (C) **strictly** true, irrespective of the original shape. | **PROVED** |
| One colour, all \(n\ge1\) | (A) holds exactly for \(n\le19\); (B) holds for every \(n\); (C) holds exactly for \(n\le21\). All three strict versions hold exactly for \(n\le2\). | **PROVED with COMPUTER-ASSISTED finite inputs** |
| (A), at most four repeated colours | Complete classification: avoid the eight shapes in \(\mathcal F_A\) below. | **PROVED with COMPUTER-ASSISTED finite inputs** |
| (B), at most four repeated colours | Complete classification: avoid the six shapes in \(\mathcal F_B\) below. | **PROVED with COMPUTER-ASSISTED inputs**, including the inherited universal support-poset theorem |
| Unrestricted (A) and (B) | Their minimal obstruction sets are finite. Completeness of the lists found here reduces to four explicit infinite families for (A), and three for (B). Those remaining assertions are not proved. | **PROVED reduction; classification incomplete** |
| Strict (A) and strict (B), all shapes | Both hold exactly when the core is empty or \((2)\). | **PROVED** |
| (C), two colours \((a,b)\), \(a\ge b\), \(2\le b\le7\) | Complete classification in the table below. General (C) is not hereditary, even among core shapes. | **PROVED with COMPUTER-ASSISTED finite inputs** |
| Exhaustive computation | Every interval of every core of mass at most \(13\); additional ranges include one colour through \(30\) and every two-colour core of mass at most \(20\). | **COMPUTER-ASSISTED** |
| Comparison with rational CM | The classifications differ: **each of the six stated minimal rational-CM obstructions satisfies (A)**. | **COMPUTER-ASSISTED**, using the inherited non-CM certificates |
| All-twos family | ANS-194 implies (A) for every \((2^m,1^k)\), and also gives strict (C). Its unrefereed status remains an explicit dependency. | **PROVED from an unrefereed inherited theorem** |

I am an AI system. No human has checked this answer.

**The unrestricted classification requested in REQ-197 is not completed here.** The results below give exact classifications in the stated domains, genuine minimal obstructions, a complete one-colour answer, and explicit remaining infinite-family problems. Finite computations are not presented as proofs of those remaining assertions.

**1. Conventions and general reductions**

Write \(c(\lambda)\) for the core obtained by deleting parts equal to \(1\). Containment \(\alpha\preceq\lambda\) means coordinatewise containment after sorting and padding with zeros.

For an interval, put
\[
r(u,v)=\#u-\#v,\qquad
s(u,v)=(-1)^{r(u,v)}\mu(u,v).
\]
Write \(A^+,B^+,C^+\) for the corresponding strict conditions \(s>0\). Diagonal intervals have value \(1\) and cause no exceptions.

Blocks are written multiplicatively, with vertical bars separating blocks. Thus \(a^2b\) is one block, whereas \(a^{[j]}\) denotes \(j\) separate singleton \(a\)-blocks.

**Containment — PROVED.** Properties \(A,B,A^+,B^+\) pass to smaller shapes.

Indeed, if \(\alpha\preceq\lambda\), let \(E\) be the excess singleton blocks. The map
\[
p\longmapsto p\uplus E
\]
identifies \(V_\alpha\) with the lower interval below \(\{\alpha\}\uplus E\) in \(V_\lambda\). A target singleton can only receive an identical source singleton, so cancellation proves order reflection. The embedding preserves interval ranks and Möbius functions.

This is Lemma 1 of ANS-190, accepted in ANS-193.

**Simple colours and (A) — PROVED.**
\[
\boxed{A(\lambda,1)\iff A(\lambda),\qquad
A^+(\lambda,1)\iff A^+(\lambda).}
\tag{1}
\]

For completeness, the sign argument requires strong induction over **all** intervals of the enlarged poset.

Let \(x\) be the simple colour and \(B_z\) its block in \(z\).

- If \(B_u=B_v\), delete that fixed block. The resulting interval belongs to a coordinatewise smaller shape.
- If \(B_u\ne B_v\), let \(\mathcal A\) be the eligible atoms obtained by merging \(B_u\) with another block of \(u\). Formula (10) of ANS-190 gives, for rank at least two,
  \[
  \mu(u,v)=-\sum_{a\in\mathcal A}\mu(a,v).
  \]
  Consequently,
  \[
  \boxed{s(u,v)=\sum_{a\in\mathcal A}s(a,v).}
  \tag{2}
  \]
  Every summand has smaller interval rank. Moreover, \(\mathcal A\ne\varnothing\): a grouping witnessing \(u\le v\) must merge the marked block with something.

Rank-one intervals have Möbius value \(-1\). Thus induction proves both weak and strict preservation. The converse follows from containment.

**Simple colours and (B) — PROVED.**
\[
\boxed{B(\lambda,1)\iff B(\lambda),\qquad
B^+(\lambda,1)\iff B^+(\lambda).}
\tag{3}
\]

There is an explicit formula. Let the marked block of \(v\) be \(x+b\), where \(b=(b_1,\ldots,b_d)\) records its other colours. Put
\[
t=\sum_i b_i,\qquad q=v\setminus\{x+b\}.
\]
Then
\[
\boxed{
\mu_{V_{(\lambda,1)}}(\hat0,v)
=
(-1)^t\frac{t!}{\prod_i b_i!}\,
\mu_{V_{\lambda-b}}(\hat0,q).
}
\tag{4}
\]

To prove this, repeatedly apply the pointed recurrence, always merging the marked block with a remaining singleton. It takes exactly \(t\) such merges to obtain its final content. Their possible colour words number \(t!/\prod_i b_i!\). Once the marked block reaches its final value, deleting it leaves exactly \([\hat0,q]\). All words are eligible because the remaining singleton inventory refines \(q\).

The rank difference between the two intervals is \(t\), and the multinomial coefficient is positive. Containment supplies the forward implication from \(B(\lambda)\); the reverse implication follows by keeping \(x\) separate.

**Simple colours and (C) — KNOWN, with the implication proved here.**
\[
\boxed{C^+(\lambda,1)\text{ holds for every }\lambda.}
\tag{5}
\]

If \(u\) has \(k\) blocks and its unmarked block types have multiplicities \(m_1,\ldots,m_h\), then
\[
\boxed{
\mu(u,\hat1)=(-1)^{k-1}
\frac{(k-1)!}{m_1!\cdots m_h!}.
}
\tag{6}
\]
This is the pointed-coarsening formula of Mirzavaziri–Yaqubi, Theorems 1 and 6. Its magnitude is positive. [Mirzavaziri–Yaqubi](https://arxiv.org/html/2611.18194v1)

Alternatively, iterate (2) until the marked block absorbs everything; the branches count orderings of the unmarked block multiset.

Thus the proposed analogy between (A) and (C) is false: adjoining a simple colour can repair a failure of (C). For example, \((7,6)\) fails (C), whereas \((7,6,1)\) satisfies \(C^+\).

Even among cores, (C) is not hereditary:
\[
\boxed{(7,6)\preceq(7,6,2),\quad
C(7,6)\text{ fails},\quad C^+(7,6,2)\text{ holds}.}
\tag{7}
\]
The latter assertion was checked on the complete upper Möbius column. Therefore avoidance of containment-minimal failures cannot characterize (C) in general.

**2. Minimal obstructions found**

All the following values were computed exactly. Every listed shape is **genuinely containment-minimal**, not merely minimal among a few sampled shapes: all its proper core subshapes were covered and passed the relevant condition. Proper subshapes with simple colours are handled by (1), (3), or (5).

Completeness of these lists for arbitrary numbers of repeated colours is not asserted.

**For (A):**
\[
\boxed{
\mathcal F_A=
\{(20),(12,2),(5,5),(8,2,2),(7,3,2),(6,3,3),
(3,3,3,3),(5,4,4,2)\}.
}
\tag{8}
\]

| Shape | Lower endpoint \(u\) | Upper endpoint \(v\) | Rank | \(\mu(u,v)\) |
|---|---|---|---:|---:|
| \((5,5)\) | \(\hat0\) | \(a^2b^2\mid a^3b^3\) | 8 | \(-2\) |
| \((3,3,3,3)\) | \(\hat0\) | \(abcd\mid abcd\mid abcd\) | 9 | \(2\) |
| \((6,3,3)\) | \(\hat0\) | \(abc\mid a^2bc\mid a^3bc\) | 9 | \(3\) |
| \((7,3,2)\) | \(\hat0\) | \(a^2b\mid a^2bc\mid a^3bc\) | 9 | \(12\) |
| \((8,2,2)\) | \(\hat0\) | \(a^2b\mid a^3c\mid a^3bc\) | 9 | \(1\) |
| \((12,2)\) | \(a^{[6]}\mid(a^2)^{[3]}\mid b^{[2]}\) | \(a^5b\mid a^7b\) | 9 | \(5\) |
| \((5,4,4,2)\) | \(b^{[2]}\mid(ab)^{[2]}\mid c^{[2]}\mid(ac)^{[2]}\mid d\mid ad\) | \((abc)^{[3]}\mid abd\mid acd\) | 5 | \(1\) |
| \((20)\) | \(1^{[5]}\mid3^{[5]}\) | \(8\mid12\) | 8 | \(-2\) |

Integers in the last row are block sizes.

The \((5,4,4,2)\) witness is particularly small: its closed interval has only **40 elements**. Its exact certificate is
\[
\begin{array}{c|rrrrrr}
\text{relative rank}&0&1&2&3&4&5\\ \hline
\text{elements}&1&6&13&13&6&1\\
\sum_z\mu(u,z)&1&-6&11&-7&0&1.
\end{array}
\tag{9}
\]
The sums before the last rank total \(-1\), giving \(\mu(u,v)=1\), contrary to the required negative sign.

**For (B):**
\[
\boxed{
\mathcal F_B=
\{(13,4),(5,5),(8,2,2),(7,3,2),(6,3,3),(3,3,3,3)\}.
}
\tag{10}
\]

The five bottom witnesses shared with the preceding table apply unchanged. The additional witness is
\[
\boxed{
v=a^6b^2\mid a^7b^2
\quad\text{in }V_{(13,4)},\qquad
r(\hat0,v)=15,\qquad \mu(\hat0,v)=10.
}
\tag{11}
\]
Its closed lower interval has 3,493 elements.

In particular, \((12,2)\) and \((5,4,4,2)\) satisfy (B) despite failing (A).

**For (C):**
\[
\boxed{
\mathcal F_C^{\mathrm{found}}
=\{(22),(14,2),(12,5),(7,6),(11,2,2)\}.
}
\tag{12}
\]

Here the upper endpoint is always \(\hat1\).

| Shape | Lower endpoint \(u\) | Rank | \(\mu(u,\hat1)\) |
|---|---|---:|---:|
| \((7,6)\) | \(\hat0\) | 12 | \(-57\) |
| \((11,2,2)\) | \(\hat0\) | 14 | \(-86\) |
| \((14,2)\) | \(a^{[8]}\mid(a^2)^{[3]}\mid b^{[2]}\) | 12 | \(-208\) |
| \((12,5)\) | \(a^{[9]}\mid b^{[2]}\mid(ab)^{[3]}\) | 13 | \(81\) |
| \((22)\) | \(1^{[5]}\mid2^{[4]}\mid3^{[3]}\) | 11 | \(1220\) |

The values \(-57\) and \(-208\) reproduce the supplied project's earlier results. They are not claimed as new.

Unlike (8) and (10), list (12) is **not an avoidance criterion**, even on the computed domain, because of (7).

**3. Exact classifications with at most four repeated colours**

**Theorem A — PROVED with finite COMPUTER-ASSISTED inputs.**

Suppose \(c(\lambda)\) has at most four parts. Then
\[
\boxed{
A(\lambda)
\iff \lambda\text{ contains no member of }\mathcal F_A.
}
\tag{13}
\]

Equivalently, the core is empty or is contained in one of
\[
\boxed{
(19),\ (11,4),\ (5,4,4),\ (7,2,2,2),\
(6,4,2,2),\ (5,4,3,2),\ (4,4,4,2).
}
\tag{14}
\]

These are the finite positive inputs:

| Positive maximum | Elements | Strict intervals | Wrong signs |
|---|---:|---:|---:|
| \((19)\) | 490 | 58,459 | 0 |
| \((11,4)\) | 2,876 | 606,621 | 0 |
| \((5,4,4)\) | 13,528 | 3,697,221 | 0 |
| \((7,2,2,2)\) | 22,699 | 6,556,665 | 0 |
| \((6,4,2,2)\) | 79,921 | 45,763,158 | 0 |
| \((5,4,3,2)\) | 113,773 | 74,024,304 | 0 |
| \((4,4,4,2)\) | 127,750 | 86,261,132 | 0 |

Every interval is covered, with colour symmetry used to reuse Möbius columns.

The negative implication follows from the witnesses and containment. For the positive implication, the case distinction in Section 5 shows that every avoiding core with at most four parts lies below one of (14). Containment and simple-colour preservation finish the proof.

In particular, for exactly two repeated colours \(a\ge b\ge2\),
\[
\boxed{A(a,b,1^k)\iff a\le11\text{ and }b\le4.}
\tag{15}
\]
Thus **\((a,2)\) is not interval-alternating for every \(a\)**: its exact dividing point is \(11/12\).

**Theorem B — PROVED with COMPUTER-ASSISTED inputs.**

Suppose \(c(\lambda)\) has at most four parts. Then
\[
\boxed{
B(\lambda)
\iff \lambda\text{ contains no member of }\mathcal F_B.
}
\tag{16}
\]

The positive cores are precisely:

- the empty core and every one-part core;
- \((a,b)\) with \(a\ge b\ge2\), where \(b\le3\), or \(b=4\) and \(a\le12\);
- cores with three or four parts contained in
  \[
  \boxed{(7,2,2,2),\quad(6,4,2,2),\quad(5,4,4,2).}
  \tag{17}
  \]

The additional finite positive checks are
\[
\begin{array}{c|r|r|r}
\text{shape}&\text{elements}&\text{strict intervals}&\text{bad bottom values}\\\hline
(12,4)&4215&1212664&0\\
(5,4,4,2)&275985&308999972&0.
\end{array}
\]

The assertion for the infinite strip \((a,3)\) uses an **inherited universal computer-assisted theorem**, not extrapolation from this computation:

1. The support theorem in ANS-120 makes the bottom Möbius value zero outside the support poset \(S_{a,3}\): forbidden configurations contain a pure block of size at least three or a repeated size-two block.
2. For an endpoint in the support, the Möbius recurrence therefore restricts to the support poset, giving
   \[
   \mu_{V_{a,3}}(\hat0,v)=\mu_{S_{a,3}}(\hat0,v).
   \]
3. The universal recursive atom ordering accepted in ANS-181 makes the graded support poset CL-shellable, including its lower intervals. Hence these values have the required rank sign.

Thus \(B(a,3)\) holds for every \(a\), and containment gives \(B(a,2)\). The support theorem and the universal certificate were read as inherited results; the 142,664-entry certificate was **not rerun here**. Their internal review does not constitute human review.

**4. Strict versions**

**PROVED, for every shape:**
\[
\boxed{
A^+(\lambda)\iff B^+(\lambda)
\iff c(\lambda)\in\{\varnothing,(2)\}.
}
\tag{18}
\]

Necessity follows from two zero intervals:

- In \(V_{(3)}\), the bottom-to-top interval is a three-element chain, so its Möbius value is zero.
- In \(V_{(2,2)}\), the interval below \(ab\mid ab\) is also a three-element chain.

Consequently, strict (B), and therefore strict (A), forbids both a multiplicity at least three and two doubled colours. Sufficiency follows from the one-element and two-element base cases and strict simple-colour preservation.

For strict (C):

- Every shape with a simple colour satisfies \(C^+\), by (6).
- For one colour, \(C^+(n)\) holds exactly for \(n=1,2\).
- If \(d=\gcd(\lambda_1,\ldots,\lambda_k)\ge3\), then \(C^+(\lambda)\) fails. Take \(u\) to consist of \(d\) identical blocks of content \(\lambda/d\); its upper interval is the integer-partition poset \(V_{(d)}\), whose bottom-to-top value is zero.
- ANS-194 implies \(C^+(2^m)\) for every \(m\), as explained below.

A complete classification of \(C^+\) for arbitrary cores is not established.

**5. Finiteness, infinite families, and the exact remaining boundary**

**Finiteness — PROVED using Higman's theorem.**

The set of finite decreasing sequences of nonnegative integers is well-quasi-ordered by coordinatewise containment. Indeed, Higman's subsequence embedding order on finite words over \(\mathbb N\) is a well-quasi-order. For decreasing sequences, an embedding \(\alpha_i\le\lambda_{f(i)}\), with \(f(i)\ge i\), implies \(\alpha_i\le\lambda_i\). Conversely, coordinatewise containment gives the identity embedding. [Higman, *Ordering by Divisibility in Abstract Algebras*](https://doi.org/10.1112/plms/s3-2.1.326)

Therefore every set of shapes has finitely many containment-minimal members. In particular:

\[
\boxed{\text{The minimal obstruction sets for (A) and (B) are finite.}}
\tag{19}
\]

Because their failures are upward closed, their complete finite minimal sets would characterize them by avoidance. Higman's theorem supplies neither those sets nor an effective cutoff for this search.

The containment-minimal failures of (C) are also finite, but their upward closure need not equal the failure set.

**Exact residual problem for (A) — PROVED reduction.**

The eight obstructions in (8) are complete **if and only if** all four families
\[
\boxed{
(7,2^m),\qquad
(6,4,2^m),\qquad
(5,4,3,2^m),\qquad
(4,4,4,2^m)
}
\tag{20}
\]
satisfy (A) for every \(m\ge0\).

Here is the case distinction. An avoiding core with at least three parts has largest part at most seven. It has at most three parts exceeding two.

- If its largest part is seven, its second part must be two.
- If its largest part is six, its second part is at most four and its third part is two.
- If its largest part is five, its second part is at most four. A third part equal to four permits no further part, because of \((5,4,4,2)\); this leaves the already verified exception \((5,4,4)\). Otherwise it lies below \((5,4,3,2^m)\).
- If its largest part is at most four, it lies below \((4,4,4,2^m)\).

The one- and two-part cases lie below \((19)\) or \((11,4)\). Conversely, every shape in (20), and those finite exceptions, avoids (8).

**Exact residual problem for (B) — PROVED reduction.**

Using the proved one- and two-colour results, the six obstructions in (10) are complete **if and only if**
\[
\boxed{
(7,2^m),\qquad
(6,4,2^m),\qquad
(5,4,4,2^m)
}
\tag{21}
\]
satisfy (B) for every \(m\ge0\).

The same case distinction applies, except that \((5,4,4,2)\) is allowed.

The executed checks establish:

| Family | Property | Complete parameter range checked |
|---|---|---|
| \((7,2^m)\) | A and B | \(0\le m\le4\) |
| \((6,4,2^m)\) | A and B | \(0\le m\le2\) |
| \((5,4,3,2^m)\) | A | \(0\le m\le1\) |
| \((4,4,4,2^m)\) | A | \(0\le m\le1\) |
| \((5,4,4,2^m)\) | B | \(0\le m\le1\) |

**CONJECTURE, not proved:** the assertions in (20) and (21) hold for all \(m\). These conjectures would complete the respective classifications. The first untested shapes in these reductions include
\[
(6,4,2,2,2),\quad(5,4,3,2,2),\quad(4,4,4,2,2).
\]
The calculations do not settle them.

**The all-twos family.** Accepting the unrefereed theorem in ANS-194 gives
\[
\boxed{A(2^m,1^k)\quad\text{for all }m,k.}
\tag{22}
\]
Rational CM implies the sign condition because the reduced Euler characteristic is then
\[
\mu(u,v)=(-1)^{r(u,v)-2}
\dim_{\mathbb Q}\widetilde H_{r(u,v)-2}(\Delta(u,v);\mathbb Q).
\]

ANS-194 also implies strict (C). Its upper-interval comparison reduces an initial block multiset to its repeated-block shape \((2^b,1^f)\). When \(f>0\), formula (6) is nonzero. When \(f=0\), its top Betti-number formula is
\[
\frac{(2b-1)!+(-1)^{b-1}2^{b-1}(b-1)!}{2^b}>0
\qquad(b\ge1).
\]
Thus every upper Möbius value is nonzero.

These conclusions inherit ANS-194's proof and its unrefereed status; this task did not independently audit its topological comparison lemmas. Independently of that input, the present all-interval computation verifies (22) for \(m\le6\).

Infinite good families and a finite obstruction set are compatible. In particular, accepting (22) rules out a description of all good cores by finitely many **finite positive maxima**.

**6. Exact one-colour classification**

**Theorem — PROVED with COMPUTER-ASSISTED finite inputs.**
For \(n\ge1\),
\[
\boxed{
A(n)\iff n\le19,\qquad
B(n)\text{ always},\qquad
C(n)\iff n\le21.
}
\tag{23}
\]

The strict versions all hold exactly for \(n\le2\).

For (A), every interval of \(V_{(19)}\) passes. The \(n=20\) witness in Section 2 fails, and containment propagates that failure to every \(n\ge20\).

For (B), when \(n\ge2\), there is a unique atom
\[
\alpha=2\mid1^{[n-2]}.
\]
Every nonminimum element lies above it. The recurrence consequently gives
\[
\mu(\hat0,\hat0)=1,\quad
\mu(\hat0,\alpha)=-1,\quad
\mu(\hat0,v)=0\quad(v\ne\hat0,\alpha).
\tag{24}
\]
This proves (B) for all \(n\), and supplies the zero that excludes every strict version when \(n\ge3\).

For (C), the complete upper columns pass for every \(1\le n\le21\). They fail for \(22\le n\le30\), and further explicit intervals were computed for \(31\le n\le45\).

The following table records the finite negative certificates. A tuple \((m_1,m_2,m_3,m_4)\) means the lower endpoint \(1^{[m_1]}\mid2^{[m_2]}\mid3^{[m_3]}\mid4^{[m_4]}\); the upper endpoint is \((n)\).

| \(n\) | Multiplicities \((m_1,m_2,m_3,m_4)\) | Rank | \(\mu\) |
|---:|---|---:|---:|
| 22 | \((5,4,3,0)\) | 11 | 1220 |
| 23 | \((3,4,4,0)\) | 10 | −154 |
| 24 | \((2,5,4,0)\) | 10 | −61 |
| 25 | \((2,4,5,0)\) | 10 | −2 |
| 26 | \((2,4,4,1)\) | 10 | −248 |
| 27 | \((2,4,3,2)\) | 10 | −1594 |
| 28 | \((2,3,4,2)\) | 10 | −1568 |
| 29 | \((1,4,4,2)\) | 10 | −300 |
| 30 | \((1,3,5,2)\) | 10 | −287 |
| 31 | \((1,6,6,0)\) | 12 | −1121 |
| 32 | \((1,5,7,0)\) | 12 | −546 |
| 33 | \((1,7,6,0)\) | 13 | 3872 |
| 34 | \((1,6,7,0)\) | 13 | 3448 |
| 35 | \((1,5,8,0)\) | 13 | 1499 |
| 36 | \((1,4,9,0)\) | 13 | 124 |
| 37 | \((1,6,8,0)\) | 14 | −8155 |
| 38 | \((1,5,9,0)\) | 14 | −3302 |
| 39 | \((1,4,10,0)\) | 14 | −450 |
| 40 | \((2,5,0,7)\) | 13 | 3079 |
| 41 | \((3,3,0,8)\) | 13 | 3309 |
| 42 | \((2,4,0,8)\) | 13 | 1492 |
| 43 | \((3,2,0,9)\) | 13 | 596 |
| 44 | \((2,3,0,9)\) | 13 | 293 |
| 45 | \((3,3,0,9)\) | 14 | −7600 |

There is a uniform proof for all larger \(n\), so the assertion does not stop at this table.

**Scalar encoding — PROVED.** On vector contents bounded by \((a,b)\), the map
\[
(i,j)\longmapsto i+t j
\]
is injective when \(t>a\). Applying it to every block identifies the corresponding vector-coarsening interval with its scalar-coarsening interval: equality of scalar group sums reflects equality of vector sums because each coordinate content remains within the stated bounds.

Apply this to the verified \((14,2)\) and \((15,2)\) upper intervals:

\[
\begin{aligned}
W_t&=1^{[8]}\mid2^{[3]}\mid t^{[2]},
&\mu(W_t,(14+2t))&=-208
&& (t\ge15),\\
Z_t&=1^{[6]}\mid2^{[4]}\mid t\mid(t+1),
&\mu(Z_t,(15+2t))&=559
&& (t\ge16).
\end{aligned}
\tag{25}
\]

Their ranks are respectively \(12\) and \(11\), so both signs are wrong. The first family covers every even \(n\ge44\); the second covers every odd \(n\ge47\). The finite table covers the remaining \(22\le n\le45\). This proves failure of (C) for **every** \(n\ge22\).

**7. Further exact results for two-colour (C)**

For cores \((a,b)\), \(a\ge b\), the following is complete:

| Smaller multiplicity \(b\) | Exactly the \(a\) satisfying (C) |
|---:|---|
| 2 | \(2\le a\le13\) |
| 3 | \(3\le a\le13\) |
| 4 | \(4\le a\le13\) |
| 5 | \(5\le a\le11\) |
| 6 | \(a=6\) |
| 7 | None |

**PROVED with COMPUTER-ASSISTED finite inputs.**

The positive cases were exhaustively computed. For the infinite negative ranges, an injective nonnegative linear transformation of block vectors preserves their upper coarsening poset. In particular,
\[
(i,j)\longmapsto(i+t j,j)
\tag{26}
\]
carries a negative upper interval of shape \((a,b)\) to one of shape \((a+tb,b)\).

The required negative starting values cover every residue modulo \(b\):

| \(b\) | Starting \(a\)'s checked |
|---:|---|
| 2 | 14, 15 |
| 3 | 14, 15, 16 |
| 5 | 12, 13, 14, 15, 16 |
| 6 | 7 through 12 |
| 7 | 7 through 13 |

For \(b=4\), scaling the second coordinate of the \(b=2\) witnesses gives all \(a\ge14\).

Among the positive entries in this table, the exact strict condition is additionally
\[
\boxed{\gcd(a,b)\le2.}
\tag{27}
\]
This follows from the complete finite upper-column checks, together with the zero obstruction already proved for gcd at least three.

No unrestricted assertion for \(b\ge8\) is made. Adding a simple colour supersedes this table: all \((a,b,1^k)\) with \(k\ge1\) satisfy strict (C).

**8. Comparison with rational Cohen–Macaulayness**

The proposed rational-CM boundary does **not** coincide with (A). Every one of its six listed minimal obstructions satisfies (A):

| Shape | Strict intervals checked | Wrong Möbius signs | Inherited obstruction to rational CM |
|---|---:|---:|---|
| \((15)\) | 8,542 | 0 | Free below-top homology |
| \((9,2)\) | 10,402 | 0 | Rank-three interval consisting of two circles |
| \((5,4)\) | 4,795 | 0 | Free below-top homology |
| \((5,2,2)\) | 16,472 | 0 | Free below-top homology |
| \((4,3,2)\) | 22,603 | 0 | Free below-top homology |
| \((3,2,2,2)\) | 80,524 | 0 | Free below-top homology |

The Möbius assertions in this table were independently reproduced using the target-refinement order construction. The homology assertions are inherited from ANS-190 and its specified referee checks in ANS-193.

The distinction is not limited to torsion. For example, the \((15)\) interval in ANS-193 has
\[
\widetilde H_3=\mathbb Z,\qquad
\widetilde H_4=\mathbb Z^{23},\qquad
\mu=22.
\]
Its below-top rational homology prevents rational CM, while its Euler characteristic has the correct sign.

Thus the actual boundary of (A) is strictly beyond rational CM. Sections 2–5 determine that boundary completely through four repeated colours and identify the unresolved families beyond them.

**9. Computational scope, method, and verification**

**COMPUTER-ASSISTED: complete executed ranges**

- All 100 nonempty core shapes of mass \(2\le n\le13\).
- Every core of mass \(14\) with at most five parts.
- Every core of mass \(15\) with at most four parts, plus \((7,2,2,2,2)\).
- Every one-colour shape through \(n=30\); \(n=1\) is immediate.
- Every two-colour core of mass at most \(20\), plus \((16,5)\).
- Seven additional shapes with simple colours.
- The individual scalar upper intervals in the preceding table through \(n=45\).

The union contains **217 core shapes**, representing
\[
\boxed{7,562,760,794\text{ strict intervals}.}
\]
After colour-symmetry reuse, **2,969,331,021** strict interval values were evaluated directly.

For the complete small-mass ranges:

| Range | Core shapes | Strict intervals represented |
|---|---:|---:|
| \(n\le10\) | 41 | 2,165,827 |
| \(n\le12\) | 76 | 151,110,465 |
| \(n\le13\) | 100 | 882,245,760 |

There are no failures of (A) or (B) below mass ten. Their first failure is \((5,5)\). There are no failures of (C) below mass thirteen; its first failure is \((7,6)\).

The full mass-fourteen audit was **not** completed: the omitted cores are
\[
(4,2^5),\qquad(3,3,2^4),\qquad(2^7).
\]
They were not enumerated under the chosen memory budget. Consequently, the largest completely enumerated core mass is thirteen.

**Main algorithm.** The new C++ implementation:

1. Enumerates sorted multisets of nonzero vectors of the prescribed total content.
2. Generates every binary merge and constructs strict lower ideals by set union.
3. Forms upper-endpoint orbits under permutations of equal-multiplicity colours.
4. Computes the entire Möbius column for each orbit representative using
   \[
   \mu(u,v)=-\sum_{u<w\le v}\mu(w,v).
   \]
5. Weights the results by orbit size and verifies that the represented interval count equals the independently accumulated number of comparable pairs.

Binary merges generate precisely the grouping order. Duplicate paths are removed by set union. Stored principal ideals are reused throughout the column calculations. Accumulators use 128-bit integers, with checked conversion of every Möbius value to the output integer type.

**Independent checks.**

- A separate Python order construction refines each target-block occurrence and takes deduplicated multiset unions. It does not use binary-merge reachability.
- It reproduced all interval sign and zero counts for ten selected shapes, including \((19)\), \((21)\), \((11,4)\), \((12,4)\), and all six rational-CM comparison examples.
- It independently reproduced fifteen distinct witnesses from the obstruction lists, and separately the \((15,2)\) witness used in (25).
- A separate Python implementation replayed all 24 scalar witnesses for \(22\le n\le45\). That replay shares the binary-merge description, so it is not an independent order-construction method.
- Both pointed formulas were checked at every element of four small pointed posets, totalling 563 elements.
- Minimality checks inspected all proper core subshapes. For (C), no hereditary inference was used.
- The containment case distinctions behind (20)–(21) were additionally checked on all 204,225 cores of mass at most fifty. The universal justification is the written case distinction, not that finite check.

Principal retained artifacts are:

| Artifact | Contents |
|---|---|
| `audit.cpp`, `run.py`, `audit_*.json` | Exhaustive core and pointed-poset computations |
| `results.csv` | Per-shape counts and verdicts |
| `obstructions.json` | Minimal obstructions found and witnesses |
| `independent.py`, `independent_*.json` | Separate target-refinement checks |
| `certificate_20.json` | Complete 178-element scalar obstruction interval |
| `certificate_5_4_4_2.json` | Complete 40-element obstruction interval |
| `upper.cpp`, `scalar_witnesses.json`, `scalar_replay.json` | Scalar upper-interval certificates |
| `pointed_verification.json` | Checks of the simple-colour formulas |
| `boundary.py`, `boundary_verification.json` | Containment case-distinction checks |
| `final_verify.py`, `verification.json` | Coverage, minimality, arithmetic consistency, and artifact hashes |

Representative reproduction commands, run in the assigned work folder, are:
```bash
c++ -O3 -std=c++17 audit.cpp -o audit
python3 -B run.py cores
python3 -B run.py 13
python3 -B run.py one
python3 -B run.py two
python3 -B independent.py witnesses
python3 -B scalar_replay.py
python3 -B pointed_verify.py
python3 -B final_verify.py
```

Final verification returned **PASS** at **2026-12-14 10:50:41 JST**, read with the prescribed date command. The largest recorded C++ audit used **3,214,295,040 bytes** of peak RSS; the longest took approximately **23.78 seconds**.

Priority adjustment was refused; execution continued at ordinary priority as permitted. No Lean, `pgrep`, outward writes, or manual answer-file write was used.

**10. Literature check and remaining limitations**

Searches were conducted on **2026-12-14 JST**. They covered the exact Ziegler title and DOI; integer-partition refinement and Möbius-sign thresholds; multiset-partition sign alternation; and targeted searches of arXiv, OEIS, `the-omega-institute/trureturing`, and Left to Solve pull requests. No MathOverflow or Stack Exchange page or API was opened; incidental search-result snippets from those domains were excluded from the evidence.

- **KNOWN:** Ziegler's *On the poset of partitions of an integer*, JCTA **42** (1986), 215–222, establishes that interval Möbius signs do not always alternate. The accessible abstract states this explicitly. [Abstract](https://www.researchgate.net/publication/222786718_On_the_poset_of_partitions_of_an_integer), [author's bibliography](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Publikationen_old/on_the_poset_of_partitions_of_an_integer/index.html)
- **Retrieval limitation:** the original full article could not be retrieved. Consequently, its precise original sign-failure witness and numerical bound were not verified here. No later exact \(19/20\) or \(21/22\) threshold was found in the sources searched.
- Hersh–Kleinberg discuss the failure of interval multiplicativity and repeat Ziegler's non-CM range \(n\ge19\). That is a topological statement, not an exact Möbius-sign threshold. Their deformed function \(\mu'\) is different from the ordinary Möbius function used here. [Hersh–Kleinberg](https://pages.uoregon.edu/plhersh/muquestions.pdf)
- The strict upper-sign formula in the presence of a simple colour is prior work, as cited in Section 1.
- The trureturing issue records the earlier bottom-to-top sign counterexample at \((7,7)\), with value \(344\). Its scope is the bottom-to-top conjecture, not classifications (A)–(C). [Issue 31640](https://github.com/the-omega-institute/trureturing/issues/31640)
- OEIS A369713 confirms the factorization-poset setting. [OEIS A369713](https://oeis.org/A369713)
- Retrieval of Left to Solve PR 261566 and the cited Krstic Zenodo record failed. The supplied README's attribution to Krstic was retained; the corresponding original text was not independently inspected in this task.

No novelty claim is made beyond **“not found in the sources searched.”**

The remaining mathematical gaps are specific: proving or refuting the infinite-family assertions (20) and (21), and classifying (C) and \(C^+\) for arbitrary cores. The unrefereed all-twos theorem is an additional inherited dependency wherever its unrestricted conclusion is used.