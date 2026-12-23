# General intervals of the factorization posets: a sufficient condition, one block against several, and a conjecture

> Status: written by an AI system (Anthropic Claude). **No human has verified any proof or computation.** Lemma 1.1, Theorem 2.3, Proposition 2.6 and Theorems 3.3, 3.5 and 5.2 are proved in Lean (`../../lean/general-intervals/`); Theorem 4.1 and the results of Section 9 are not; the paper uses results of the companion paper [P5] (`../intervals/paper.md`), most of which are in Lean. The proofs were checked by one AI referee from a different model family (OpenAI Codex; `../../reviews/ANS-269-codex-referee-general-intervals.md`, `ANS-270-codex-check-finite-part.md`), except Proposition 2.6, which was changed afterwards and is proved in Lean; see Section 8.
> Programs: `../../scripts/general-intervals/`.

2026-12-18 (version 1)

2026-12-18 (version 2: Proposition 2.6 is now proved in Lean. No statement changed.)

2026-12-18 (version 3: Theorems 3.3 and 3.5 are now proved in Lean. No statement changed.)

2026-12-18 (version 4: Lemma 1.1 and Theorem 2.3 are now proved in Lean. No statement changed.)

2026-12-18 (version 5: Theorem 5.2 is now proved in Lean. No statement changed.)

2026-12-18 (version 6: Section 9 is new: partial results on Conjecture 7.1 found by an independent attack of OpenAI Codex and refereed once by Anthropic Claude. They are proved by hand only. No earlier statement changed.)

2026-12-18 (version 7: Example 9.8 is new: condition (C3) of Definition 5.1 does not follow from (C1), (C2) and sum-freeness, and Theorem 5.2 fails without it. Two sentences that called this open are changed. No theorem changed.)

2026-12-18 (version 8: Theorem 9.9 and Propositions 9.10–9.12 are new, from a second report of OpenAI Codex refereed once by Anthropic Claude; hand proofs only. No earlier statement changed.)

2026-12-18 (version 9: Theorem 9.13, Example 9.14 and Remark 9.15 are new, from a third report of OpenAI Codex refereed once by Anthropic Claude; hand proofs and finite computations. No earlier statement changed.)

2026-12-18 (version 10: Example 9.16 is new: after a replacement at one separated group, another separated group need not be separated. The sentence in Proposition 9.11 that called this open and the sentence after Proposition 9.12 are changed. No theorem changed.)

2026-12-18 (version 11: Theorems 9.17 and 9.18 and Remark 9.19 are new, from a fourth report of OpenAI Codex refereed once by Anthropic Claude; hand proofs and finite computations. No earlier statement changed.)

2026-12-18 (version 12: **Conjecture 7.1 is false as stated**: Example 9.20, found by an instance of Anthropic Claude, recomputed by the coordinating instance and refereed by OpenAI Codex. Also new: Remark 9.21, Conjecture 9.22 (a corrected statement, open) and Proposition 9.23. Definition 5.1 now states $k\in\lbrace3,4\rbrace$ explicitly (it was only in the sentence before it; Theorem 5.2 in Lean always had it). The sentences that called the order of replacements open are changed. No theorem changed.)

2026-12-18 (version 13: Theorems 9.24–9.26 are new, from a sixth report of OpenAI Codex refereed once by Anthropic Claude: (C3) is necessary and sufficient for the replacement under (C1) and (C2); an invariant of the moves of Conjecture 9.22; the equivalence of Conjecture 9.22 is decidable. A 26-block example is added to Example 9.20 and a sentence to Proposition 9.23. Hand proofs and finite computations. No earlier statement changed.)

2026-12-18 (version 14: Theorem 9.27 is new, from a seventh report of OpenAI Codex refereed once by Anthropic Claude: Conjecture 9.22 holds in rank at most three, where there are 1, 3 and 15 isomorphism types. Example 9.28 and Remark 9.29 record a search for counterexamples in the range where (C3) fails and the place where a general proof stops. Hand proofs and finite computations. No earlier statement changed.)

2026-12-18 (version 15: Theorem 9.30 and Propositions 9.31, 9.32 are new, from an eighth report of OpenAI Codex refereed once by Anthropic Claude: Conjecture 9.22 holds in rank four, by a computer-assisted proof; there are 163 isomorphism types. No earlier statement changed.)

2026-12-19 (version 16: **Conjecture 9.22 is false in rank five**: Theorem 9.33, from a ninth report of OpenAI Codex, recomputed by the coordinating instance and refereed once by Anthropic Claude. Also new: Proposition 9.34 (Proposition 9.31 is sharp; Proposition 9.32 does not extend to rank five) and Question 9.35. Theorems 9.27 and 9.30 are not affected; the words "open" at Conjecture 9.22 and in the abstract are corrected.)

2026-12-19 (version 17: Proposition 9.36, Theorem 9.37, Example 9.38 and Conjecture 9.39 are new, from a tenth report of OpenAI Codex refereed once by Anthropic Claude: a move that connects the pairs of Theorem 9.33, and the conjecture that the interval determines the diagram $D\to[W,y]$. The first candidate named in Question 9.35 in version 16 is false as it stood (Example 9.38); the question is reworded.)

2026-12-19 (version 18: Propositions 9.40, 9.43, Theorems 9.41, 9.42 and Remark 9.44 are new, from an eleventh report of OpenAI Codex refereed once by Anthropic Claude: partial results on Conjecture 9.39 (lifts of isomorphisms to the diagram are unique and glue; reconstruction for flag sources; the classes in rank at most four with an automorphism that does not lift). The conjecture stays open. No earlier statement changed.)

2026-12-19 (version 19: the list of 8,144 enriched types of Theorem 9.30 was enumerated again by a second program, written independently by one instance of Anthropic Claude, with the same list and the same 163 classes; the caveat at Theorem 9.30 is reworded and a remark on the meaning of the number is added. No statement changed.)

2026-12-22 (version 20: Theorem 9.45 (Conjecture 9.39 holds in rank five, computer-assisted), Theorem 9.46 and Corollary 9.47 (in every rank: which isomorphisms come from local gluings; Conjecture 9.39 when no group has one of five shapes) and Remark 9.48 are new. Found by Anthropic Claude, checked by OpenAI Codex, which also supplied the complete written proof of Theorem 9.46. The conjecture stays open in rank six and higher. No earlier statement changed.)

2026-12-22 (version 21: Theorem 9.49 (in every rank, an isomorphism that preserves the marks lifts to the diagrams) and Corollary 9.50 are new, with the proof in `lifting.md`; Theorems 9.51 and 9.52 (marks that every isomorphism preserves; a family with movable marks) are new. So Conjecture 9.39 is reduced, in every rank, to the alignment of marks, and holds for every interval without a lower interval of type $\Delta$. No earlier statement changed.)

2026-12-22 (version 22: Theorem 9.54 (Conjecture 9.39 holds in rank six, computer-assisted) is new; Definition 9.55, Theorem 9.56, Example 9.57, Proposition 9.58 and Remark 9.59 (a new move (B′) that preserves the diagrams in every rank, and presentations of one interval of rank six that the moves (i)–(iv) and (B′) do not connect) are new, with details in `moves.md`. The header of Conjecture 9.39, the abstract, Question 9.35 and one sentence after Proposition 9.43 are updated accordingly; no earlier statement changed.)

2026-12-23 (version 23: Proposition 9.60 (a characterization of the elements of type $\Delta$ whose mark is not protected) and Theorem 9.61 (Conjecture 9.39 holds in rank seven, computer-assisted) are new, with Remark 9.62. The header of Conjecture 9.39, the abstract and one sentence after Proposition 9.43 are updated; no earlier statement changed.)

2026-12-23 (version 24: Theorems 9.63–9.68, Definition 9.65, Corollary 9.69, Observations 9.70 and 9.72, Propositions 9.71 and 9.73, Examples 9.74 and Remark 9.75 are new, with the proofs in `branch.md` and `squarefree.md`. In every rank Conjecture 9.39 is reduced to one statement (TW) about a single unprotected element of type $\Delta$ (Theorem 9.67), which is open; marks whose pair occurs in a realization beside the element cannot be moved (Theorem 9.68). Remark 9.59 is corrected (the conjecture was stated there as open in rank seven, which Theorem 9.61 had settled), and pointers are added to the header of Conjecture 9.39 and to Remark 9.48; no other earlier statement changed.)

2026-12-23 (version 25: Lemmas 9.76, 9.78, 9.80, 9.81, Theorems 9.77, 9.79, 9.82–9.84, Corollary 9.85, Proposition 9.86, Examples 9.87, Observation 9.88 and Remark 9.89 are new, with the proof of Lemma 9.81 in `tw.md`. Statement (TW′) is proved, and with it Conjecture 9.39 in every rank. The proof depends on earlier computer-assisted results, listed after Theorem 9.84. It is not in Lean and was not checked by a human. No earlier theorem changed; remarks that called the conjecture open are updated.)

## Abstract

Let $x\le y$ be partitions of a finite multiset, ordered by refinement (equivalently, factorizations of an integer). The companion paper [P5] classifies the lower intervals $[\hat0,x]$ and the upper intervals $[x,\hat1]$ up to isomorphism. Here we study general intervals $[x,y]$. We describe $[x,y]$ by the groups of blocks of $x$ that can occur below $y$, and give a local sufficient condition for an isomorphism (Theorem 2.3). The main results assume that no block of $x$ is the sum of two or more blocks that can be merged below $y$ ("sum-free" intervals). Under this assumption we prove that an element with at least two merged groups is determined by its lower covers (Theorem 3.3), describe all pairs of elements with the same lower covers (Theorem 3.5), determine when an interval of the form $[x,\hat1]$ is isomorphic to a lower part $[x',z]$ in which $z$ has at least two merged groups (Theorem 4.1: only the five shapes already known from lower intervals occur), and extend the replacement rule R2 of [P5] to intervals with coincidences of sums (Theorem 5.2). We state a conjecture on when two sum-free intervals are isomorphic, with examples that show why simpler statements fail. The "if" direction of the conjecture is proved; **the "only if" direction is false as stated** (Example 9.20, added in version 12: the procedure used in the conjecture depends on the order of its steps). A corrected statement (Conjecture 9.22) holds in rank at most three (Theorem 9.27, version 14) and, by a computer-assisted proof, in rank four (Theorem 9.30, version 15), but **it is false in rank five** (Theorem 9.33, version 16): an interval with two realizations that have no class in common remembers only the two posets of families below the realizations. As a replacement we conjectured (Conjecture 9.39, version 17) and now prove (Theorem 9.84) that isomorphic sum-free intervals have isomorphic diagrams $D\to[W,y]$. It is true in rank at most five (rank four and five computer-assisted; Theorem 9.45, version 20) and, in every rank, when no group has one of the five shapes $aab$, $aaa$, $aaaa$, $aaab$, $aaaab$, for instance when the entries of $W$ are pairwise different (Corollary 9.47). In every rank it is equivalent to a statement about marks (Corollary 9.50, version 21), and it is true for all intervals that have no lower interval isomorphic to one particular interval $\Delta$ of rank three with eleven elements. It is also true in ranks six and seven (Theorems 9.54 and 9.61, versions 22 and 23, computer-assisted; in rank seven only the intervals with an "unprotected" element of type $\Delta$ need to be enumerated, Proposition 9.60). A new move (B′), which preserves the diagram in every rank, connects pairs that the earlier moves do not; but in rank six there are presentations of one interval that no sequence of the moves considered here connects (Proposition 9.58), although their diagrams are isomorphic. **In every rank the conjecture is true (Theorem 9.84, version 25)**: marks can be corrected one at a time by explicit automorphisms. The proof depends on the computer-assisted classification in rank four and on the classification of lower intervals in [P5]; it is not in Lean, and no human has checked it.

## 1. Definitions

**Values.** A *value* is a nonzero vector in $\mathbb N^c$. All multisets are finite. For a multiset $g$ of values, $\sigma(g)$ is its sum and $|g|$ its number of elements. Let $W$ be a multiset of values (the blocks of $x$), and let $y$ be a multiset of values obtained from $W$ by summing the classes of some partition of $W$ into nonempty classes. The interval $[W,y]$ is the set of all multisets $Z$ of values that can be obtained from $W$ by repeatedly replacing two entries by their sum, and from which $y$ can be obtained in the same way; $Z\le Z'$ if $Z'$ can be obtained from $Z$. For $x\le y$ in $V_s$ this is the interval $[x,y]$ with $W=x$ (blocks written as vectors).

**Groups, realizations, families.** A *group* is a submultiset of $W$ with at least two elements. A *realization* of $y$ is a partition of the multiset $W$ into classes whose sums form the multiset $y$; we usually list only its classes with at least two elements. $M=M(W,y)$ is the set of all groups contained in a class of some realization. A *family* is a multiset of groups; it *packs into* a multiset $\lbrace E_1,\ldots,E_r\rbrace$ of groups if its members can be distributed over $E_1,\ldots,E_r$ such that the (multiset) sum of the members given to $E_i$ is contained in $E_i$. $D=D(W,y)$ is the set of all families that pack into a realization. For a family $z$ let $C(z)$ be its content (the multiset sum of its members), and
```math
[z]=(W-C(z))\uplus\lbrace\sigma(g):g\in z\rbrace .
```
We write $z\approx z'$ if $[z]=[z']$, and $z\preceq z'$ if $z$ packs into $z'$.

**Lemma 1.1 [Lean: `br_mem`, `br_surj`, `br_le`].** $z\mapsto[z]$ induces a bijection from $D/{\approx}$ to $[W,y]$. Moreover $Z\le Z'$ if and only if there are $z,z'\in D$ with $[z]=Z$, $[z']=Z'$ and $z\preceq z'$; here $z$ can be any prescribed representative of $Z$.

*Proof.* A multiset $Z$ obtained from $W$ by merging is $[z]$ for the family $z$ of the merged classes. If $y$ is obtained from $Z$ by further merging, the classes of $W$ formed in this way are a realization into which $z$ packs, and conversely. Merging entries of $[z]$ merges classes of the given representative $z$ and single elements, which gives the second statement. $\square$

The interval is graded by $\operatorname{rk}[z]=\sum_{g\in z}(|g|-1)$. The lower covers of $Z$ are obtained by splitting one group of a representative $z$ of $Z$ into two nonempty parts (parts with one element are dropped from the family).

**Local gluings.**

**Definition 1.2.** A *local gluing* from $(W,y)$ to $(W',y')$ is a bijection $\psi:M\to M'$ with
- (a) for $T\in M$ and every nonempty finite family $D_1,\ldots,D_r$ in $M$: $\sum D_i\subseteq T$ if and only if $\sum\psi(D_i)\subseteq\psi(T)$;
- (b) $\psi$, applied to members, maps the set of realizations of $y$ (classes with at least two elements) bijectively onto that of $y'$;
- (c) for all $A,B\in D$: $\lbrace\sigma(A_i)\rbrace\uplus C(B)=\lbrace\sigma(B_j)\rbrace\uplus C(A)$ if and only if the same holds for $\psi(A),\psi(B)$.

The condition in (c) is $A\approx B$ with $W$ cancelled. If all sums of the families in $D$ are distinct (that is, $\approx$ is equality on $D$), we call $(W,y)$ *value-injective*. Then there is only one realization, (c) is empty, and $[W,y]$ is the lower interval $\downarrow G$ of [P5], where $G$ is the realization and the different values in $W$ are the colours; a local gluing is then a gluing in the sense of [P5, Definition 1.0].

## 2. A sufficient condition, and products

**Theorem 2.3 [Lean: `local_gluing`].** If there is a local gluing from $(W,y)$ to $(W',y')$, then $[W,y]\cong[W',y']$.

*Proof.* Apply $\psi$ to the members of families. By (a), used for each member of $z'$, $z\preceq z'$ if and only if $\psi(z)\preceq\psi(z')$, for families in $M$. By this and (b), $\psi$ maps $D$ bijectively onto $D'$. By (c), $z\approx z'$ if and only if $\psi(z)\approx\psi(z')$. Lemma 1.1 describes the interval in terms of $D$, $\preceq$ and $\approx$. $\square$

**Definition 2.4.** $(W,y)$ is *sum-free* if $\sigma(g)\notin W$ for every $g\in M$.

**Lemma 2.5.** Let $(W,y)$ be sum-free and $Z\in[W,y]$. The entries of $Z$ that are values in $W$ are exactly the unmerged blocks, in every representative of $Z$. Hence $Z=[z]$ determines the content $C(z)$ and the multiset of sums $\lbrace\sigma(g):g\in z\rbrace$, and $z\approx z'$ if and only if $C(z)=C(z')$ and the multisets of sums agree. In particular the elements with exactly one merged value correspond to the elements of $M$ ($g\mapsto\langle g\rangle:=[\lbrace g\rbrace]$), and the atoms correspond to the two-element groups in $M$.

*Proof.* A merged entry is $\sigma(g)$ with $g\in M$, so it is not in $W$. $\square$

By Lemma 2.5 every representative of $Z$ has the same number of groups. We call $\langle g\rangle$ a *simple* element; an element with at least two merged values is *non-simple*.

**Proposition 2.6 (products) [Lean: `prod_iso_card`, `prod_iso`, `prod_iso_card_nat`].** Let $y=y_1\uplus y_2$ and $W=W_1\uplus W_2$ with nonempty parts such that
- (P1) in every realization of $y$ (including the classes with one element) the classes can be assigned to $y_1$ and $y_2$ according to their sums so that those assigned to $y_i$ have content $W_i$;
- (P2) $|[W,y]|=|[W_1,y_1]|\cdot|[W_2,y_2]|$.

Then $(Z_1,Z_2)\mapsto Z_1\uplus Z_2$ is an isomorphism from $[W_1,y_1]\times[W_2,y_2]$ to $[W,y]$. (Sum-freeness is not needed.)

*Proof.* The map is well defined and preserves the order. Let $Z\le Z'$ in $[W,y]$. Merging $W$ to $Z$, $Z$ to $Z'$ and $Z'$ to $y$ gives a realization of $y$. Assign its classes by (P1). Let $A_i$ and $B_i$ be the multisets of the entries of $Z$ and $Z'$ that lie in the classes assigned to $y_i$. Then $A_i\le B_i$ in $[W_i,y_i]$, $Z=A_1\uplus A_2$ and $Z'=B_1\uplus B_2$. With $Z=Z'$ this shows that the map is onto, so by (P2) it is bijective. Then $A_i$ and $B_i$ are the components of $Z$ and $Z'$, and $A_i\le B_i$; so the inverse map preserves the order. $\square$

**Remark 2.7.** If $(W,y)$ is sum-free and (P1) holds, the following two conditions together imply (P2): no element of $M(W_1,y_1)$ has the same sum as an element of $M(W_2,y_2)$; and $\Delta_1\cap\Delta_2=\lbrace0\rbrace$, where $\Delta_i$ is the set of the differences $C(z)-C(z')$ of families $z,z'\in D(W_i,y_i)$ with the same multiset of sums. (If $Z_1\uplus Z_2=Z_1'\uplus Z_2'$ with representatives $z_i,z_i'$, then $z_i$ and $z_i'$ have the same sums by the first condition and Lemma 2.5, and $C(z_1)-C(z_1')=C(z_2')-C(z_2)$ is $0$ by the second.) The first condition is not necessary: for
```math
W=\lbrace(0,1)^2,(0,3),(1,1)^2,(2,0),(2,1)\rbrace,\qquad y=\lbrace(2,2),(2,3)^2\rbrace
```
the interval has $22=2\cdot11$ elements and splits with $W_1=\lbrace(0,3),(2,0)\rbrace$, $y_1=\lbrace(2,3)\rbrace$, although $(2,3)$ is also the sum of a group in $M(W_2,y_2)$.

## 3. Lower covers

In this section all intervals are sum-free. $\mathrm{LC}(Z)$ is the set of lower covers of $Z$.

**Lemma 3.1.** Let $Z$ be non-simple and let $\langle G\rangle$ be a simple lower cover of $Z$. Then $Z=[\lbrace G,\pi\rbrace]$ with $|\pi|=2$, so $|C(Z)|=|G|+2$ and $\pi=C(Z)-G$.

*Proof.* Splitting a group of a representative of $Z$ leaves exactly one merged value. So the representative has two groups, and the split group has two elements. $\square$

**Lemma 3.2.** Let $Z$ be non-simple, and let $\langle G_1\rangle\ne\langle G_2\rangle$ be simple lower covers of $Z$ with $|G_1|=|G_2|=n-1\ge3$. Then $|G_1\cap G_2|\ne n-2$.

*Proof.* Let $\pi_i=C(Z)-G_i$. If $|G_1\cap G_2|=n-2$, then, as $|C(Z)|=n+1$, the union of $\pi_1$ and $\pi_2$ has three elements, so $\pi_1=\lbrace p,q\rbrace$, $\pi_2=\lbrace p,r\rbrace$ with $q\ne r$. The merged values of $Z$ are $\sigma(G_1),\sigma(\pi_1)$ and also $\sigma(G_2),\sigma(\pi_2)$. Since $\sigma(\pi_1)\ne\sigma(\pi_2)$, $\sigma(G_1)=\sigma(\pi_2)=p+r$ and $\sigma(G_2)=p+q$. Hence $\sigma(C(Z))=2p+q+r$, and $\sigma(G_1\cap G_2)=\sigma(C(Z)-\lbrace p,q,r\rbrace)=p$. But $G_1\cap G_2$ has $n-2\ge2$ elements, so it is in $M$, and $p\in W$. This contradicts sum-freeness. $\square$

**Theorem 3.3 [Lean: `lc_ne`, `lc_ne_nat`].** Let $Z\ne Z'$ be non-simple elements of a sum-free interval. Then $\mathrm{LC}(Z)\ne\mathrm{LC}(Z')$.

*Proof.* Suppose $\mathrm{LC}(Z)=\mathrm{LC}(Z')$. For a value $t$ let $\ell(t)$ be the sum of its coordinates. Let $s$ be a merged value of $Z$ with $\ell(s)$ maximal, and $m$ its multiplicity in $Z$.

1. As $Z$ is non-simple, there is a lower cover $K$ of $Z$ that still contains $s$ (split another merged entry). From $K\le Z'$ we get a merged entry $t$ of $Z'$ with $t-s\in\mathbb N^c$. By symmetry the maxima of $\ell$ over the merged values of $Z$ and $Z'$ are equal, so $t=s$.
2. Splitting a merged entry other than $s$ does not create an entry $s$: its parts are smaller in $\ell$ than that entry, whose $\ell$ is at most $\ell(s)$. So the multiplicities of $s$ in the lower covers of $Z$ are $m-1$ and, if $Z$ has another merged value, $m$. Comparing with $Z'$, the multiplicity of $s$ in $Z'$ is also $m$ (the minimum over $\mathrm{LC}$ is $m-1$).
3. The lower covers with $m-1$ entries $s$ are the same for $Z$ and $Z'$. Let $Z_0=Z-\lbrace s\rbrace$, $Z_0'=Z'-\lbrace s\rbrace$. They are the multisets $Z_0+p$, $p\in P$, and $Z_0'+p'$, $p'\in P'$, where $P$ (resp. $P'$) is the set of the pairs of sums obtained by splitting a group with sum $s$ in any representative of $Z$ (resp. $Z'$). Put $\Delta=Z_0-Z_0'\ne0$. If $Z_0+p=Z_0'+p'$, then $\Delta=p'-p$; two pairs with the same sum and a common element are equal, so $p$ and $p'$ are disjoint and $p$ is the negative part of $\Delta$. Hence $P=\lbrace p\rbrace$ and $P'=\lbrace p'\rbrace$. A group whose splittings all give the same pair of sums is $\lbrace a,b\rbrace$ or $\lbrace w,w,w\rbrace$: if it has three or more elements, splitting off $e$ and splitting off $e'$ give pairs with the same sum; they are equal only if $e=e'$ or $e$ is the sum of the group without $e'$, and the latter contradicts sum-freeness; so all elements are equal to some $w$, and $\lbrace w,(j-1)w\rbrace=\lbrace 2w,(j-2)w\rbrace$ for $j\ge4$ elements is impossible, again by sum-freeness. So $p$ is a pair of elements of $W$ or $p=\lbrace w,2w\rbrace$ with $2w$ merged, and the same holds for $p'$.
4. Suppose that $Z$ has a merged value $u\ne s$. Split $u$ into $u_1+u_2$; the lower cover $K_2$ contains $s$ with multiplicity $m$, so $Z'=K_2-\lbrace\beta_1,\beta_2\rbrace+\lbrace\beta_1+\beta_2\rbrace$ for some entries $\beta_1,\beta_2$. From $Z'-Z=p-p'$ we get
```math
\lbrace u_1,u_2\rbrace+\lbrace\beta_1+\beta_2\rbrace+p'=\lbrace u\rbrace+\lbrace\beta_1,\beta_2\rbrace+p .
```
If $u=\beta_1+\beta_2$, then $\lbrace u_1,u_2\rbrace+p'=\lbrace\beta_1,\beta_2\rbrace+p$ and $p\cap p'=\emptyset$ give $p=\lbrace u_1,u_2\rbrace$, so $u=s$, a contradiction. Otherwise $u\in p'$. As $u$ is merged, $p'=\lbrace w',2w'\rbrace$, $u=2w'$ and $s=3w'$. Since $w'\notin p$, we may take $\beta_1=w'$; then $\lbrace u_1,u_2\rbrace+\lbrace w'+\beta_2\rbrace=\lbrace\beta_2\rbrace+p$, so we may take $\beta_2=u_1$, and $p=\lbrace u_2,w'+u_1\rbrace$. The entry $w'+u_1$ of $Z'$ is merged, so it is not in $W$; hence $p=\lbrace w,2w\rbrace$ with $w'+u_1=2w$, $u_2=w$ and $s=3w$. Then $w=w'$ and $p=p'$, a contradiction.
5. So $s$ is the only merged value of $Z$, and by symmetry of $Z'$, and $m\ge2$. Then $\Delta$ is a difference of multisets of elements of $W$, so $p$ and $p'$ are pairs of elements of $W$, each copy of $s$ in $Z$ is the sum of the pair $p$, and each copy in $Z'$ of $p'$. If $L,L'$ are the unmerged entries, $L+p=L'+p'$ (by 3) and $L+mp=W=L'+mp'$. So $(m-1)p=(m-1)p'$ and $p=p'$, a contradiction. $\square$

**Corollary 3.4.** An isomorphism $\Theta$ from $[W,y]$ to $[W',y']$ is determined by its values on the simple elements and the values of $\Theta^{-1}$ on the simple elements.

*Proof.* If two isomorphisms $\Theta_1,\Theta_2$ agree in this sense, $\Theta=\Theta_2^{-1}\Theta_1$ and $\Theta^{-1}$ fix every simple element. By induction on the rank $\Theta$ fixes every element: if $Z$ is non-simple, so is $\Theta(Z)$, and both have the same lower covers. $\square$

**Theorem 3.5 (elements with the same lower covers) [Lean: `same_lc`, `same_lc_nat`].** Let $Z\ne Z'$ be elements of rank at least two of a sum-free interval with $\mathrm{LC}(Z)=\mathrm{LC}(Z')$. Then, up to order, $Z=\langle T\rangle$ is simple and $Z'$ is non-simple, and $(T;Z')$ is one of
```math
(aaa;\ [\lbrace aa,aa\rbrace]),\qquad(aab;\ [\lbrace aa,ab\rbrace]),\qquad(aaaa;\ [\lbrace aaa,aa\rbrace])\qquad(a\ne b).
```

*Proof.* Two simple elements: the simple lower covers of $\langle T\rangle$, $|T|\ge3$, are the $\langle T-w\rangle$, $w\in T$. They determine $T$: if $T$ has at least two different elements, it is the union (maximum of multiplicities) of the $T-w$, and there are at least two of them; if $T=a^k$, there is one, $\langle a^{k-1}\rangle$. So by Theorem 3.3 one element is $\langle T\rangle$ and the other, $Z'$, is non-simple. By Lemma 3.1, $Z'=[\lbrace G,\pi\rbrace]$, $|\pi|=2$, with $G=T-w$, so $|C(Z')|=|T|+1$.

Let $|T|\ge4$. If $w\ne w'$ are in $T$, then $\langle T-w\rangle$ and $\langle T-w'\rangle$ are simple lower covers of $Z'$, and $|(T-w)\cap(T-w')|=|T|-2$, contradicting Lemma 3.2 with $n=|T|$. So $T=a^k$ and $G=a^{k-1}$. Splitting one $a$ off $G$ gives a lower cover of $Z'$ with content $a^{k-2}+\pi$ of size $k$ and two merged values. It is a lower cover of $\langle a^k\rangle$, so its content is $a^k$ and $\pi=aa$. If $k\ge5$, splitting $G$ into $a^2$ and $a^{k-3}$ gives a lower cover of $Z'$ with three merged values, but lower covers of $\langle a^k\rangle$ have at most two. So $k=4$.

Let $|T|=3$. Then $Z'=[\lbrace\pi,\pi'\rbrace]$ with two pairs. If another representative is $\lbrace\rho,\rho'\rbrace$ with $\sigma(\rho)=\sigma(\pi)$ and $\rho\ne\pi$, then $\rho$ and $\pi$ are disjoint, so $\rho=\pi'$ and $\rho'=\pi$; the representative is unique. So $\mathrm{LC}(Z')=\lbrace\langle\pi\rangle,\langle\pi'\rangle\rbrace$, and this is the set of the $\langle T-w\rangle$. It has at most two elements, so $T=aab$ with $\lbrace\pi,\pi'\rbrace=\lbrace ab,aa\rbrace$, or $T=aaa$ with $\pi=\pi'=aa$. $\square$

## 4. One group against several

For a multiset $T$ of $n\ge2$ values let $U(T)=[T,\lbrace\sigma(T)\rbrace]$; if $T\in M$, then $U(T)$ is the down-set of $\langle T\rangle$. (It is the upper interval $[x,\hat1]$ of [P5, Section 2.3] for an $x$ with block multiset $T$.) For an element $Z$ let $\downarrow Z$ be its down-set in its interval; $\downarrow Z=[W,Z]$.

**Theorem 4.1 [hand, with a finite computation for $n=4,5,6$].** Let $U(T)$ be sum-free with $|T|=n\ge3$, let $Z$ be a non-simple element of a sum-free interval, and let $U(T)\cong\downarrow Z$. Then $U(T)$ and $\downarrow Z$ are value-injective, and up to renaming the different values ($a,b,u,v,w,t$ different) the pair $(T;Z)$ is one of

| $T$ | $Z$ |
|---|---|
| $aab$ | $\langle uu,uv\rangle$, $\langle uu,vv\rangle$, $\langle uu,vw\rangle$, $\langle uv,uw\rangle$, $\langle uv,wt\rangle$ |
| $aaa$ | $\langle uu,uu\rangle$, $\langle uv,uv\rangle$ |
| $aaaa$ | $\langle uu,uuu\rangle$ |
| $aaab$ | $\langle uu,uuv\rangle$, $\langle uv,uuv\rangle$ |
| $aaaab$ | $\langle uu,uuuv\rangle$ |

This is the table of [P5, Theorem 4.1]: coincidences of sums create no new pairs.

*Proof.* The rank gives $\operatorname{rk}Z=n-1$. Let $\Phi:U(T)\to\downarrow Z$ be an isomorphism. For $w\in T$ let $c_w=\langle T-w\rangle$, a coatom of $U(T)$ whose down-set is $U(T-w)$. Call $w$ of type A if $\Phi(c_w)$ is simple and of type B otherwise.

*(i) If $n\ge4$, at most one value is of type A.* Let $w\ne w'$ be of type A, $\Phi(c_w)=\langle G_1\rangle$, $\Phi(c_{w'})=\langle G_2\rangle$; these are simple lower covers of $Z$ and $|G_i|=n-1$. An element $Y$ is below $\langle G\rangle$ if and only if $C(Y)\subseteq G$. So the elements below both $c_w$ and $c_{w'}$ have a greatest element $\langle T-w-w'\rangle$, of rank $n-3\ge1$, and the elements below $\langle G_1\rangle$ and $\langle G_2\rangle$ have the greatest element $\langle G_1\cap G_2\rangle$ of rank $|G_1\cap G_2|-1$ (or $\hat0$, if $|G_1\cap G_2|\le1$). So $|G_1\cap G_2|=n-2$, contradicting Lemma 3.2.

*(ii) One value.* If $T=a^n$, $U(T)$ has one atom. By Lemma 2.5 all two-element groups contained in groups of representatives of $Z$ are equal to one pair $\pi$. If some group of a representative has at least three elements, then $\pi=uu$ and all groups are powers of $u$; otherwise all groups are equal to $\pi$. In both cases there is only one representative of $Z$, and $\downarrow Z$ is value-injective (in the second case the families below $Z$ are the multiples of $\pi$). $U(a^n)$ is value-injective too, and [P5, Theorem 4.1] applies.

*(iii) $n=3$.* $U(T)$ has rank 2 and 3, 2 or 1 atoms for $T=abc,aab,aaa$. $Z$ is given by two pairs, its representative is unique (see the proof of Theorem 3.5), and $\downarrow Z$ has two atoms or one. This gives the first two rows.

*(iv) $n=4,5,6$ [finite computation, `one_vs_many.py`].* By induction the theorem holds for $n-1$. A value $w$ of type B satisfies $U(T-w)\cong\downarrow\Phi(c_w)$, so $T-w$ and $\Phi(c_w)$ are in the table. By (i), at most one $w\in T$ has $T-w$ outside the table. If $w$ is of type A, $Z=[\lbrace G,\pi\rbrace]$ with $|\pi|=2$ by Lemma 3.1 and $U(G)\cong U(T-w)$, so $G$ and $T-w$ have the same multiplicities by [P5, Theorem 2.14] (its case (c) is not sum-free; for three blocks the numbers of atoms suffice). If all values are of type B, $Z$ covers an element $Y$ of the table for $T-w$, and $Z$ arises from the representative of $Y$ by adding an element to a group or by a new pair (merging the two groups would make $Z$ simple). So there are finitely many possible patterns for $Z$, where a pattern is a family written with letters for the different values. We keep those whose number of atoms in this one representative is at most that of $U(T)$.

The values are not bounded, but only finitely many cases are different. For letters $1,\ldots,d$ with multiplicities $\lambda_i$ and values $a_i$, $U(T)$ and $\downarrow Z$ depend only on the set of integer vectors $\delta$ with $|\delta_i|\le\lambda_i$ and $\sum\delta_ia_i=0$, hence on its span $V$. The space $V$ is spanned by vectors of the box, contains no nonzero vector with nonnegative coordinates and no $e_i-e_j$. Conversely every such $V$ occurs: by Stiemke's lemma the rational space $V^\perp$ contains a positive vector, hence a positive integer vector $q$, and for a basis $b_1,\ldots,b_r$ of $V^\perp$ consisting of integer vectors and a large integer $N$ the values $a_i=(q_i,b_{1i}+Nq_i,\ldots,b_{ri}+Nq_i)\in\mathbb N^{r+1}$ satisfy exactly the relations in $V$. `reltypes.py` lists all these $V$ with one choice of values each, in exact arithmetic. `one_vs_many.py` compares all sum-free types of $U(T)$ with all sum-free types of all patterns. There is one shortcut: for a pattern of three pairs whose two-element groups are as many as the atoms of $U(T)$, and for which only one family of these pairs has the content of $Z$, the type without relations suffices. (If another type has further atoms, it is not isomorphic to $U(T)$; otherwise every representative of $Z$ is a family of these pairs, so it is the given one, and two subfamilies with the same element would give two representatives of $Z$; so $\downarrow Z$ consists of the subfamilies of the given family.) The counts are as follows; $T$ with two values $w$ for which $T-w$ is not in the table are excluded by (i), and for $T=a^n$ the program confirms (ii).

| $n$ | multiplicities of $T$ | patterns of $Z$ | with shortcut | sum-free types of $T$ | sum-free types of all $Z$ | isomorphic pairs |
|---|---|---|---|---|---|---|
| 4 | $(3,1)$ | 15 | 7 | 1 | 38 | 7 (two patterns) |
| 4 | $(2,2)$ | 32 | 13 | 1 | 2,732 | 0 |
| 4 | $(2,1,1)$ | 5 | 0 | 2 | 7,879 | 0 |
| 5 | $(4,1)$ | 16 | 0 | 1 | 118 | 3 (one pattern) |
| 5 | $(3,2)$ | 2 | 0 | 2 | 9 | 0 |
| 5 | $(3,1,1)$ | 3 | 0 | 3 | 127 | 0 |
| 6 | $(5,1)$ | 4 | 0 | 1 | 27 | 0 |
| 6 | $(4,2)$ | 3 | 0 | 2 | 17 | 0 |
| 6 | $(4,1,1)$ | 3 | 0 | 4 | 216 | 0 |

All isomorphic pairs found are value-injective on both sides, and their patterns are those of the table.

*(v) $n\ge7$.* By induction there is no pair for $n-1\ge6$. So no value is of type B, and by (i) $T=a^n$. By (ii) and [P5, Theorem 4.1] there is no $Z$. $\square$

**Corollary 4.2.** Let $\Phi$ be an isomorphism between sum-free intervals and $T\in M$ with $|T|\ge3$. If $\Phi(\langle T\rangle)$ is not simple, then $U(T)$ is value-injective and $T$ is $aab$, $aaa$, $aaaa$, $aaab$ or $aaaab$.

## 5. Splitting a group when there are coincidences

Rule R2 of [P5, Theorem 5.2] replaces a block $u^kv^\varepsilon$ ($k\in\lbrace3,4\rbrace$, $\varepsilon\in\lbrace0,1\rbrace$) by $u^2$ and $u^{k-1}v^\varepsilon$ if all other blocks contain $u$ at most once. It stays correct when there are coincidences of sums, under conditions that separate the group from the rest.

**Definition 5.1.** Let $(W,y)$ be sum-free, $u\ne v$ values in $W$ (if $\varepsilon=0$ there is no $v$; then the group $uv$ below does not exist, all terms $uv$ are omitted and $m=0$), $G=u^kv^\varepsilon$ with $k\in\lbrace3,4\rbrace$ and $\varepsilon\in\lbrace0,1\rbrace$, $b=\sigma(G)$ an entry of $y$. Put $W'=W+\lbrace u\rbrace$, $y'=y-\lbrace b\rbrace+\lbrace2u,\,b-u\rbrace$. A group $g\subseteq G$ with $g\ne uv$ is called *of type $G$*; it contains $u$ at least twice. We say that $G$ is *separated* if
- (C1) every realization of $y$ contains the class $G$, and its other classes contain $u$ at most once;
- (C2) no group of type $G$ has the same sum as an element of $M$ that is not of type $G$;
- (C3) every realization of $y'$ contains the classes $u^2$ and $u^{k-1}v^\varepsilon$, its other classes contain $u$ at most once, and no group of type $G$ in $M'=M(W',y')$ has the same sum as an element of $M'$ that is not of type $G$.

**Theorem 5.2 [Lean: `separated`; also by hand, where step 4 is a finite check, `r2_local.py`].** If $G$ is separated, then $[W,y]\cong[W',y']$.

*Proof.* By (C1) and (C3) the realizations of $y$ and $y'$ are $\lbrace G\rbrace+R$ and $\lbrace u^2,u^{k-1}v^\varepsilon\rbrace+R$, where $R$ runs over the same set, the realizations of $y-\lbrace b\rbrace$ by $W-G$. In particular $M'\subseteq M$ and $(W',y')$ is sum-free. Write $H=\lbrace G\rbrace$ and $H'=\lbrace u^2,u^{k-1}v^\varepsilon\rbrace$.

1. A group of type $G$ contains $u$ twice, so it is contained in no class of $R$ and in no element of $M$ that is not of type $G$. Conversely a group contained in a group of type $G$ is of type $G$ or equal to $uv$.
2. Different groups of type $G$ have different sums: if $iu+\varepsilon_1v=i'u+\varepsilon_2v$ with $\varepsilon_1\ne\varepsilon_2$, then $v=ju$ with $1\le j=|i-i'|\le k$; $j=1$ is impossible as $u\ne v$, and for $j\ge2$ the group $u^j$ is in $M$ and has sum $v\in W$.
3. Write $z=z_G+m\cdot uv+z_R$, with the members of type $G$ in $z_G$, $m$ members $uv$ and the other members in $z_R$. By (C2), step 2 and Lemma 2.5, $z\approx z'$ if and only if $z_G=z'_G$ and $m\cdot uv+z_R\approx m'\cdot uv+z'_R$. By step 1, $z\in D(W,y)$ if and only if $m=m_1+m_2$ with $z_G+m_1\cdot uv\preceq H$ and $m_2\cdot uv+z_R\preceq R$ for some $R$. The same holds for $(W',y')$ with $H'$.
4. There is an isomorphism $\Phi_0:\downarrow H\to\downarrow H'$ (families of submultisets, ordered by $\preceq$) that maps the families with a member $uv$ onto the families with a member $uv$ and satisfies $\Phi_0(a+uv)=\Phi_0(a)+uv$ whenever $a+uv\preceq H$. These are four finite posets with 3, 7, 5 and 12 elements.
5. Put $\Phi(z)=\Phi_0(z_G)+m\cdot uv+z_R$. By steps 3 and 4 this is a well-defined bijection from $D(W,y)/{\approx}$ to $D(W',y')/{\approx}$. Let $z\preceq z'$. By step 1 the members of $z_G$ go to members of $z'_G$, the members of $z_R$ to members of $z'_R$, and $m=\alpha+\beta$ where $\alpha$ members $uv$ go to members of $z'_G$. So $z_G+\alpha\cdot uv\preceq z'_G$, hence $\Phi_0(z_G)+\alpha\cdot uv\preceq\Phi_0(z'_G)$, and $\beta\cdot uv+z_R\preceq m'\cdot uv+z'_R$. So $\Phi(z)\preceq\Phi(z')$. The inverse map is treated in the same way. $\square$

(C3) does not follow from the other conditions, and Theorem 5.2 fails without it: Example 9.8 (version 7).

## 6. Two examples

**Example 6.1 (87 elements).** Let $u=(1,0)$, $v=(0,1)$ and
```math
W=\lbrace u^4,v^2,(0,2)^2,(0,3)\rbrace,\ y=\lbrace(3,1),(0,4),(1,4)\rbrace;\qquad
W'=\lbrace u^5,v^2,(0,2)^2,(0,3)\rbrace,\ y'=\lbrace(2,0),(2,1),(0,4),(1,4)\rbrace .
```
Both are sum-free with two realizations each. Theorem 5.2 applies to $G=u^3v$, and $[W,y]\cong[W',y']$ with $1,6,17,28,25,9,1$ elements in the ranks. But $|M|=11$ and $|M'|=9$, so there is no local gluing; and since 87 is $3\cdot29$ and neither interval is a product in the sense of Proposition 2.6, splitting into factors does not help. In terms of integers the first interval consists of the products that can be formed from the factors $2,2,2,2,3,3,9,9,27$ on the way to $24\cdot81\cdot162$, the second starts with one more factor 2 and ends at $4\cdot12\cdot81\cdot162$. So replacing separated groups is necessary in any classification by local gluings.

**Example 6.2 (11 elements).** Let $a=3$, $b=5$, $c=4$, $W=\lbrace a,b,c,c,c\rbrace$ and $y=\lbrace2c,3c\rbrace=\lbrace8,12\rbrace$, so $a+b=2c$. The realizations are $\lbrace ab,ccc\rbrace$ and $\lbrace abc,cc\rbrace$. The interval is sum-free with $1,4,5,1$ elements in the ranks. Its automorphism group has order six and permutes the atoms $ab,ac,bc$ arbitrarily. Every automorphism maps simple elements to simple elements, but only two of them (the identity and $a\leftrightarrow b$) come from a local gluing. So the analogue of [P5, Theorem 1.2] ("after normalization every isomorphism is induced by a gluing, up to nine small factors") needs at least this further exception.

## 7. The conjecture

Call $(W,y)$ *reduced* if every entry of $y$ is the sum of a class with at least two elements in some realization (an entry without this property can be removed from $W$ and $y$ without changing the interval). For a reduced sum-free $(W,y)$ proceed as follows.
1. As long as there is a separated group $G$ and $(W,y)$ is not value-injective, replace $(W,y)$ by $(W',y')$ (Theorem 5.2).
2. Split the result by Proposition 2.6 into factors as long as possible.
3. Replace every value-injective factor by its normal form $N$ [P5, Definition 1.0′] and split again; apply 1 to the factors that are not value-injective.

**Conjecture 7.1.** Let $(W,y)$ and $(W',y')$ be reduced and sum-free. Then $[W,y]\cong[W',y']$ if and only if the factors obtained from them by 1–3 correspond one to one such that there is a local gluing between corresponding factors.

"If" holds by Theorem 2.3, Proposition 2.6, Theorem 5.2 and [P5, Proposition 5.5]. "Only if" is known if both intervals are value-injective ([P5, Theorem 1.1]) and if $y$ and $y'$ have one entry each ([P5, Theorem 2.14]). The programs below take the first choice they find in steps 1–3.

**Added in version 12.** "Only if" is false as stated: the result of 1–3 depends on the order of the replacements, and Example 9.20 gives two isomorphic intervals that are not changed by 1–3 and have no local gluing between them. Conjecture 9.22 is a corrected statement. The evidence below is unchanged; it concerns ranges in which this cannot occur (Corollary 9.2).

**What is missing.** Theorem 4.1 restricts the simple elements that an isomorphism can map to non-simple ones, and Corollary 3.4 shows that the simple elements determine an isomorphism. What is missing is a proof that an isomorphism can be changed, by automorphisms and by replacements as in Theorem 5.2, into one that comes from a local gluing. Example 6.2 shows that the argument of [P5, Section 6] does not carry over directly.

**Evidence.** All runs below were repeated by the coordinating instance with the published programs (`../../scripts/general-intervals/conjecture/`, `results.txt`). In none of them is there an isomorphic pair without a correspondence as in the conjecture, or a correspondence between non-isomorphic intervals.

| search | range | sum-free intervals | isomorphism classes | isomorphic pairs |
|---|---|---|---|---|
| `search2.py`, all intervals | values in $\mathbb N^2$ with coordinates $\le3$, 6 or 7 blocks, total sum $\le14$, $\lvert y\rvert\le4$ | 53,786 | 547 | 134,409 |
| same | 0/1 vectors in $\mathbb N^3$, 3 to 8 blocks, $\lvert y\rvert\le4$ | 35,932 | 720 | 21,418 |
| same (`results_1d.txt`) | positive integers $\le7$, 3 to 7 blocks, $\lvert y\rvert\le4$ | 21,626 | 588 | 91,416 |

Here the isomorphic pairs are counted after keeping one interval of each isomorphism class among the value-injective ones; elements of rank $\le1$ are left out. In these ranges rule 1 is never essential, because the smallest example we know that needs it has nine blocks (Example 6.1). So there are also searches that attach pieces (the pairs of Theorem 4.1, the groups of rule R2, and others) to intervals with coincidences and compare the results:

| search | pairs compared | isomorphic pairs |
|---|---|---|
| `mutate.py`: 11 pieces, 32 intervals with coincidences | 6,597 | 4,504 |
| `libtest.py`: 9 pieces, 56 intervals with coincidences | 434 | 278 |
| `family.py`: $u^3v$ against $u^2,u^2v$ | 123 | 77 |
| `kernel.py`, `kernel2.py`, `kernel_gen.py`: parts attached to Example 6.2 and six similar intervals | 16,881 | 5,874 |

Rule 1 was applied many times in these runs (3,130 times in `mutate.py`); (C3) never failed when (C1) and (C2) held. An isomorphism between large intervals with several coincidences has hardly been tested.

**Without sum-freeness** the statement is false. For example $W=\lbrace1^6,2\rbrace$, $y=\lbrace2,2,4\rbrace$ and $W'=\lbrace1^6,3\rbrace$, $y'=\lbrace2,2,5\rbrace$ give isomorphic intervals with 10 elements [P5, Section 7.4]; here the block 2 can take the place of the group $1+1$. We have no conjecture for this case.

## 8. Reliability and provenance

Everything here was produced by AI systems: the statements and proofs by Anthropic Claude (several instances; one searched for counterexamples independently and found Example 6.1, which refuted an earlier version of the conjecture), the programs likewise. One referee from a different model family (OpenAI Codex) read all proofs and recomputed the statements with its own programs on all 64,885 sum-free intervals with at most seven blocks and one-dimensional values at most six: no counterexample to Theorems 3.3, 3.5, 4.1 and 5.2 (8,105 separated groups). Its first report found no wrong theorem, but asked for the programs of Theorem 4.1(iv), corrected the general wording of Example 6.2 and three smaller points. In a second report it checked the programs and reproduced every row of the table in Section 4 with an independent program. While the programs were being prepared for publication, an earlier version was found to have skipped 2,360 of the relation types because of a caching error; the published program treats all of them, with no new pair. After the review, one of the Claude instances found that the conjecture was false with the product condition used in the refereed version (the two conditions of Remark 2.7 instead of (P2)): the interval in Remark 2.7 is isomorphic to $[W',y']$ with $W'=\lbrace(0,1)^3,(0,3),(1,1)^2,(2,1)\rbrace$, $y'=\lbrace(0,4),(2,2),(2,3)\rbrace$, which splits under those conditions while the first does not. Proposition 2.6 in its present form was not refereed but is proved in Lean (version 2), and so are Lemma 1.1 and Theorem 2.3 (version 4), Theorem 5.2 (version 5) and Theorems 3.3 and 3.5 (version 3; the formalization found no error; in step 4 of the proof of Theorem 3.3, $3w=3w'$ implies $w=w'$ because the values are vectors of natural numbers); Remark 2.7 and the evidence for the conjecture were not refereed. We have not searched the literature for general intervals of these posets beyond the searches reported in [P5]; we make no claim of novelty.

## 9. Partial results on the conjecture

The results of this section were found by OpenAI Codex, which was asked to attack Conjecture 7.1 without seeing our attempts (`../../reviews/ANS-271-codex-attack-conjecture-7-1.md`, cited as [A]). One instance of Anthropic Claude refereed the proofs (`../../reviews/ANS-271-referee-note.md`, cited as [R]). **They are proved by hand only; nothing in this section is in Lean, and no human has checked it.** [A] found no counterexample (its searches are described in [A, Section 4]); a counterexample was found later (Example 9.20).

**Proposition 9.1 ((C3) for few entries).** Let $(W,y)$ be sum-free and let $G=u^kv^\varepsilon$ satisfy (C1) and (C2) of Definition 5.1. Let $m=|y|-1$, and let $r$ be the number of copies of $u$ in $W$ minus $k$. If (C3) fails, then $m\ge k+r+1$. In particular (C3) follows from (C1) and (C2) if $|y|\le k+1$.

*Proof.* First, $b$ occurs once in $y$: a class $H\ne G$ with sum $b$ in a realization would give $b\in W$ if $|H|=1$, against sum-freeness, and a group not of type $G$ with the sum of $G$ if $|H|\ge2$, against (C2). Take a realization of $y'$ and call $A$, $B$ its classes with sums $2u$ and $b-u$ (if these are equal, choose). If $A\uplus B$ contains $u$, remove one $u$ and merge the two classes: this is a realization of $y$ whose class of sum $b$ is $G$ by (C1), so $A\uplus B=G+\lbrace u\rbrace$. The only submultiset of $G+\lbrace u\rbrace$ with sum $2u$ is $u^2$ (one containing $v$ would give $v=u$ or $v=2u$, the latter against sum-freeness), so $A=u^2$, $B=u^{k-1}v^\varepsilon$, and the other classes contain $u$ at most once by (C1). So a realization of $y'$ that is not of this form has no $u$ in $A\uplus B$. If another class $C$ of it contained $u$ twice, exchanging $u^2\subseteq C$ with $A$ would give a realization of $y'$ with $A=u^2$, hence $B=u^{k-1}v^\varepsilon$ by the first case; but $B$ was not changed and contains no $u$. So the $k+r+1$ copies of $u$ in $W'$ lie in different classes among the $m$ others, and $m\ge k+r+1$. Finally, if every realization of $y'$ has the form above, then $M'\subseteq M$ and the last clause of (C3) follows from (C2). $\square$

**Corollary 9.2.** If $(W,y)$ is reduced and (C3) fails, then $|W|\ge3k+\varepsilon+2$, that is at least 11, 12, 14, 15 for $G=u^3,u^3v,u^4,u^4v$. So the searches of Section 7 (at most four entries in $y$) could not have found a failure of (C3). [A] also tested 6,000 random inputs with 11 to 17 blocks and 5 to 7 entries of $y$ (2,487 of them with (C1)); none had (C1), (C2) and not (C3). Nevertheless (C3) does not always follow: Example 9.8.

**Theorem 9.3 (step 2 does not depend on choices) [A, Theorem 2].** Let $(W,y)$ be reduced and sum-free. Any two decompositions obtained by repeated use of Proposition 2.6 have a common refinement obtained in the same way. Hence splitting as long as possible gives the same list of factors $(W_i,y_i)$, up to order. (Proof in [A, 3.2]; the two steps that [R] asks to spell out are given there.)

**Proposition 9.4 (termination) [A, Proposition 3].** Every sequence of replacements and splittings allowed in steps 1–3 is finite. (The number of groups, summed over the factors, decreases in every replacement and is unchanged by splitting, which increases the number of factors.)

In all cases computed in [A, 4.3] the final list of factors was independent of the choices in step 1; in general it is not (Example 9.20).

**Theorem 9.5 (a family containing Example 6.2) [A, Theorem 4].** Let $a,b,c$ be different values with $a+b=2c$, let $k\ge0$, $W=\lbrace a,b,c^{2k+3}\rbrace$, $y=\lbrace(2c)^{k+1},3c\rbrace$, and assume that $(W,y)$ is sum-free. Then $[W,y]$ has exactly two realizations and $6k+11$ elements; its automorphism group is $S_3$, acting by the permutations of the atoms $ab$, $ac$, $bc$, and every automorphism preserves simple elements; exactly two automorphisms are induced by local gluings; steps 1–3 do not change $(W,y)$; and two intervals of this family are isomorphic only if they have the same $k$, in which case there is a local gluing between them. So Conjecture 7.1 holds within this family. ($k=0$ is Example 6.2.)

**Theorem 9.6 (rank three, classes of two elements) [A, Theorem 5].** Let $[W,y]$ and $[W',y']$ be reduced and sum-free of rank three, and suppose that every class of every realization has two elements, on both sides. Then every isomorphism $[W,y]\to[W',y']$ is induced by a local gluing. Example: $W=\lbrace11,\ldots,16\rbrace$, $y=\lbrace25,27,29\rbrace$ has two realizations, 14 elements and 72 automorphisms.

**Example 9.7 (an isomorphism need not preserve simple elements) [A, Section 2].** $W=\lbrace1,1,3,3,5\rbrace$, $y=\lbrace6,7\rbrace$ is reduced and sum-free, has 11 elements and is not changed by steps 1–3. Its automorphism group has order four, and two of its automorphisms exchange simple with non-simple elements of rank two. The other two preserve them, so this is not a counterexample to the conjecture; it shows that a proof cannot start from "after steps 1–3 every isomorphism preserves simple elements".

**Example 9.8 ((C3) is independent, and necessary).** Let $u=116$, $G=u^3$ ($k=3$, $\varepsilon=0$, $b=348$),
```math
W=\lbrace38,38,40,43,70,76,77,114,116,116,116,118,119,155\rbrace,\qquad y=\lbrace154,194,234,306,348\rbrace .
```
Then $(W,y)$ is reduced and sum-free and has exactly one realization, $\lbrace38,43,70,155\rbrace$, $\lbrace38,77,119\rbrace$, $\lbrace40,114\rbrace$, $\lbrace76,118\rbrace$, $\lbrace116,116,116\rbrace$, so (C1) holds, and (C2) holds. But $W'=W+\lbrace116\rbrace$, $y'=\lbrace154,194,232,232,234,306\rbrace$ has a second realization
```math
\lbrace43,70,119\rbrace,\ \lbrace77,155\rbrace,\ \lbrace38,40,116\rbrace,\ \lbrace38,116\rbrace,\ \lbrace76,114,116\rbrace,\ \lbrace116,118\rbrace ,
```
in which the two classes of sum $232=2u$ contain no $u$ and the four copies of $u$ lie in the four other classes. So (C3) fails; this is the situation of Proposition 9.1 with $m=4=k+r+1$, $r=0$, so the bound there is attained. Moreover $[W,y]$ has 900 elements and $[W',y']$ has 1,797 (and $(W',y')$ is again sum-free), so the two intervals are not isomorphic: the conclusion of Theorem 5.2 does not hold under (C1) and (C2) alone, and step 1 of Section 7 has to test (C3). The example has 14 blocks (Corollary 9.2 requires at least 11); we do not know the smallest number of blocks. It was found by an instance of Anthropic Claude that fixed the shape of the two realizations first and solved for the values; all the claims above are recomputed from the definitions by `../../scripts/general-intervals/c3_counterexample.py`, written independently by the coordinating instance (a few seconds). No human has checked it.

The remaining results of this section are from a second report of OpenAI Codex (`../../reviews/ANS-272-codex-confluence-and-pairs.md`, cited as [A2]) and were refereed by one instance of Anthropic Claude (`../../reviews/ANS-272-referee-note.md`, cited as [R2]). Hand proofs only.

**Theorem 9.9 (classes of two elements, any rank) [A2, Theorem 6].** Let $(W,y)$ and $(W',y')$ be reduced and sum-free and suppose that every class of every realization has exactly two elements, on both sides. Then every isomorphism $[W,y]\to[W',y']$ is induced by a local gluing. In particular Conjecture 7.1 holds for such intervals, and no splitting is needed. This contains Theorem 9.6. (The proof labels every cover $X\lessdot Z$ by the pair that is merged, shows that an interval of rank two is a chain or a diamond according to whether its two labels are equal, and that labels are constant along opposite sides of the diamonds; so an isomorphism acts on the pairs, compatibly with realizations and with $\approx$. It uses that two pairs are determined by their content and their sums.)

**Proposition 9.10 (step 1 does not change value-injectivity) [A2, Theorem 4].** If $G$ is separated in a sum-free $(W,y)$, then $(W,y)$ is value-injective if and only if $(W',y')$ is. So the condition "not value-injective" in step 1 holds along a whole sequence of replacements or not at all. On a value-injective factor, the replacement does not change the normal form of [P5].

**Proposition 9.11 (two separated groups) [A2, Lemma 1, Lemma 2, Theorem 3].** Let $G_1\ne G_2$ be separated in a sum-free $(W,y)$, $G_i=u_i^{k_i}v_i^{\varepsilon_i}$. Then $u_1\ne u_2$; after the replacement at $G_1$ the interval is sum-free and $G_2$ satisfies (C1) and (C2); the two replacements, as operations on $(W,y)$, commute; and $G_2$ is separated after the replacement at $G_1$ if and only if $G_1$ is separated after the replacement at $G_2$. Both are separated whenever $|y|$ is at most the larger of the multiplicities of $u_1$ and $u_2$ in $W$. In general it is false: Example 9.16 (version 10). [A2] found no failure among inputs with 9 to 17 blocks, of which 188 pairs on intervals that are not value-injective lie outside the proved range.

**Proposition 9.12 (replacement and splitting) [A2, Proposition 5].** If a reduced sum-free $(W,y)$ splits by Proposition 2.6 and $G$ is separated, then $G$ lies in one factor, is separated there, and the replacement at $G$ replaces that factor and leaves the others unchanged.

By 9.3, 9.4, 9.10 and 9.12, the only open point in the independence of steps 1–3 from the choices is the order of two replacements. By Example 9.16 a second separated group can stop being separated, so (C3) has to be tested again after every replacement; the final list of factors can depend on the order (Example 9.20).

The next results are from a third report of OpenAI Codex (`../../reviews/ANS-273-codex-beyond-pairs.md`, cited as [A3]), refereed by one instance of Anthropic Claude (`../../reviews/ANS-273-referee-note.md`, cited as [R3]).

**Theorem 9.13 (rank three, classes of two or three elements) [A3, Theorems 2, 3, Corollary 4].** Conjecture 7.1 holds for reduced sum-free intervals of rank three in which every realization class has two or three elements (on both sides). More precisely, such an interval has three pairs (Theorem 9.9) or five blocks, one pair and one triple in every realization. In the second case it is value-injective, or it has exactly two realizations $\lbrace P,Q+e\rbrace$ and $\lbrace Q,P+e\rbrace$, where $P\ne Q$ are pairs with the same sum and without a common value, $W=P\uplus Q\uplus\lbrace e\rbrace$ and $y=\lbrace\sigma(P),\sigma(P)+e\rbrace$. Then there are five cases:

| Type | $P$ | $Q$ | $e$ | Ranks | Automorphisms | of which local gluings |
|---|---|---|---|---|---|---|
| A | $ab$ | $cd$ | a new value | 1, 6, 7, 1 | 8 (dihedral) | 8 |
| B | $ab$ | $cd$ | $a$ | 1, 5, 6, 1 | 2 | 2 |
| C | $aa$ | $bc$ | a new value | 1, 5, 6, 1 | 2 | 2 |
| D | $aa$ | $bc$ | $a$ | 1, 4, 5, 1 | 6 ($S_3$) | 2 |
| E | $aa$ | $bc$ | $b$ | 1, 4, 5, 1 | 4 | 2 |

Types B and C are related by a local gluing; apart from this the types are pairwise not isomorphic, and they are not changed by steps 1–3. Type D is Example 6.2 and type E is Example 9.7.

**Example 9.14 (a third kind of automorphism that is not a local gluing) [A3, 2.2].** $W=\lbrace1,2,3,4,4,6,6\rbrace$, $y=\lbrace5,7,14\rbrace$ is reduced and sum-free with the two realizations $\lbrace14,34,266\rbrace$ and $\lbrace16,23,446\rbrace$ (digits are values). The interval has 29 elements (ranks 1, 8, 12, 7, 1), so it is not a product, and steps 1–3 do not change it. It has 72 automorphisms, of which 8 are induced by local gluings; these 8 are exactly the automorphisms that preserve simple elements. It contains no interval of type D or E. So the automorphisms that are not local gluings are not exhausted by the two kinds of Examples 6.2 and 9.7 acting on factors. This is not a counterexample to Conjecture 7.1, which only asks for the existence of local gluings between factors.

**Remark 9.15 [A3, 2.1].** An isomorphism that preserves simple elements in both directions need not be induced by a local gluing (type D: all six automorphisms preserve simple elements), and this cannot be repaired by weakening only condition (c) of Definition 1.2: the bijection of $M$ forced by the action on simple elements violates (b). In the computations of [A3, 4.4] and [R3] every isomorphism that preserves simple elements and maps realizations to realizations was induced by a local gluing (classes of at most three elements; values 1 to 8 with at most 7 blocks, and $\mathbb N^2$); this is not proved.

**Example 9.16 (two separated groups; the second question of Proposition 9.11).** Let
```math
W=\lbrace10,11,40,40,40,42,119^4,160,160,198,317^3,504,505\rbrace,\qquad y=\lbrace476,518,596,596,951\rbrace,
```
$G_1=317^3$ and $G_2=119^4$. Then $(W,y)$ is sum-free with one realization, and $G_1$ and $G_2$ are both separated, (C3) included. After the replacement at $G_1$ the group $G_2$ satisfies (C1) and (C2) but not (C3), and the same holds with the roles exchanged: the result of both replacements has a second realization
```math
\lbrace10,119,505\rbrace,\ \lbrace11,119,504\rbrace,\ \lbrace40,42,119,317\rbrace,\ \lbrace40,198\rbrace,\ \lbrace40,317\rbrace,\ \lbrace119,160,317\rbrace,\ \lbrace119,160,317\rbrace .
```
The intervals $[W,y]$, $[W_1,y_1]$, $[W_2,y_2]$ have 9,840 elements each (as Theorem 5.2 requires) and $[W_{12},y_{12}]$ has 29,037. Here $|y|=5$ exceeds the multiplicities 3 and 4, so there is no conflict with Proposition 9.11. The example was found by an instance of Anthropic Claude with the method of Example 9.8; everything stated above is recomputed by `../../scripts/general-intervals/two_groups_example.py`, written independently by the coordinating instance. In this example $(W,y)$ splits by Proposition 2.6, and according to the instance that found it the final factors of steps 1–3 are the same for both orders (the groups $u_i^{k_i}$ split off as value-injective factors, which step 3 normalizes); this last statement was not recomputed independently. In Example 9.20 the final factors differ.

The last results are from a fourth report of OpenAI Codex (`../../reviews/ANS-274-codex-realization-preserving.md`, cited as [A4]), refereed by one instance of Anthropic Claude (`../../reviews/ANS-274-referee-note.md`, cited as [R4]).

**Theorem 9.17 (which isomorphisms come from local gluings) [A4, Theorem 5].** Let $(W,y)$ and $(W',y')$ be sum-free (no condition on the sizes of the classes). An isomorphism $\Phi:[W,y]\to[W',y']$ is induced by a local gluing if and only if
1. $\Phi$ and $\Phi^{-1}$ map simple elements to simple elements, and
2. the bijection $\psi:M\to M'$ defined by $\Phi(\langle g\rangle)=\langle\psi(g)\rangle$ maps the set of realizations of $y$ onto the set of realizations of $y'$ (applied to every class with at least two elements, with multiplicities).

The local gluing is then unique. (Condition (a) of Definition 1.2 follows from 1, condition (b) is 2, and (c) is proved by reconstructing every element from the simple elements below it; the pairs of Theorem 3.5 are the cases that need care.) Theorem 9.9 is the case in which 1 and 2 hold for every isomorphism.

**Theorem 9.18 (rank at most four) [A4, Theorem 6].** Let both intervals be reduced and sum-free of rank at most four, with all realization classes of two or three elements. If no class is $aaa$, every isomorphism that preserves simple elements in both directions is induced by a local gluing. If every class of three elements consists of three different values, every isomorphism is induced by a local gluing.

**Remark 9.19 (what remains of Conjecture 7.1).** By Theorem 9.17, two sum-free intervals are related by a local gluing if and only if some isomorphism between them satisfies 1 and 2. So what "only if" in Conjecture 7.1 requires of two corresponding final factors of steps 1–3 is: *if they are isomorphic, then some isomorphism between them preserves simple elements in both directions and maps realizations onto realizations.* Examples 6.2, 9.7 and 9.14 show that not every isomorphism does. **This is false in general** (Example 9.20, where the two final factors are isomorphic and no isomorphism has properties 1 and 2); it is the statement that a corrected conjecture has to avoid. For rank four and classes of at most three elements [A4, Section 4] computed all relation types: there are 69 final types that are not value-injective (15, 47 and 7 with classes of sizes (3,3), (3,2,2) and (2,2,2,2)), and between any two isomorphic ones there is a local gluing; this is a computation, not a proof.

The last part of this section is from version 12. The example was found by an instance of Anthropic Claude that was asked whether the result of steps 1–3 depends on the order of the replacements. The coordinating instance recomputed it from the definitions (`../../scripts/general-intervals/order_example.py`), and OpenAI Codex refereed it with its own programs (`../../reviews/ANS-275-codex-referee-order-counterexample.md`, cited as [A5]; programs in `../../scripts/general-intervals/referee275/`). The certificates by hand below are from [A5]. Nothing here is in Lean except Theorem 5.2, and no human has checked it.

**Example 9.20 (Conjecture 7.1 is false as stated; steps 1–3 depend on the order).** Let
```math
\begin{aligned}
W=\lbrace&376^3,\ 636^2,\ 1678^2,\ 2127,\ 2520,\ 3344^2,\ 3346,\ 3551^2,\ 5028,\ 5034,\ 7572,\ 8166^4,\ 9230^3,\ 9432^4,\ 12546,\ 17562\rbrace,\\
y=\lbrace&17598,\ 24288,\ 28049,\ 28672,\ 31026,\ 43730\rbrace
\end{aligned}
```
(30 blocks), $G_1=8166^3\cdot3551$ (sum 28049) and $G_2=9432^3\cdot376$ (sum 28672). Put $D=\lbrace1678,7572,9230,12546\rbrace$ and $E=\lbrace376,636,2520,3344,5028,5034,9230,17562\rbrace$. Then $(W,y)$ is reduced and sum-free with exactly three realizations $\lbrace A_i,B_i,G_1,G_2,D,E\rbrace$:

| $i$ | $A_i$ (sum 17598) | $B_i$ (sum 24288) |
|---|---|---|
| 0 | $\lbrace8166,9432\rbrace$ | $\lbrace376,636,1678,2127,3344,3346,3551,9230\rbrace$ |
| 1 | $\lbrace376,636,1678,2127,3551,9230\rbrace$ | $\lbrace3344,3346,8166,9432\rbrace$ |
| 2 | $\lbrace1678,3344,3346,9230\rbrace$ | $\lbrace376,636,2127,3551,8166,9432\rbrace$ |

Both $G_1$ and $G_2$ are separated ((C1), (C2), (C3) of Definition 5.1). Let $F_1$ and $F_2$ be the results of the replacement at $G_1$ and at $G_2$:
```math
F_1=(W+\lbrace8166\rbrace,\ y-\lbrace28049\rbrace+\lbrace16332,19883\rbrace),\qquad F_2=(W+\lbrace9432\rbrace,\ y-\lbrace28672\rbrace+\lbrace18864,19240\rbrace).
```
By Theorem 5.2, $[F_1]\cong[W,y]\cong[F_2]$. Further:

1. $F_1$ and $F_2$ are reduced and sum-free, have three realizations each (those above, with $G_1$ replaced by $8166^2$ and $8166^2\cdot3551$, respectively $G_2$ by $9432^2$ and $9432^2\cdot376$), and are not value-injective.
2. *Neither contains a separated group.* In $F_1$ the only class $u^kv^\varepsilon$ (any $k\ge2$) with (C1) and (C2) is $G_2$, and (C3) fails for it; in $F_2$ the same holds with $G_1$. The reason is the same in both cases: after both replacements there is a fourth realization,
```math
\lbrace3551^2,9230\rbrace,\ \lbrace8166,9432\rbrace,\ \lbrace636,5028,5034,8166\rbrace,\ \lbrace1678,17562\rbrace,\ \lbrace376^2,2127,7572,9432\rbrace,\ \lbrace3344,3346,8166,9432\rbrace,\ \lbrace1678,2520,8166,9230,9432\rbrace,\ \lbrace376,636,3344,8166,9230,9432,12546\rbrace
```
(sums 16332, 17598, 18864, 19240, 19883, 24288, 31026, 43730).
3. *Neither splits by Proposition 2.6.* The entries 17598 and 24288 must stay together in a splitting with (P1), and every other entry has the same class in all realizations. If a group lies in $M$ of both parts of a splitting with (P1), then merging it on one side or on the other gives the same element, so (P2) fails. Such common groups are $\lbrace3551,8166\rbrace$ (between the unit $\lbrace A_i,B_i\rbrace$ and $G_1$ or its replacement $8166^2\cdot3551$), $\lbrace376,9432\rbrace$ (with $G_2$ or $9432^2\cdot376$), $\lbrace1678,9230\rbrace$ (with $D$), $\lbrace376,636\rbrace$ (with $E$), and $u^2$ between the two classes of a replacement. So every splitting with (P1) separates two units that share a group.
4. Hence steps 1–3 change neither $F_1$ nor $F_2$, whatever choices are made; and starting from $(W,y)$ they end in $F_1$ or in $F_2$, depending on which group is replaced first.
5. *There is no local gluing from $F_1$ to $F_2$.* A local gluing preserves inclusion between groups (condition (a) with $r=1$), hence the number of elements of a group (the longest chain of groups below $g$ has $|g|-1$ members), and it preserves which groups are classes of which realizations (condition (b)). So it maps $E$ (the only class of eight elements that lies in all realizations) to $E$, the class $T$ (the only class of four elements in all realizations with exactly two pairs below it: $T=9432^3\cdot376$ in $F_1$, $T=8166^3\cdot3551$ in $F_2$) to $T$, and the pair $a\subseteq T$ that lies in only one group of three elements below $T$ ($a=\lbrace376,9432\rbrace$ in $F_1$, $a=\lbrace3551,8166\rbrace$ in $F_2$) to $a$. In $F_1$ the group $\lbrace376,636,9432\rbrace\subseteq B_2$ has three elements and contains both $a$ and a pair contained in $E$, namely $\lbrace376,636\rbrace$. In $F_2$ no group of three elements does, because $a$ is disjoint from $E$.

So $[F_1]\cong[F_2]$, both are final for steps 1–3, and they are not related by a local gluing: "only if" in Conjecture 7.1 fails. By Theorem 9.17 no isomorphism $[F_1]\to[F_2]$ preserves simple elements in both directions and maps realizations onto realizations; the isomorphism given by Theorem 5.2 maps the simple element $\langle G_2\rangle$ to the element with the two groups $9432^2$ and $9432^2\cdot376$. The three intervals have 70, 2,172 and 39,658 elements of ranks 1, 2 and 3 (computed for each separately; the total numbers of elements were not computed).

*A smaller example [A5, 5.1].* Merging $636+5028+5034=10698$ and $2520+9230=11750$ inside $E$, that is
```math
\widetilde W=\lbrace376^3,\ 636,\ 1678^2,\ 2127,\ 3344^2,\ 3346,\ 3551^2,\ 7572,\ 8166^4,\ 9230^2,\ 9432^4,\ 10698,\ 11750,\ 12546,\ 17562\rbrace
```
(27 blocks) with the same $y$, $G_1$, $G_2$, gives an example with the same properties (three realizations; 57, 1,316 and 17,097 elements of ranks 1, 2, 3; an invariant of the same kind with values 3 and 1 excludes a local gluing, [A5, 5.2]). A third example with smaller values, found by the instance that found the first one and recomputed by the coordinating instance (`order_example.py 26`), has 26 blocks:
```math
W=\lbrace56^2,\ 59,\ 116,\ 166^3,\ 236^2,\ 285,\ 287,\ 462^2,\ 802^4,\ 908^2,\ 1026^4,\ 1477,\ 1714,\ 1826\rbrace,\qquad y=\lbrace1828,\ 2405,\ 2572,\ 2743,\ 3364,\ 3986\rbrace,
```
$G_1=1026^3\cdot908$, $G_2=802^3\cdot166$ (three realizations; $|M|=194$, and 192 after either replacement; 48, 953 and 10,770 elements of ranks 1, 2, 3). We do not know the smallest example. For this mechanism (two separated groups, each of which destroys (C3) for the other) [A5, 5.3] derives $|W|\ge12$ from Proposition 9.1; this bound was not refereed.

**Remark 9.21 (the range of $k$) [A5, 2.3].** The restriction $k\in\lbrace3,4\rbrace$ in Definition 5.1 is needed: for $W=\lbrace1^5\rbrace$, $y=\lbrace5\rbrace$, $G=1^5$ the conditions (C1), (C2), (C3) hold, but $[W,y]$ has 7 elements (the partitions of 5) and $[\lbrace1^6\rbrace,\lbrace2,4\rbrace]$ has 8. Up to version 11 the restriction was stated only in the sentence before the definition (and in the Lean theorem).

**Conjecture 9.22 (corrected statement; true in rank at most four, false in rank five: Theorems 9.27, 9.30, 9.33).** Consider finite lists of reduced sum-free pairs $(W,y)$, a list standing for the product of its intervals. Let $\sim$ be the smallest equivalence relation on such lists that is compatible with adding further members to both lists and contains: (i) a local gluing between two members; (ii) a replacement at a separated group (Theorem 5.2), *in either direction*; (iii) a splitting by Proposition 2.6, or its inverse; (iv) replacing a value-injective member by its normal form [P5, Definition 1.0′], or the inverse. Then $[W,y]\cong[W',y']$ if and only if $(W,y)\sim(W',y')$.

"If" holds, by the results quoted after Conjecture 7.1. In Example 9.20, $F_1\sim(W,y)\sim F_2$. Unlike Conjecture 7.1, this statement does not give a procedure to decide isomorphism, and it has not been tested beyond the examples of this paper.

**Proposition 9.23 (the inverse replacement gives no normal form either) [A5, 4.2–4.3].** A sequence of inverse replacements (merging $u^2$ and $u^{k-1}v^\varepsilon$ when the result has a separated group $u^kv^\varepsilon$) is finite, since $|W|$ decreases. Its result depends on the choices, also up to local gluing: from $S=(\lbrace3^5,4^4\rbrace,\lbrace6,8,8,9\rbrace)$, with the only realization $\lbrace3^2,3^3,4^2,4^2\rbrace$, one obtains $A=(\lbrace3^5,4^3\rbrace,\lbrace6,9,12\rbrace)$ (inverse replacement at $4^3$) and $B=(\lbrace3^4,4^4\rbrace,\lbrace8,8,12\rbrace)$ (at $3^4$). In both the group is separated, neither admits a further inverse replacement (the only candidate leads to $(\lbrace3^4,4^3\rbrace,\lbrace12,12\rbrace)$, where (C2) fails), and there is no local gluing between them because only $M(B)$ contains a group of four elements. These three pairs are value-injective, so here step 3 (normal forms) removes the difference; the example only shows that "replace backwards as long as possible" is not a normal form by itself. In Example 9.20 the inverse replacement leads from $F_1$ and from $F_2$ back to $(W,y)$. Moreover the property "admits no inverse replacement" is not invariant under local gluings [A6, 3.4]: renaming the values $3\mapsto1$, $4\mapsto10$ is a local gluing from $A$ and $B$ to $(\lbrace1^5,10^3\rbrace,\lbrace2,3,30\rbrace)$ and $(\lbrace1^4,10^4\rbrace,\lbrace4,20,20\rbrace)$, and both of these come by one replacement from $(\lbrace1^4,10^3\rbrace,\lbrace4,30\rbrace)$, in which $1^4$ and $10^3$ are separated.

The following three results are from a sixth report of OpenAI Codex (`../../reviews/ANS-276-codex-attack-conjecture-9-22.md`, cited as [A6]), which was asked to attack Conjecture 9.22 and found no counterexample. One instance of Anthropic Claude refereed the proofs (`../../reviews/ANS-276-referee-note.md`, cited as [R6]): no statement was found wrong; two small additions are given there. Hand proofs; not in Lean; no human has checked them.

**Theorem 9.24 ((C3) is exactly what is needed) [A6, Theorem 1].** Let $(W,y)$ be sum-free and let $G_1,\ldots,G_n$ be different groups $u_i^{k_i}v_i^{\varepsilon_i}$ ($k_i\in\lbrace3,4\rbrace$), each with (C1) and (C2). Let $(W_S,y_S)$ be the result of the formal replacement at all $G_i$ at once, and call a realization of $y_S$ *standard* if it comes from a realization of $y$ by replacing each $G_i$ by $u_i^2$ and $u_i^{k_i-1}v_i^{\varepsilon_i}$. Then $[W,y]$ is isomorphic to the quotient of the families below standard realizations, whose underlying set embeds into $[W_S,y_S]$; and if there is a realization that is not standard, then $|[W_S,y_S]|>|[W,y]|$. Hence
```math
[W_S,y_S]\cong[W,y]\iff |[W_S,y_S]|=|[W,y]|\iff\text{every realization of }y_S\text{ is standard}\iff\text{the numbers of realizations agree}.
```
For one group with (C1) and (C2) this says: (C3) holds if and only if $[W',y']\cong[W,y]$. So Theorem 5.2 cannot be extended by weakening (C3) alone, and in Examples 9.16 and 9.20 the result of both replacements (which has one realization more) is not isomorphic to the other three intervals. Whether a set of groups can be replaced at once although no order of single replacements is allowed is not known; no such case was found.

**Theorem 9.25 (an invariant of the moves) [A6, Theorem 2].** For $(W,y)$ let $\mathcal Q(W,y)$ be the map $D\to[W,y]$, $z\mapsto[z]$, between the partially ordered sets $(D,\preceq)$ and $[W,y]$; for a list take the product. The isomorphism class of $\mathcal Q$ (pairs of order isomorphisms commuting with the maps) is the same for lists equivalent under the relation $\sim$ of Conjecture 9.22. In particular the product of the numbers of realizations of the members is an invariant of $\sim$. (For move (iv) this uses that the normal form of [P5] is value-injective, reduced and sum-free.)

Therefore two isomorphic reduced sum-free intervals with different numbers of realizations, or more generally with non-isomorphic $\mathcal Q$, would refute Conjecture 9.22. None was found: [A6, 4.2] compared all reduced sum-free intervals with values 1 to 7, 8 or 9 blocks and rank at most six (148,801 intervals in 6,000 isomorphism classes) and four further ranges, and [R6] three ranges (for instance values 1 to 6 with 3 to 8 blocks: 22,820 intervals, 2,807 isomorphism tests between intervals whose invariants differ). This is numerical evidence only, in ranges where steps 1–3 already work.

**Theorem 9.26 ($\sim$ is decidable) [A6, Theorem 3].** For finite lists of reduced sum-free pairs the relation $\sim$ is decidable, and a list of the class with the smallest total number of blocks can be computed. (A reduced sum-free pair of rank $r$ has at most $2r$ blocks, since no entry of $y$ lies in $W$; the moves preserve the total rank; a pair with at most $N$ blocks is related by a local gluing to one with values at most $N!\,N^{N-1}$, because all conditions involved are equalities and inequalities between sums of sub-multisets; so the moves act on a finite graph.) So for every rank Conjecture 9.22 is a finite statement. The bound is far too large for a computation; the graph was not built.

The rest of this section is from a seventh report of OpenAI Codex (`../../reviews/ANS-277-codex-conjecture-9-22-graph.md`, cited as [A7]), asked to search for counterexamples to Conjecture 9.22 where (C3) can fail and to make Theorem 9.26 usable. One instance of Anthropic Claude refereed the proofs of [A7, Section 3] (`../../reviews/ANS-277-referee-note.md`, cited as [R7]): no statement was found wrong; five small additions are listed there. Hand proofs; not in Lean; no human has checked them.

**Theorem 9.27 (rank at most three) [A7, Lemmas 1, 2, Theorem 3].** Let $(W,y)$ be reduced and sum-free of rank $r=|W|-|y|\le3$.

1. Every element of $[W,y]$ other than the top has exactly one representative in $D$, and the representatives of the top are the realizations. So $|D|=|[W,y]|+\rho-1$, where $\rho$ is the number of realizations, and the interval is value-injective if and only if $\rho=1$.
2. If $|W|=6$ and $r=3$, then $\rho\le2$; if $\rho=2$, the two realizations consist of three different pairs each and have no pair in common, and $[W,y]$ is two copies of the Boolean lattice $B_3$ with the bottoms identified and the tops identified (14 elements). Example: $W=\lbrace11,12,13,14,15,16\rbrace$, $y=\lbrace25,27,29\rbrace$.
3. Up to isomorphism there are exactly 1, 3 and 15 intervals $[W,y]$ of rank 1, 2 and 3. In rank three, ten of the fifteen are value-injective ($\rho=1$), four are the types A, B/C, D, E of Theorem 9.13 ($|W|=5$, $\rho=2$), and one is the interval of item 2. The fifteen are distinguished by the number $a$ of atoms and the numbers $\delta$ of lower covers of the coatoms:

| | $\rho$ | $a$ | $\delta$ | | $\rho$ | $a$ | $\delta$ |
|---|---|---|---|---|---|---|---|
| $aaaa$ | 1 | 1 | 1,1 | $abc;ab$ | 1 | 3 | 1,2,2,3 |
| $aaab$ | 1 | 2 | 1,2,2 | $abc;dd$ | 1 | 4 | 2,2,2,3 |
| $aabb$ | 1 | 3 | 1,2,2,2 | $aa;aa;aa$ | 1 | 1 | 1 |
| $aabc$ | 1 | 4 | 2,2,2,2,3 | type A | 2 | 6 | 2,2,2,2,2,3,3 |
| $abcd$ | 1 | 6 | 2,2,2,3,3,3,3 | types B, C | 2 | 5 | 2,2,2,2,2,3 |
| $aaa;bc$ | 1 | 2 | 1,2 | type D | 2 | 4 | 1,2,2,2,3 |
| $aab;cc$ | 1 | 3 | 2,2,2 | type E | 2 | 4 | 2,2,2,2,2 |
| | | | | two realizations by three pairs | 2 | 6 | 2,2,2,2,2,2 |

(In the first ten rows the letters are different values and the semicolon separates the classes of the only realization.)

4. **Conjecture 9.22 holds for single pairs of rank at most three, and for lists of members of positive rank of total rank at most three**: two such are isomorphic if and only if they are related by $\sim$; in fact moves (i), (iii) and (iv) suffice.

*Sketch of the proof.* 1: a family of rank at most two is one pair, one triple or two pairs; two different ways to split four entries into two pairs with the same two sums give the same family of value-multisets ($a+b=a+c$ or $a+b=b+d$). 2: two realizations cannot share a pair (cancel it and use 1), and a realization $\lbrace P,P,Q\rbrace$ leaves no room for another one. After replacing the values by positive integers with the same equalities and inequalities between sums of sub-multisets [R7, 1], let $a$ be the smallest and $f$ the largest value. Each realization has a pair through $a$, different realizations have different ones, and such a pair is determined by its sum; so $\rho\le3$, and $\rho=3$ would give $\max y\le a+f\le\min y$. 3: $|W|\le2r$, so the classes of a realization have sizes $(4)$, $(3,2)$ or $(2,2,2)$; for $\rho=1$ the interval is the set of families below the realization and one lists the cases; for $\rho=2$ use Theorem 9.13 and item 2. A bounded poset of rank three is determined by the incidences between atoms and coatoms, and the fifteen pairs $(a,\delta)$ differ. 4: for $\rho=1$ this is [P5, Theorem 1.1] (normalize by (iv), a gluing of normal forms is a local gluing); for $|W|=5$, $\rho=2$ it is Theorem 9.13; for item 2 any bijection of the six pairs that maps realizations to realizations is a local gluing, since by item 1 the only two different equivalent families are the realizations. For lists use Proposition 2.6. $\square$

[A7, Proposition 4] also shows that in rank at most three the multiplicities of the values together with the set of realizations (as abstract multisets of multisets of colours) determine the interval, and that all such "realization types" can be enumerated without a bound on the values, by exact linear algebra; there are 2, 18 and 261 of them in ranks 1, 2, 3 (27 with two realizations). The referee did not audit that program. From rank four on a proper element can have several representatives, and this description is no longer enough.

**Example 9.28 (a search where (C3) fails) [A7, Sections 2, 4].** No counterexample to Conjecture 9.22 was found. By Theorem 9.25 a counterexample would be given by two isomorphic intervals with different numbers of realizations. [A7] built 257 different reduced sum-free pairs with a group satisfying (C1), (C2) and not (C3), 168 of them with at least three realizations, in structured families (variations of Examples 9.8, 9.16, 9.20; a six-parameter family of the kind of Example 9.8; attaching equal sums), and compared 4,774 intervals with 11 to 32 blocks: of the pairs of intervals with different realization data, 75 had rank numbers that did not exclude an isomorphism, and for all 75 an isomorphism test gave no isomorphism. One of the pairs, recomputed by the coordinating instance: for
```math
W=\lbrace1,12,14^2,17,23,27,30,36,41,50,51^3,53,55,76,79,836\rbrace,\qquad y=\lbrace65,77,77,92,140,153,913\rbrace,\qquad G=51^3
```
(19 blocks) there are three realizations, (C1) and (C2) hold, the formal replacement has six realizations (in three of them the two classes of sum 102 are $\lbrace17,30,55\rbrace$ and $\lbrace23,79\rbrace$), and the intervals have 17,550 and 38,004 elements, in accordance with Theorem 9.24. These families are samples with much product structure, not an exhaustive search.

**Remark 9.29 (where a general proof stops) [A7, 3.5].** One cannot prove Conjecture 9.22 by first fixing the action of an isomorphism on the atoms and then correcting it in higher ranks: in Example 9.7 the exchange of the atoms $\langle1,1\rangle$ and $\langle1,3\rangle$ extends to an automorphism, the five elements of rank two have five different sets of lower covers, so the extension is unique, and it maps both simple elements of rank two to elements that are not simple. And an isomorphism that preserves simple elements need not come from a local gluing (Example 6.2: six automorphisms preserve simple elements, two come from local gluings). What is missing is: after moves (ii)–(iv), the simple elements *and* the realizations of the two presentations can be matched by one isomorphism.

The following results on rank four are from an eighth report of OpenAI Codex (`../../reviews/ANS-278-codex-rank-four.md`, cited as [A8]). One instance of Anthropic Claude refereed the proofs, read the programs and repeated the finite part with its own programs (`../../reviews/ANS-278-referee-note.md`, cited as [R8]): no statement was found wrong; three additions are listed there. Not in Lean; no human has checked this.

**Theorem 9.30 (rank four; computer-assisted) [A8, Lemma 1, Proposition 2, Theorems 3, 7].** Let $(W,y)$ be reduced and sum-free of rank four, so $5\le|W|\le8$ and the classes of a realization have sizes $(5)$, $(4,2)$, $(3,3)$, $(3,2,2)$ or $(2,2,2,2)$.

1. Elements of rank at most two have one representative in $D$; an element of rank three has at most two, and if two, they are two families of shape $(3,2)$ or two of shape $(2,2,2)$ (the representatives of $[z]$ are the realizations of the pair formed by the content of $z$ and its sums, which has rank three; Theorem 9.27). The representatives of the top are the realizations.
2. The multiplicities of the values, the set of realizations and the list of pairs of equivalent families of rank three (as abstract multisets of colours; the *enriched type*) determine the map $D\to[W,y]$; two pairs with the same enriched type are related by a local gluing. The set of realizations alone is not enough: $(\lbrace11,12,12,13,30\rbrace,\lbrace78\rbrace)$ and $(\lbrace11,12,12,14,30\rbrace,\lbrace79\rbrace)$ have one realization each, with the same multiplicities, and 10 and 11 elements of rank three, because $11+13=12+12$. So in rank four one realization does not imply value-injectivity.
3. All enriched types can be enumerated without a bound on the values (proof: replace vectors by scalars with the same equalities and inequalities between sums of sub-multisets; impose the equalities of sums for all realizations and for all pairs of equivalent families of rank three; a generic integer point of the solution space, found by exact linear algebra, has exactly the original type). The program `rank4_enum.py` finds **8,144 enriched types**, 3,958 of them not value-injective. (The colours are ordered by their scalar values, and types that differ by a permutation of the colours are counted separately; the number up to such permutations was not computed. The classification below is not affected.)
4. **(Computer-assisted.)** These types form **163 isomorphism classes**, 40 value-injective and 123 not; no class contains types of both kinds; and any two not value-injective types in the same class are related by a local gluing. Hence **Conjecture 9.22 holds for single pairs of rank four, and for lists of members of positive rank of total rank four** (for value-injective pairs by [P5, Theorem 1.1]).

| $\lvert W\rvert$ | enriched types | not value-injective | classes | of them not value-injective |
|---|---|---|---|---|
| 5 | 40 | 24 | 15 | 8 |
| 6 | 727 | 391 | 83 | 56 |
| 7 | 3,837 | 2,213 | 64 | 51 |
| 8 | 3,540 | 1,330 | 13 | 8 |

(Value-injective classes can occur for several $|W|$, so the fourth column does not add up to 163.) The classes have 1, 2, 3, 4 realizations in 52, 73, 36, 2 cases; a class with four realizations and classes with realizations of both shapes $(4,2)$ and $(3,3)$ occur (17 classes).

*What is proved by hand and what by computation.* Items 1–3 and the reduction of item 4 to a finite statement are hand proofs. The finite statement was computed by [A8] (`rank4_classify.py`, `rank4_audit.py`: 9,852 isomorphism tests; a forest of 7,968 local gluings, each checked against Definition 1.2) and again by the referee with its own programs on the 8,144 pairs $(W,y)$ of [A8] (163 classes, 123 not value-injective, 3,835 local gluings found and verified, each such class connected). The list of 8,144 types was at first the output of one program, which the referee read but did not rewrite. It was then enumerated again (version 19) by an instance of Anthropic Claude that checked the completeness proof and wrote its own programs without reading `rank4_enum.py` (`../../reviews/ANS-282-reenumeration-note.md`, cited as [R12]): the same 8,144 types as a set, 3,958 not value-injective, and the same 163 classes, 123 not value-injective. The two programs follow the same outline, the one the proof prescribes, and differ in the implementation of every step. The connectedness of the classes by local gluings was not recomputed in [R12]. Hand proofs exist for the comparisons in which one side has five blocks ([P5, Theorem 2.14] and Theorem 4.1; there are fifteen five-block types), for both sides of shape $(2,2,2,2)$ (Theorem 9.9), and when all classes have at most three elements and every triple has three different values (Theorem 9.18) [A8, 3.7]. The remaining cases (shape $(4,2)$, mixed $(4,2)/(3,3)$, triples with repeated values, comparisons across shapes) rest on the computation.

**Proposition 9.31 (no replacement at a pair that is not value-injective, in rank at most four) [A8, Proposition 4].** If $(W,y)$ is sum-free of rank at most four and some group $u^kv^\varepsilon$, $k\in\lbrace3,4\rbrace$, satisfies (C1) and (C2), then $(W,y)$ is value-injective. (Equivalent families contain the same groups of type $G$ by (C2); after cancelling them the rest has rank at most $r-k+1\le2$, and item 1 of Theorem 9.27 applies.)

**Proposition 9.32 (in rank four everything is a local gluing) [A8, Lemma 5, Corollary 6].** A splitting by Proposition 2.6 is related by a local gluing to the pair obtained by putting the factors into disjoint sets of coordinates. Consequently, for reduced sum-free pairs of rank four that are not value-injective, $(W,y)\sim(W',y')$ if and only if there is a local gluing between them; in particular $|W|$ is constant on such a class. (Moves (ii) are excluded by Proposition 9.31 and Theorem 9.25, move (iv) does not apply.)

Rank five was not attempted: there an element of rank four can have several representatives, and the argument of Proposition 9.31 no longer applies.

The following is from a ninth report of OpenAI Codex (`../../reviews/ANS-279-codex-rank-five.md`, cited as [A9]), asked how far the method of Theorem 9.30 goes in rank five. The coordinating instance recomputed the examples; one instance of Anthropic Claude, asked to break the proof, refereed it and recomputed the examples with its own programs (`../../reviews/ANS-279-referee-note.md`, cited as [R9]): correct. Hand proofs; not in Lean; no human has checked them.

For bounded posets $S$, $T$ let $H(S,T)$ be their disjoint union with the two bottoms identified and the two tops identified. Let $C_3$ be the chain with three elements, $B_j$ the Boolean lattice of rank $j$, $X=C_3\times B_3$ and $Y=B_5$.

**Theorem 9.33 (Conjecture 9.22 is false in rank five) [A9, Sections 2, 3.1].** The following seven pairs are reduced and sum-free of rank five, and each has exactly the two realizations shown.

| | $W$ | $y$ | realizations | $\lvert M\rvert$ |
|---|---|---|---|---|
| $A_9$ | $1^2,3^2,4,7^2,9^2$ | $6,10^2,18$ | $\lbrace114,\ 37,\ 37,\ 99\rbrace$, $\lbrace19,\ 19,\ 33,\ 477\rbrace$ | 10 |
| $A_{10}$ | $1,3^2,5,7^2,9^2,13^2$ | $6,14,16^2,18$ | $\lbrace1{\cdot}5,\ 3{\cdot}13,\ 3{\cdot}13,\ 77,\ 99\rbrace$, $\lbrace1{\cdot}13,\ 33,\ 5{\cdot}13,\ 79,\ 79\rbrace$ | 8 |
| $B_{9a}$ | $1^2,3^2,4,7,8^2,10$ | $6,11^2,17$ | $\lbrace114,\ 38,\ 38,\ 7{\cdot}10\rbrace$, $\lbrace188,\ 1{\cdot}10,\ 33,\ 47\rbrace$ | 11 |
| $B_{9b}$ | $2,3,4^2,6^3,7^2$ | $8,9,10,18$ | $\lbrace26,\ 36,\ 46,\ 477\rbrace$, $\lbrace27,\ 37,\ 44,\ 666\rbrace$ | 11 |
| $B_{10}$ | $1,3^2,5^2,7^2,9^2,11$ | $6,8,14^2,18$ | $\lbrace15,\ 35,\ 3{\cdot}11,\ 77,\ 99\rbrace$, $\lbrace17,\ 33,\ 59,\ 59,\ 7{\cdot}11\rbrace$ | 9 |
| $C_9$ | $1,2,3^2,5,7^2,8^2$ | $6,9,10,19$ | $\lbrace15,\ 27,\ 37,\ 388\rbrace$, $\lbrace18,\ 28,\ 33,\ 577\rbrace$ | 12 |
| $C_{10}$ | $1,3^2,5^2,7^2,9^2,11$ | $6,8,12,16,18$ | $\lbrace15,\ 35,\ 39,\ 79,\ 7{\cdot}11\rbrace$, $\lbrace17,\ 33,\ 57,\ 5{\cdot}11,\ 99\rbrace$ | 10 |

(Classes are written as words in the values, with a dot where a value has two digits.) Then

```math
[A_9]\cong[A_{10}]\cong H(X,X),\qquad [B_{9a}]\cong[B_{9b}]\cong[B_{10}]\cong H(X,Y),\qquad [C_9]\cong[C_{10}]\cong H(Y,Y)
```
(46, 54 and 62 elements), also the diagrams $\mathcal Q$ of Theorem 9.25 are isomorphic within each of the three classes, but **no two of the seven pairs are related by $\sim$**. In particular $B_{9a}$ and $B_{9b}$ have the same number of blocks, values at most 10, the same $|M|$ and isomorphic intervals, and are not equivalent. Rank five is the smallest possible (Theorems 9.27, 9.30).

*Proof.* *The intervals.* In each pair the two realizations have no group in common (their sets of groups are disjoint), and one checks that two different equivalent families are the two realizations: equivalent families have the same content and the same multiset of sums (Lemma 2.5), only sums occurring below both realizations can be used, and comparing the contents leaves only the empty family and the full realizations (for $A_9$: the common sums are 6, 10, 18 with multiplicities $a,b,c$, and the values 4 and 1 give $a=c$, $b=2a$; similarly for the others; for the three pairs with ten blocks all classes are pairs and two equivalent families have a common complement to realizations, which must be empty). So $D$ is the union of the two posets of families below $R_1$ and below $R_2$ with only the bottoms in common, and $[W,y]$ identifies in addition the two tops. Below a realization the poset of families is the product over its different classes: $B_2$ for a triple $aab$, $C_3$ for a triple $aaa$ and for a pair occurring twice, $B_1$ for another pair. This gives $X$ or $Y$ as stated.

*The moves.* Let $P$ be one of the seven pairs and consider a list consisting of $P$ alone. A replacement (ii) needs a class common to all realizations (C1); the inverse of a replacement needs the classes $u^2$ and $u^{k-1}v^\varepsilon$ in all realizations (C3); there is no common class. A splitting (iii) would make the interval a product of two bounded posets of positive rank, whose proper part is connected (if $a$ is neither bottom nor top of $S$: $(0,1)\le(a,1)\ge(a,0)\le(1,0)$), whereas the proper part of $H(S,T)$ is not; the inverse of a splitting needs two members. Move (iv) needs a value-injective member. A local gluing preserves all the properties used (the realizations and their common classes by (b), equivalence of families by (c), the isomorphism type). So every list equivalent to $P$ consists of one pair related to $P$ by a local gluing. A local gluing is a bijection of the sets of groups that preserves sizes and inclusions; this excludes pairs with different $|M|$, and $B_{9a}$, $B_{9b}$ because the two triples of $B_{9a}$ ($114$, $188$) contain two different pairs each, while $666$ in $B_{9b}$ contains one. $\square$

So the interval $[W,y]$ does not remember how the factors of a branch are made of groups: $B_2$ comes from a triple $aab$ or from two different pairs, $C_3$ from $aaa$ or from a repeated pair. For value-injective pairs this is what the normal form (move (iv)) takes care of; here the two branches are value-injective separately, but the pair is not.

**Proposition 9.34 (Proposition 9.31 is sharp) [A9, 3.4, 3.5].** Let $(W,y)$ be reduced and sum-free and let $G=u^kv^\varepsilon$, $k\in\lbrace3,4\rbrace$, satisfy (C1) and (C2). Then $(W,y)$ is value-injective if and only if $(W-G,\ y-\lbrace\sigma(G)\rbrace)$ is. Hence a pair that is not value-injective with such a group has rank at least $k+\varepsilon+2$, and this is attained: for $W=\lbrace1^k,10^\varepsilon,100,101^3,102\rbrace$, $y=\lbrace k+10\varepsilon,202,303\rbrace$ the group $1^k10^\varepsilon$ is separated and there are two realizations. In rank five, $P=(\lbrace1^3,4,5^3,6\rbrace,\lbrace3,10,15\rbrace)$ (realizations $\lbrace111,456,55\rbrace$, $\lbrace111,46,555\rbrace$) is not value-injective, $1^3$ is separated, and the replacement $Q=(\lbrace1^4,4,5^3,6\rbrace,\lbrace2,2,10,15\rbrace)$ has $|M|=7$ against $|M|=8$ for $P$ (33 elements each). So $P\sim Q$ without a local gluing: Proposition 9.32 does not extend to rank five.

**Question 9.35.** Which moves must be added to Conjecture 9.22? A candidate suggested by Theorem 9.33 [R9]: when the realizations of a pair have no class in common and the poset of families below each realization is value-injective, allow to replace each branch by a normal form. (Added in version 17: as it stands this candidate is false, Example 9.38; a correct move of this kind is Theorem 9.37, and the general question is Conjecture 9.39.) (Added in version 22: the moves (i)–(iv) together with (B′) of Definition 9.55 do not suffice in rank six, Proposition 9.58 and Remark 9.59.) More generally: are two reduced sum-free intervals isomorphic exactly when the pairs are related by the moves (ii)–(iv) and isomorphisms of the diagrams $\mathcal Q$ of Theorem 9.25? In Theorem 9.33 the diagrams are isomorphic; in Example 9.20 the three pairs are related by replacements. We have not tested this beyond the examples of this paper. [A9] also reports a census in rank five (complete for 6, 7 and 10 blocks, with 6,661, 32,228 and 222,331 enriched types, and for 8 and 9 blocks only with values 1 to 10) in which exactly the three classes of Theorem 9.33 are not connected by the moves of Conjecture 9.22; that census was not refereed and not recomputed. (Version 25: Theorem 9.84 answers affirmatively the more general equivalence allowing arbitrary diagram isomorphisms. Finding sufficient local moves remains open.)

The following is from a tenth report of OpenAI Codex (`../../reviews/ANS-280-codex-question-9-35.md`, cited as [A10]) on Question 9.35. One instance of Anthropic Claude, asked to break the proofs, refereed them and compared intervals and diagrams with its own programs (`../../reviews/ANS-280-referee-note.md`, cited as [R10]): correct, with one small gap in a statement not used here. Hand proofs; not in Lean; no human has checked them.

For a realization $R$ let $\mathcal F(R)$ be the poset of families $f\preceq R$ (the *branch* of $R$). Call a reduced sum-free pair *isolated at its branches* if (1) different realizations have no group in common, that is, $\mathcal F(R)\cap\mathcal F(S)=\lbrace\varnothing\rbrace$ for $R\ne S$, and (2) two different equivalent families are always two realizations.

**Proposition 9.36 (assembling branches) [A10, 3.2, 3.5].** Let $(W,y)$ be isolated at its branches. Then $D$ is the union of the branches with only the bottoms in common, and $[W,y]$ is obtained from $D$ by identifying all the tops; so a bijection between the realizations of two such pairs together with isomorphisms of the corresponding branches gives an isomorphism of the diagrams $\mathcal Q$ (Theorem 9.25), hence of the intervals. Conversely, if the rank is at least three, the proper part of each branch is connected, the branches are recovered from the interval as the components of its proper part, and so two pairs isolated at their branches with isomorphic intervals have isomorphic diagrams.

**Theorem 9.37 (a branch move) [A10, 3.3–3.5].** Call a realization *elementary* if its classes are pairs (possibly repeated) and triples of the forms $aaa$ and $aab$ ($a\ne b$) that are not repeated, and the sets of groups below different classes are disjoint. Let its *signature* be the multiset consisting of $h+1$ for every pair occurring exactly $h$ times, of $3$ for every triple $aaa$ and of $2,2$ for every triple $aab$. Then $\mathcal F(R)$ is the product of chains with these numbers of elements. Consequently two pairs that are isolated at their branches, with elementary realizations and the same multiset of signatures, have isomorphic diagrams $\mathcal Q$ and isomorphic intervals (*move (B)*); and in rank at least three two pairs of this kind have isomorphic intervals if and only if their multisets of signatures agree. In Theorem 9.33 the signatures are $(2,2,2,3)$ for a branch $X$ and $(2,2,2,2,2)$ for a branch $Y$, and move (B) connects $A_9$ with $A_{10}$, $B_{9a}$ with $B_{9b}$ and $B_{10}$, and $C_9$ with $C_{10}$.

So a triple $aab$ may be exchanged for two different pairs, and a triple $aaa$ for a pair taken twice, when both pairs of the exchange are isolated at their branches. The move is defined by comparing two given pairs; it does not produce the second pair from the first.

**Example 9.38 (branches alone are not enough; an automorphism that does not lift) [A10, 2.2, 3.8].** (a) $E=(\lbrace1,1,3,3,5\rbrace,\lbrace6,7\rbrace)$ (Example 9.7; realizations $\lbrace115,33\rbrace$, $\lbrace133,15\rbrace$) and $F=(\lbrace3,4,5,6,7,8\rbrace,\lbrace9,11,13\rbrace)$ (realizations $\lbrace36,47,58\rbrace$, $\lbrace38,45,67\rbrace$) both have two realizations without a common class, both branches are $B_3$, and evaluation is injective on each branch; but $[E]$ has 11 elements and $[F]$ has 14. In $E$ the two branches have the four families below $\lbrace15,33\rbrace$ in common; $F$ is isolated at its branches. So a move that changes branches must control their intersections, and the candidate named in Question 9.35 in version 16 was wrong as stated. (b) For $(\lbrace1,3,3,3,5\rbrace,\lbrace6,9\rbrace)$ (type D of Theorem 9.13; branches with 6 and 10 elements) the exchange of the atoms $\langle1,3\rangle$ and $\langle1,5\rangle$ extends to an automorphism of the interval which does not come from an automorphism of the diagram $\mathcal Q$ (the interval has 6 automorphisms, the diagram 2). So in Conjecture 9.39 one cannot ask that every isomorphism of intervals lifts.

**Conjecture 9.39 (now Theorem 9.84: the interval determines the diagram; true in every rank, computer-assisted, not in Lean) [A10, 3.1].** If $(W,y)$ and $(W',y')$ are reduced and sum-free and $[W,y]\cong[W',y']$, then the diagrams $\mathcal Q(W,y)$ and $\mathcal Q(W',y')$ of Theorem 9.25 are isomorphic: there are order isomorphisms $\alpha\colon D\to D'$ and $\beta\colon[W,y]\to[W',y']$ with $\beta[z]=[\alpha z]$.

This was open until version 25. The converse is trivial. Since the moves (i)–(iv) preserve $\mathcal Q$ (Theorem 9.25), this is what remains of Conjecture 9.22 when one asks for the invariant instead of the moves; for value-injective pairs it says nothing ($\mathcal Q$ is the identity of the interval), and the classification of those is [P5]. Before version 25 the following was known:

- It holds in rank at most four (Theorems 9.27, 9.30 and 9.25; computer-assisted in rank four), for the pairs of Example 9.20 (related by replacements) and for pairs isolated at their branches in rank at least three (Proposition 9.36).
- No counterexample was found. Three programs compared intervals in exhaustive bounded ranges: [R10] by an isomorphism test of the diagrams, for rank five and values 1 to 7 (122,631 pairs in 1,445 isomorphism classes of intervals, each with one class of diagrams; 17,788 pairs not value-injective, 2,692 with at least three realizations); the coordinating instance for rank five and values 1 to 6 by the number of realizations, $|D|$ and the sizes of the fibres of each rank (33,423 pairs, 802 classes; `q_invariant.py`); and [A10], not recomputed, on its catalogue of rank five (360,714 enriched types in 6,615 classes; complete for 6, 7 and 10 blocks, values 1 to 10 for 8 and 9 blocks) and for rank six with values 1 to 7 (563,811 pairs in 12,905 classes, up to 13 realizations).
- For a given finite poset it is decidable which diagrams occur (by the bound of Theorem 9.26) [A10, 3.7]; the referee notes that one must check that the bounded representative is again reduced and sum-free, which is so because these are conditions of the form $\sigma(g)\ne w$.
- [A10] reports that in its catalogue of rank five the moves (i)–(iv) together with (B) connect every isomorphism class (6,619 components for (i)–(iv), 6,615 with the four applications of (B) in Theorem 9.37). Not recomputed. Whether (i)–(iv) and a move of the kind of (B) suffice in general is not known; Example 9.38 (a) shows what a general branch move has to take into account.

The following partial results on Conjecture 9.39 are from an eleventh report of OpenAI Codex (`../../reviews/ANS-281-codex-conjecture-9-39.md`, cited as [A11]), which found neither a proof nor a counterexample. One instance of Anthropic Claude, asked to break the proofs, refereed them and recomputed the tables with its own programs (`../../reviews/ANS-281-referee-note.md`, cited as [R11]): correct, one gap of wording. Hand proofs unless "computer-assisted" is said; not in Lean; no human has checked them. Write $q\colon D\to[W,y]$ for the map of the diagram; a *lift* of an isomorphism $\beta$ of intervals is an isomorphism $\alpha$ of the posets $D$ with $q'\alpha=\beta q$.

**Proposition 9.40 (lower intervals) [A11, Lemma 1, Corollaries 2, 3].** Let $(W,y)$ be sum-free and $x\in[W,y]$. Removing from $W$ and from $x$ the entries of $x$ that are values of $W$ gives a reduced sum-free pair $(C,s)$ of rank $\mathrm{rk}(x)$ whose diagram is the part of $\mathcal Q(W,y)$ over $[W,x]$; its realizations are the representatives of $x$. Hence, if Conjecture 9.39 holds up to rank $k$, every isomorphism of sum-free intervals preserves the numbers of representatives of the elements of rank at most $k$. In particular (computer-assisted, by Theorem 9.30) an isomorphism of reduced sum-free intervals of rank five preserves the number of representatives of every element except possibly the top; so a counterexample to Conjecture 9.39 in rank five can differ only in what lies over the top. (By Theorem 9.84 the hypothesis is satisfied for every $k$; see Corollary 9.85 (3).)

**Theorem 9.41 (lifts are unique and glue) [A11, Lemma 4, Theorems 5, 6].** (1) In a sum-free pair a family $f$ is determined by its value $[f]$ and its set of lower covers in $D$ (for families with at least two groups this is Theorem 3.3 applied to the interval in which the values of $W$ are replaced by different unit vectors). (2) Therefore an isomorphism of intervals has at most one lift to the diagrams. (3) An isomorphism has a lift over the proper part of the interval if and only if its restriction to the lower interval of every coatom has a lift; and this lift $\alpha^-$ extends to the whole diagram if and only if it maps the sets of lower covers of the realizations onto the sets of lower covers of the realizations. When all proper fibres are singletons on both sides, this says: $\beta$ lifts if and only if it maps the collection of the ideals $q(\mathcal F(R)\setminus\lbrace R\rbrace)$ onto the corresponding collection.

**Theorem 9.42 (flag sources) [A11, Theorem 8, Corollary 9].** Let two reduced sum-free pairs of rank $r\ge3$ have only singleton proper fibres, and let on both sides $D$ be the poset of faces of a pure flag simplicial complex (a family is the set of the atoms below it, and every set of atoms that are pairwise below a common family of rank two is a face). Then every isomorphism of the intervals lifts; so within this class the interval determines the diagram and the number of realizations. This contains Example 9.38 (a) and, for every $r\ge3$ and $0\le k<r$, the pairs whose $D$ consists of two copies of $B_r$ with a common ideal $B_k$; their intervals have $2^{r+1}-2^k-1$ elements.

**Proposition 9.43 (which isomorphisms lift, in rank at most four; computer-assisted) [A11, 3.5, 3.6].** Among the 1, 3, 15 and 163 classes of ranks 1 to 4, all automorphisms of the interval lift to the diagram except in six classes: $\Delta=(\lbrace1,3^3,5\rbrace,\lbrace6,9\rbrace)$ of rank three (Example 9.38 (b)) and, in rank four,

| | $W$ | $y$ | $\rho$ | $\lvert\mathrm{Aut}\rvert$ of the interval | of the diagram |
|---|---|---|---|---|---|
| $\Delta$ | $1,3^3,5$ | $6,9$ | 2 | 6 | 2 |
| $C_1$ | $1^3,3^3,5$ | $2,6,9$ | 2 | 6 | 2 |
| $C_2$ | $1,2,5^3,8,12$ | $10,13,15$ | 3 | 4 | 2 |
| $C_3$ | $1^2,3^3,5,7$ | $6,8,9$ | 3 | 2 | 1 |
| $C_4$ | $1^2,3^4,5$ | $4,6,9$ | 2 | 2 | 1 |
| $C_5$ | $1,3^5,5$ | $6,6,9$ | 2 | 6 | 2 |

In $\Delta$ the smaller branch has two atoms, one below one coatom of the branch and one below two; call the first the *mark* of $\Delta$. An isomorphism of reduced sum-free intervals of rank at most four lifts if and only if it preserves the marks of all elements of rank three whose lower interval is of type $\Delta$; and an isomorphism of intervals of rank five lifts over the proper part if and only if it preserves these marks. If a reduced sum-free interval of rank five has a presentation with $|y|=1$, every isomorphism to another reduced sum-free interval lifts (so Conjecture 9.39 holds for such intervals).

**Remark 9.44 (what does not decide the question) [A11, 2.1, 2.3, 2.5; R11].** (a) The automorphism of $\Delta$ that does not lift preserves all simple elements; so preserving simple elements is not enough for a lift (compare Remark 9.29). (b) The number of realizations is not determined by the Möbius number of the interval or by the homotopy type of its proper part: $\Delta$ ($\rho=2$) and $(\lbrace1^2,10^2,100\rbrace,\lbrace11,111\rbrace)$ ($\rho=1$, value-injective) both have Möbius number $-2$ and a proper part homotopy equivalent to a wedge of two circles. (c) As abstract posets with a map, the faces of the boundary of a simplex with $r+1$ vertices, and the same with one facet removed, have the same quotient when all facets are identified, with $r+1$ and $r$ maximal elements over the top; so the hypotheses "Boolean branches, singleton proper fibres" do not suffice without the arithmetic. The referee gives a sketch (in [R11]; checked by nobody else) that neither diagram comes from a reduced sum-free pair when $r\ge5$.

So the question that remained, answered by Theorem 9.84, is: for an interval, are the collections of marks and of branch ideals that come from presentations all in one orbit of the automorphism group?

The results up to Remark 9.48 are from version 20. They were found by instances of Anthropic Claude and checked by OpenAI Codex, a different model family, in two separate reports (`../../reviews/ANS-322-codex-rank-five-diagram.md`, cited as [R12], and `../../reviews/ANS-323-codex-lifting-theorem.md`, cited as [R13]). Not in Lean; no human has checked them.

**Theorem 9.45 (rank five; computer-assisted).** Conjecture 9.39 holds in rank five. More precisely, call *type* of a reduced sum-free pair the multiplicities of the different values of $W$, the set of realizations and the set of all fibres of $D\to[W,y]$ with at least two elements, up to renaming the values. In rank five there are exactly 15,926 types (1,216, 2,499, 3,968, 5,913, 2,330 for $|W|=6,\ldots,10$), with no bound on the values; they give 8,231 isomorphism classes of intervals and 8,231 isomorphism classes of diagrams.

*Method.* The type determines the diagram, and the numerical order of the values does not matter. So the enumeration runs over spaces $V$ of linear relations between the values for which $V^\perp$ contains a positive vector, no two values coincide and the generic pair is sum-free; relations are added that force a further realization or a further coincidence in a fibre. All arithmetic is exact. Completeness is proved in `../../scripts/general-intervals/rank5_diagram/PROOF.md`. Ignoring the order is what makes the cases $|W|=8,9$, left open in [A9], feasible. Then the diagrams of all types with isomorphic intervals are compared by explicit isomorphisms.

*Checks.* For $|W|=6,7,10$ the set of types equals that of the catalogue of [A9] after forgetting the order of the values; for $|W|=8,9$ it contains all types of [A9] with values at most 10. The same program gives the 15 and 163 classes of ranks three and four (Theorems 9.27, 9.30). [R12] repeated the enumeration with run-time checks, rebuilt the set of types from it with independent programs, and repeated the comparison of the diagrams. Its own enumeration, made before it saw our numbers, agrees completely in ranks three and four, but was stopped by its time limit in rank five after 6,803 types, all of them in the list; so there is no complete second enumeration of rank five that is independent of our program for $|W|=8,9$. $\square$

**Theorem 9.46 (isomorphisms that come from local gluings; every rank).** Let $\beta\colon[W,y]\to[W',y']$ be an isomorphism of reduced sum-free intervals. The following are equivalent.
- (i) $\beta$ and $\beta^{-1}$ map simple elements to simple elements, and $\beta$ preserves the marks (Proposition 9.43) of all elements of rank three whose lower interval is of type $\Delta$.
- (ii) $\beta$ is induced by a local gluing.

In particular an isomorphism with (i) lifts to the diagrams.

*Proof.* A complete proof is given in [R13, Sections 2–5]; it uses Theorem 4.1, Proposition 9.40, Theorem 9.41, Proposition 9.43 and, from [P5], Lemma 3.2, Proposition 3.7 and Lemma 6.11, so it depends on the computations behind Theorem 4.1 and Proposition 9.43, but not on Theorem 9.45. The outline is as follows. (ii) implies (i) because marks are defined by the diagram. For the converse use induction on the rank $r$; for $r\le4$ this is Proposition 9.43. Let $r\ge5$. By induction and Theorem 9.41 (3), $\beta$ lifts over the proper part, and the lift acts on families member by member, by a bijection $\psi\colon M\to M'$. If $y$ has one entry, the lift extends. Otherwise let $R$ be a realization and $F=\psi(R)$; the lower covers of $F$ are the images of those of $R$, so they lie in $D'$, and one has to show that $F$ is a realization. The families $F$ of rank $r\ge5$ with at least two classes, all lower covers in $D'$, and $F\notin D'$ can be classified: they have one of ten forms ([R13, Section 3]), for example $(c^3)^k$, or $(c^3)^i(cx)^l$ with one $c$ of the content missing in $W'$. Each form is excluded for $F=\psi(R)$, by counting unmerged entries or by comparing the realizations of the two sides. The marks are used in the restriction to lower intervals; they matter for the form $(c^3)^i(cx)^l$ with $x+e=2c$, which is the phenomenon of $\Delta$. $\square$

**Corollary 9.47.** Suppose that no group in $M$ or $M'$ has one of the shapes $aab$, $aaa$, $aaaa$, $aaab$, $aaaab$ ($a\ne b$); this holds, for example, if the entries of $W$ are pairwise different and so are those of $W'$. Then every isomorphism $[W,y]\to[W',y']$ is induced by a local gluing. So within this class, in every rank, two intervals are isomorphic if and only if there is a local gluing between the pairs, and Conjecture 9.39 holds.

*Proof.* By Theorem 4.1 only elements $\langle g\rangle$ with $g$ of one of the five shapes can be mapped to a non-simple element, so $\beta$ and $\beta^{-1}$ preserve simple elements. A lower interval of type $\Delta$ would give a group $aaa$ (Theorems 9.13 and 9.27), so there are no marks. Apply Theorem 9.46. $\square$

**Remark 9.48 (what is left).** For Conjecture 9.39 in every rank it would be enough to show: (S) an isomorphism that preserves marks lifts to the diagrams also when it does not preserve simple elements; and (A) if two intervals are isomorphic, some isomorphism between them preserves marks. In our computations in ranks three to five (about 660,000 isomorphisms; for types with more than 300 automorphisms only 300 were tested) an isomorphism lifted exactly when it preserved the marks; these larger counts were not repeated by the referee, which tested 290 isomorphisms in ranks three to six. (Statement (S) is Theorem 9.49. Statement (A) is proved in version 25: Theorems 9.67 and 9.83.)

The following results are from version 21. Theorem 9.49 was found by instances of Anthropic Claude and refereed twice by OpenAI Codex (`../../reviews/ANS-326-codex-referee-S.md`, `../../reviews/ANS-328-codex-confirm-S.md`); Theorems 9.51 and 9.52 were found by OpenAI Codex (`../../reviews/ANS-325-codex-align-marks.md`, cited as [A12]) and refereed by Claude (`../../reviews/ANS-325-referee-note.md`). Not in Lean; no human has checked them.

**Theorem 9.49 (statement (S) of Remark 9.48; every rank).** An isomorphism of reduced sum-free intervals lifts to the diagrams if and only if it preserves the marks of all elements of rank three whose lower interval is of type $\Delta$.

*Proof.* A diagram isomorphism preserves marks, because they are defined by the diagram. The converse is proved in [`lifting.md`](lifting.md). In outline: by induction, Proposition 9.40 and Theorem 9.41, the isomorphism lifts over the proper part, and rank at most four is Proposition 9.43. Let $r\ge5$ and let $R$ be a realization with at least two classes. One needs a family $z$ whose lower covers are the images of those of $R$. The members of the normal form of $R$ (paper [P5]) can be divided into two parts such that the lift is additive over the two parts, and this gives $z$; then $z$ is a realization, because the other families with all lower covers in $D'$ are classified in [R13, Section 3] and each kind is excluded. The proof uses four finite statements about explicit families, checked by a program without any catalogue of intervals (`../../scripts/general-intervals/lifting/finite_checks.py`), and it depends on Theorem 4.1 and Proposition 9.43, which are computer-assisted. $\square$

**Corollary 9.50.** (a) Conjecture 9.39 is equivalent to statement (A) of Remark 9.48: if two reduced sum-free intervals are isomorphic, some isomorphism between them preserves the marks. (b) If $[W,y]$ has no lower interval of type $\Delta$, every isomorphism from it to a reduced sum-free interval lifts to the diagrams. So Conjecture 9.39 holds for these intervals, in every rank.

*Proof.* (a) If the diagrams are isomorphic, the isomorphism of the intervals that belongs to a diagram isomorphism preserves the marks; the converse is Theorem 9.49. (b) There are no marks. $\square$

**Theorem 9.51 (marks that cannot move) [A12, Sections 2, 3].** Let $t$ be an element of rank three of $[W,y]$ with lower interval of type $\Delta$, in the notation $W_0=c^3xe$, $y_0=\lbrace2c,3c\rbrace$, $x+e=2c$, with mark $\langle xe\rangle$. Each of the following conditions implies that every isomorphism from $[W,y]$ to a reduced sum-free interval preserves the mark of $t$.
- (a) $c^2xe\in M$. Equivalently, there is an element $s$ with $[\hat0,s]\cong V_{(2,1,1)}$ that lies above the same atoms as $t$; the mark is then the only atom below exactly two coatoms of $[\hat0,s]$.
- (b) (Computer-assisted.) There is an element $z>t$ of rank four such that every automorphism of $[\hat0,z]$ lifts to the diagram, that is, $[\hat0,z]$ is not one of the five exceptional classes of rank four in Proposition 9.43.

*Proof.* (a) By Theorem 9.27 and Proposition 9.40, $s=\langle d^2uv\rangle$ with different $d,u,v$. The atoms below $t$ are the pairs $cc,cx,ce,xe$ and those below $s$ are $dd,du,dv,uv$. Each set has one pair with equal entries, so $d=c$, and one other pair without $c$, so $\lbrace u,v\rbrace=\lbrace x,e\rbrace$. The coatoms of $[\hat0,s]$ are $\langle c^2x\rangle,\langle c^2e\rangle,\langle cxe\rangle,[\lbrace cc,xe\rbrace],[\lbrace cx,ce\rbrace]$; the atoms $cc,cx,ce$ lie below three of them and $xe$ below two. This description uses only the poset. (b) Let $\beta$ be an isomorphism. The intervals $[\hat0,z]$ and $[\hat0,\beta z]$ are not value-injective, so by Theorem 9.30 and Proposition 9.32 there is a local gluing between their pairs. It induces an isomorphism $\kappa$ that lifts. The automorphism $\kappa^{-1}\beta$ of $[\hat0,z]$ lifts by hypothesis, so $\beta$ lifts on $[\hat0,z]$ and preserves the mark. $\square$

**Theorem 9.52 (movable marks that can be aligned) [A12, Section 4].** Let $F_k=[\lbrace1,3^{2k+3},5\rbrace,\lbrace6^{k+1},9\rbrace]$, and let $P\cong F_{k_1}\times\cdots\times F_{k_s}\times Q$, where $Q$ has no lower interval of type $\Delta$. Then any two presentations of $P$ as a reduced sum-free interval have isomorphic diagrams.

*Proof.* $F_k$ has $6k+11$ elements and exactly one element with lower interval of type $\Delta$, and the group $S_3$ acts on $F_k$ by automorphisms that fix this element and permute the three atoms below it that can be a mark (complete lists of elements and covers in [A12, 4.1, 4.2]). $\Delta$ is directly indecomposable, so the elements of type $\Delta$ of $P$ are the $s$ copies in the factors. In every presentation, the mark of such an element is one of its three atoms; so an isomorphism between two presentations can be corrected in each factor separately until it preserves all marks. Apply Theorem 9.49. $\square$

**Remark 9.53 (what is left).** By Corollary 9.50 and Theorem 9.51, only elements $t$ of type $\Delta$ with $c^2xe\notin M$ all of whose upper elements of rank four are in the five exceptional classes matter for Conjecture 9.39. The absence of the group $c^2xe$ alone does not make a mark movable: in $[\lbrace1,3^4,5\rbrace,\lbrace9,9\rbrace]$ (14 elements) $c^2xe\notin M$, and all automorphisms fix the mark; here Theorem 9.51(b) applies [A12, Section 6]. We have no proof and no counterexample for the alignment of the remaining marks. (Version 25: the marks can always be aligned, Theorem 9.84.)

The following results are from version 22. Theorem 9.54 was found by an instance of Anthropic Claude and refereed twice by OpenAI Codex (`../../reviews/ANS-327-codex-rank-six.md`, cited as [R14], and `../../reviews/ANS-331-codex-confirm-rank-six.md`). The results 9.55–9.59 on moves were found by another instance of Claude and refereed by Codex (`../../reviews/ANS-329-codex-move-Bprime.md`, `../../reviews/ANS-330-codex-connectivity.md`); details, proofs and the labels "refereed" and "not refereed" for each statement are in [`moves.md`](moves.md). Not in Lean; no human has checked them.

**Theorem 9.54 (rank six; computer-assisted).** Conjecture 9.39 holds in rank six. In rank six there are exactly 14,892,232 types (Theorem 9.45) of reduced sum-free pairs (2,395,702, 7,209,171, 2,921,606, 1,032,655, 1,079,318, 253,780 for $|W|=7,\ldots,12$), with no bound on the values; they give 13,602,917 isomorphism classes of intervals and 13,602,917 isomorphism classes of diagrams.

*Method.* The enumeration is that of Theorem 9.45, run in rank six (15,107,267 states, 57 strata by $|W|$ and the number of different values). Types with the same value of an isomorphism invariant of the interval are compared by complete search: there are 13,602,615 values, and the 322,303 values shared by at least two types (1,611,920 types) contain 322,605 classes of intervals, and in each of them the classes of intervals and of diagrams coincide. No assumption that hashes are free of collisions is used: state keys and realizations are compared exactly, and types with equal hashes are compared by their full canonical forms (142,148 such types, all equal). Completeness proof and programs: `../../scripts/general-intervals/rank6/` (`PROOF.md`; about 2 hours 45 minutes on three threads).

*Checks.* [R14] found no counterexample and no wrong count in a first version, but a missing hypothesis in the invariant of the completeness proof, a possible out-of-bounds read after a hash collision (which did not occur in the run) and other gaps. After the repairs everything was computed again; the two runs give the same set of types. The second report accepted the corrected proof, ran the 19 regression tests and the complete computation in rank five (15,926 types, 8,231 classes), recomputed 500 states from all 57 strata with its own program written from the definitions, and recounted every number above from the output files. It did not repeat the complete enumeration in rank six. The theorem rests on the correct execution of the programs, compiler and hardware.

**Definition 9.55 (move (B′); [`moves.md`](moves.md), 19.1, 19.2).** A *unit* of $(W,y)$ is a nonempty part $U$ of a realization such that every realization either contains $U$ and has no other class that overlaps a class of $U$, or has no class that overlaps a class of $U$; and such that equivalent families that are not realizations agree on $U$ or both meet $U$ in $\varnothing$ or $U$. Two pairs are related by (B′) if there are systems of units on both sides, order isomorphisms between the posets of families below corresponding units and a bijection $\psi$ of the remaining groups that preserves containment of sums, maps realizations to realizations and respects $\approx$ (conditions (a)–(c) of 19.2). Without units this is a local gluing; it contains move (B) of Theorem 9.37 and the exchange of value-injective factors (iv). Typical units are two pairs $\lbrace p,q\rbrace$ exchanged with one group $aab$, or $\lbrace p,p\rbrace$ with $aaa$.

**Theorem 9.56 (every rank; [`moves.md`](moves.md), 19.3, 19.5).** If two pairs are related by (B′), their diagrams are isomorphic, so their intervals are isomorphic by an isomorphism that preserves the marks. No group of an element of type $\Delta$ lies in a unit.

**Example 9.57 (rank seven; [`moves.md`](moves.md), 18.1, 18.2).** Let $A=(\lbrace1,2^2,3,5^4,6^2,8,9^2\rbrace,\lbrace4,7,10,12,15,18\rbrace)$ and $B=(\lbrace1,3,8^4,9^2,12,13^2,15\rbrace,\lbrace16,19,21,24,27\rbrace)$. The intervals are isomorphic (266 elements, 144 isomorphisms, all preserving the one mark). Starting from $A$ alone, no sequence of the moves (i)–(iv) of Conjecture 9.22 and (B) of Theorem 9.37 leads to $B$; a (B′) with two exchanges does, so the diagrams are isomorphic.

**Proposition 9.58 (rank six; [`moves.md`](moves.md), 20.3, 20.4).** Let $A_1=(\lbrace1,2^2,3^3,7,9,10^2,11\rbrace,\lbrace4,8,13,16,20\rbrace)$ and $B_1=(\lbrace1^3,4,6,7^2,11^2,17\rbrace,\lbrace10,15,18,23\rbrace)$. The intervals are isomorphic (117 elements; two programs written independently), and there is no element of type $\Delta$, so the diagrams are isomorphic by Corollary 9.50. But starting from $B_1$ alone, no sequence of the moves (i)–(iv) and (B′) leads to $A_1$. *Proof (outline).* Both pairs have two realizations without a common class, so only (i) and (B′) apply; they preserve the property of having a class with four entries that overlaps a class of the other realization, which $B_1$ has and $A_1$ does not.

**Remark 9.59 (connectivity in ranks five and six; computer-assisted, refereed as a method; [`moves.md`](moves.md), 20.5, 21–23).** Using the complete lists of types of Theorems 9.45 and 9.54: in rank five any two presentations of an interval are connected by the moves (i)–(iv) and (B′) (the three classes of Theorem 9.33 need (B′)); in rank six this fails for exactly 18 isomorphism classes of intervals, Proposition 9.58 being the smallest. None of the 18 has an element of type $\Delta$. The referee recomputed three of them independently. For each of them some isomorphism of the diagrams can be described by expanding groups $aab$, $aaa$, $aaab$ into families of two members ([`moves.md`](moves.md), 22, not refereed), but this is a condition on the whole diagram, not a local move. So, for Question 9.35: the moves (i)–(iv) and (B′) do not suffice in rank six, and we do not know a local move that does. Conjecture 9.39 is proved in every rank by Theorem 9.84 (version 25); in the searches of [`moves.md`](moves.md), 18 and 19 (incomplete lists in ranks seven and eight) no counterexample to statement (A) of Remark 9.48 was found.

The following results are from version 23. Proposition 9.60 was found independently by OpenAI Codex (`../../reviews/ANS-332-codex-unprotected-marks.md`, cited as [A13], with an exact symbolic certificate) and by an instance of Anthropic Claude (with a check of all 473 types of rank four); Theorem 9.61 was found by Claude and refereed by Codex (`../../reviews/ANS-333-codex-rank-seven.md`, cited as [R15]), which also accepted Proposition 9.60 as used there. Not in Lean; no human has checked them.

Call a $\Delta$ element $t$ *protected* if one of the conditions (a), (b) of Theorem 9.51 holds; both are properties of the interval, so isomorphisms map protected elements to protected elements.

**Proposition 9.60 (unprotected $\Delta$ elements; computer-assisted) [A13, 1.3–2.3].** Let $t$ be an element of type $\Delta$, in the notation of Theorem 9.51, and $W_0=W-c^3xe$. Then $t$ is unprotected if and only if (U1) $c^2xe\notin M$; (U2) no value of $W_0$ can be attached to a class of a representative of $t$ below $y$; (U3) the only pair of values of $W_0$ with sum $2c$ that can be merged alongside $t$ is $cc$. In that case $2c,3c\in y$, the pair $(W_0,y_0)$ with $y_0=y-\lbrace2c,3c\rbrace$ is reduced and sum-free, $[t,\hat1]\cong[W_0,y_0]$, and every cover of $t$ comes from merging two values of $W_0$, with lower interval $C_1,\ldots,C_5$ according to the sum of the two values (sum not in $\lbrace2c,c+x,c+e\rbrace$: $C_1$; sum $2c$: only $cc$, giving $C_5$; sum $c+x$ or $c+e$: $C_2$, $C_3$ or $C_4$). Consequently, if an interval of rank $r\ge4$ has an unprotected element of type $\Delta$, then $r+3\le|W|\le2r-1$.

*Proof.* Covers of $t$ add one merge to a representative of $t$; their lower intervals are reduced sum-free pairs of rank four (Proposition 9.40), and the classification of these (Theorem 9.30) gives the table; [A13] proves it for all values by an exact symbolic computation (18 feasible cases), and the Claude instance by inspecting the 20 of the 473 rank-four types that contain a $\Delta$ element. Attachments give lower intervals with six values, which are not among $C_1,\ldots,C_5$. The rest follows by merging: an attachment above $t$ would give an attachment cover of $t$. The bound on $|W|$ follows because $(W_0,y_0)$ is reduced of rank $r-3$. $\square$

In the complete lists of ranks five and six, 235 of 568 and 18,729 of 62,789 elements of type $\Delta$ are unprotected; the criterion agrees with the definition in every case.

**Theorem 9.61 (rank seven; computer-assisted).** Conjecture 9.39 holds in rank seven.

*Proof.* By Corollary 9.50 and Theorems 9.49 and 9.51, a counterexample in rank seven consists of two pairs both of which have an unprotected element of type $\Delta$. By Proposition 9.60, such a pair has $10\le|W|\le13$, $W=c^3xe\uplus W_0$ with $x+e=2c$ and $y=\lbrace2c,3c\rbrace\uplus y_0$. The enumeration of Theorem 9.54, started from the relation $x+e=2c$ and the families $\lbrace cc,cxe\rbrace$ together with a partition of $W_0$, and pruned at states without an element of type $\Delta$ satisfying (U1)–(U3), lists every type of rank seven with an unprotected element of type $\Delta$ (completeness proof in `../../scripts/general-intervals/rank7/PROOF.md`; pruning is not monotone in general, but a state on the path to a fixed target, carrying a fixed unprotected element, is never pruned). There are 6,747,768 such types (26,114, 755,133, 2,913,347, 3,053,174 for $|W|=10,\ldots,13$; 6,986,212 states, about 4 hours on three threads). Among them the 821,612 values of an isomorphism invariant of the interval that are shared by at least two types (3,556,115 types) contain 821,623 classes of intervals and as many classes of diagrams; in 11 values the types split into two classes, of intervals and of diagrams alike. So isomorphic intervals have isomorphic diagrams. $\square$

*Checks.* For ranks five and six the restricted enumeration gives exactly the 224 and 16,663 types with an unprotected element of type $\Delta$ of the complete lists. [R15] reproduced this, recomputed 149 states from all 30 strata with its own programs written from the definitions (159 unprotected elements, protection decided by the definition), enumerated independently all presentations with an unprotected element of type $\Delta$ and values 1 to 6 (1,830 types, none missing from the list), recounted all numbers above from the output files and rebuilt the 11 split pairs (non-isomorphic intervals). It did not repeat the complete enumeration. The theorem rests on Theorems 9.49 and 9.51, on the rank-four classification, and on correct execution of the programs, compiler and hardware.

**Remark 9.62 (what was left in version 23).** So Conjecture 9.39 holds in rank at most seven. The method of Theorem 9.61 works in every rank in principle, but its size grows quickly. For a proof in general one needs (A) at unprotected elements of type $\Delta$; in rank six, intersecting over all elements $z$ with $t\le z<\hat1$ the sets of atoms to which automorphisms of $[\hat0,z]$ can move the mark (which by induction contain the pulled-back mark of any other presentation) leaves only the orbit of the mark in 14,046 of the 18,729 unprotected cases, and in the other cases the mark is distinguished by realizations that do not contain a representative of $t$. We have no order-theoretic description of this (not refereed; unpublished notes). For a proof in general see Theorems 9.63–9.84.

The following results are from version 24. They reduce statement (A) of Remark 9.48 to one statement about a single element of type $\Delta$, called (TW) below, which was open in version 24 and is proved in Theorem 9.83. Sources: OpenAI Codex, [`ANS-335`](../../reviews/ANS-335-codex-branch-lifting.md) cited as [A14], [`ANS-337`](../../reviews/ANS-337-codex-twist.md) as [A15], [`ANS-338`](../../reviews/ANS-338-codex-twist-letters.md) and [`ANS-339`](../../reviews/ANS-339-codex-tw-attack.md) as [A16], [`ANS-334`](../../reviews/ANS-334-codex-one-mark-theory.md) and [`ANS-336`](../../reviews/ANS-336-codex-from-BL-to-A.md) as [A17], [`ANS-340`](../../reviews/ANS-340-codex-two-sided-swap.md), [`ANS-341`](../../reviews/ANS-341-codex-side-avoidance.md), [`ANS-342`](../../reviews/ANS-342-codex-side-pair-rigidity.md) and a note of the coordinating instance of Anthropic Claude ([`L1-note.md`](../../reviews/L1-note.md)) as [A18]. Referee reports: Anthropic Claude ([1](../../reviews/ANS-335-claude-review.md), [2](../../reviews/ANS-337-339-claude-review.md), [3](../../reviews/L1-claude-review.md)) cited as [R16]; OpenAI Codex, [`ANS-343`](../../reviews/ANS-343-codex-referee-v24.md) (accepted with listed corrections, which are made) and the confirming report [`ANS-346`](../../reviews/ANS-346-codex-confirm-v24.md) (accepted) cited as [R17]. Programs: [`../../scripts/general-intervals/v24/`](../../scripts/general-intervals/v24/README.md). Not in Lean; no human has checked them.

*Status.* Theorems 9.63, 9.64 and 9.68 have written proofs that use earlier computer-assisted results; they are not independent of those computations. Theorem 9.67 proves that (TW) implies the conjecture, not (TW) itself. Observations 9.70 and 9.72 and the statements about complete lists in Examples 9.74 are finite computations.

Notation. For an element $s$ of type $\Delta$ with core $c^3xe$, $x+e=2c$, let $A_s=\lbrace ccc,xe\rbrace$ and $B_s=\lbrace cc,cxe\rbrace$ be its representatives and $m(s)=\langle xe\rangle$ its mark. The *outer atoms* of $s$ are $\langle xe\rangle,\langle cx\rangle,\langle ce\rangle$. Every isomorphism $\beta$ maps outer atoms of $s$ to outer atoms of $\beta s$. We say that $\beta$ *moves* the mark of $s$ if $\beta(m(s))\ne m'(\beta s)$. For a family $f$, ${\downarrow}f$ is the set of families that pack into $f$.

**Theorem 9.63 (lifting one branch; every rank) [A14, Section 2].** Let $\beta:[W,y]\to[W',y']$ be an isomorphism of reduced sum-free intervals and $f\in D$. There are $f'\in D'$ and an order isomorphism $\gamma:{\downarrow}f\to{\downarrow}f'$ with $q'\gamma=\beta q$ if and only if no $A_s$ with $s$ moved by $\beta$ packs into $f$. Then $f'$ and $\gamma$ are unique, and these lifts agree on common families.

*Proof.* A complete proof is given in [`branch.md`](branch.md). In outline: if $A_s$ packs into $f$, a lift maps $A_s$ to the representative of $\beta s$ with six families below it, hence mark to mark. Conversely use induction on the rank of $f$. In rank at most four this is a finite check for the six classes of Proposition 9.43. In rank $r\ge5$ the lifts below $f$ glue, and the construction in the proof of Theorem 9.49 gives a formal family $z$ whose lower covers are the images of those of $f$. If $z\notin D'$, it has one of the ten forms of [R13, Section 3]. In six of them $f$ has at most two different values, so there are no marks and Theorem 9.49 applies. In three of them the family used in [`lifting.md`](lifting.md) to reach a contradiction contains no $A_{s'}$ at all, so the induction hypothesis applies to its inverse image. In the last form, $f$ itself contains some $A_s$ whose mark is moved. $\square$

If $\beta$ preserves all marks, this is Theorem 9.49. A realization into which no $A_s$ packs is called *safe*. By Theorem 9.63, $\beta$ gives a bijection between the safe realizations on the two sides, together with everything below them.

**Theorem 9.64 (coordinates at an unprotected element; every rank) [A14, Section 3].** Let $t$ be an unprotected element of type $\Delta$ and $P_0=[W_0,y_0]\cong[t,\hat1]$ as in Proposition 9.60. The map
$$E:[\hat0,t]\times P_0\to P,\qquad E(q(a),q_0(f))=q(a\uplus f),$$
is well defined. If $\beta$ is an isomorphism to $P'$, $\beta_\Delta$ its restriction to $[\hat0,t]$, $\beta_0:P_0\to P_0'$ the isomorphism given by $\beta$ on $[t,\hat1]$, and $E'$ the map of $\beta t$, then $\beta E(d,z)=E'(\beta_\Delta d,\beta_0z)$ for all $d,z$.

*Proof.* $E$ is well defined by Lemma 2.5. For the equation, choose a representative $F_0$ of $z$ into which no $A_s$ with moved mark packs. It exists: such an $s$ is unprotected (Theorem 9.51), the groups of $A_s$ are members of $F_0$ by (U1) and (U2), and they can be replaced by those of $B_s$. Then $\lbrace cc,cxe\rbrace\uplus F_0$ and $\lbrace ccc\rbrace\uplus F_0$ satisfy the hypothesis of Theorem 9.63. Their lifts are additive over the two parts, and every $d\le t$ has a representative in one of the two first parts. Details are in [`branch.md`](branch.md), Sections 7 and 8. $\square$

$E$ need not be injective or surjective. Every value of $E$ has rank $\mathrm{rk}(d)+\mathrm{rk}(z)$.

**Definition 9.65 (twist).** Let $t$ be unprotected and $\sigma$ an automorphism of $[\hat0,t]\cong\Delta$, that is, a permutation of the three outer atoms of $t$. The *twist* $\tau_\sigma$ is defined by
$$\tau_\sigma(E(d,z))=E(\sigma d,z),\qquad \tau_\sigma(u)=u\ \text{ for } u\notin\mathrm{im}\,E .$$
It is *well defined* if $E(d,z)=E(d',z')$ implies $E(\sigma d,z)=E(\sigma d',z')$. Even then it need not be an automorphism of $P$.

If $\tau_\sigma$ is an automorphism, it fixes $t$ and maps $m(t)$ to $\sigma(m(t))$.

**Theorem 9.66 (a twist changes no other mark; every rank) [A15, Section 3].** Let $t$ be unprotected and let $\tau_\sigma$ be an automorphism of $P$ with $\sigma(m(t))\ne m(t)$. Then $\tau_\sigma$ is the identity on $[\hat0,s]$ for every element $s\ne t$ of type $\Delta$. In particular it fixes $s$ and $m(s)$.

*Proof.* Let $c^3xe$ be the core of $t$. We use that an element of type $\Delta$ has the representatives $\lbrace uuu,vw\rbrace$ and $\lbrace uu,uvw\rbrace$ with three different values $u,v,w$ and $v+w=2u$ (Theorem 9.27, Proposition 9.40).

*$\tau_\sigma s=s$.* This is clear if $s\notin\mathrm{im}\,E$. Let $s=E(d,z)$, and suppose $\sigma d\ne d$. The elements of $\Delta$ moved by a permutation of the outer atoms are outer atoms and joins of $\langle cc\rangle$ with an outer atom. In the second case $d$ is represented by two pairs, and $z$ has rank one and is represented by a pair. So $s$ would have a content of six entries, but it has five. So $d=\langle p\rangle$ is an outer atom and $z$ has rank two. Since the content of $s$ has five entries, $z$ is represented by one group $G$ of three. The pair $p$ has two different entries, so $\lbrace p,G\rbrace=\lbrace vw,uuu\rbrace$, and the sum of $p$ is $2u$, where $G=uuu$. The element $\tau_\sigma s$ is also of type $\Delta$ and is represented by $\lbrace p',G\rbrace$ with an outer atom $p'\ne p$. So the sum of $p'$ is $2u$ as well. But the sums $2c$, $c+x$, $c+e$ of the three outer atoms are different.

*The atoms below $s$ are fixed.* Suppose $r\le s$ is an atom with $\tau_\sigma r\ne r$. An atom moved by $\tau_\sigma$ is an outer atom of $t$, and so is its image. Both are below $\tau_\sigma s=s$. Two different outer atoms contain all of $c,x,e$, so these are the three values in the content of $s$. The centre of $s$ is $c$: if it were $x$, then $2x=c+e$ and $2c=x+e$ would give $x=c$, and the case of $e$ is the same. So $s$ has the content $c^3xe$ and the sums $2c,3c$, and $s=t$ by Lemma 2.5. This is a contradiction.

*The elements of rank two below $s$ are fixed*, because in $\Delta$ they lie above different sets of atoms. $\square$

**(TW) (proved in version 25, Theorem 9.83).** *Let $\beta:P\to P'$ be an isomorphism of reduced sum-free intervals that moves the mark of an unprotected element $t$ of $P$, and let $b=\beta^{-1}(m'(\beta t))$. Then there is $\sigma$ with $\sigma(m(t))=b$ such that $\tau_\sigma$ is an automorphism of $P$.*

**Theorem 9.67.** (TW) implies statement (A), and hence Conjecture 9.39, in every rank.

*Proof.* Let $\beta:P\to P'$ be an isomorphism. If it moves the mark of $t$, then $t$ is unprotected (Theorem 9.51). Take $b$ and $\tau_\sigma$ as in (TW) and put $\gamma=\beta\tau_\sigma$. Then $\gamma t=\beta t$ and $\gamma(m(t))=\beta(b)=m'(\gamma t)$, so $\gamma$ does not move the mark of $t$. For every other $s$ of type $\Delta$, Theorem 9.66 gives $\gamma s=\beta s$ and $\gamma(m(s))=\beta(m(s))$, so $\gamma$ moves the mark of $s$ if and only if $\beta$ does. So $\gamma$ moves one mark fewer than $\beta$. After finitely many steps no mark is moved, which is (A). Apply Corollary 9.50. $\square$

So the marks can be corrected one at a time, and only a statement about one element is left.

The next theorem shows that many marks cannot be moved. A realization is *beside $t$* if neither $A_t$ nor $B_t$ packs into it. By (U1) and (U2), every other realization contains the two groups of $A_t$ or of $B_t$ as classes.

**Theorem 9.68 (outer pairs beside $t$; every rank) [A18].** Let $t$ be unprotected and let $\beta$ be an isomorphism from $P$ to a reduced sum-free interval.
(a) If the pair of $m(t)$ packs into some realization beside $t$, then $\beta$ does not move the mark of $t$.
(b) If $\beta$ moves the mark of $t$ and $b=\beta^{-1}(m'(\beta t))$, then the pair of $b$ does not pack into any realization beside $t$.

The proof has three steps. Let $c^3xe$ be the core of $t$, so $xe$ is the pair of $m(t)$.

**Lemma 1 (making the pair a class).** *If $xe$ packs into a realization beside $t$, then $xe$ is a class of some realization beside $t$.*

*Proof.* Let $R$ be beside $t$ with a class $G=xe\uplus U$, $U\ne\varnothing$. By (U2), $2c\in y$, so $R$ has a class $J$ with the sum $2c$, and $J\ne G$. Replace $G$ and $J$ by $xe$ and $J\uplus U$. Content and sums do not change, so this is a realization $R^*$. Suppose it is not beside $t$. If $A_t$ packs into it, then $ccc$ is a class of $R^*$. It is not a class of $R$, since $xe\subset G$ and $A_t$ does not pack into $R$. So $J\uplus U=ccc$, which gives $J=cc$, $U=c$ and $G=cxe$, and $B_t$ packs into $R$, a contradiction. If $B_t$ packs into $R^*$, then $cc$ and $cxe$ are classes of $R^*$, and $cc$ is a class of $R$, because $J\uplus U$ has at least three elements. So $cxe$ is not a class of $R$, and $cxe=J\uplus U$. The only pair in $cxe$ with the sum $2c$ is $xe$, so $J=xe$, $U=c$ and $G=cxe$, a contradiction. $\square$

**Lemma 2 (removing small branches).** *Let $R$ be a realization beside $t$. There is a realization $\widehat R$ beside $t$ into which no $A_s$ with $s$ moved by $\beta$ packs, such that every class of $R$ that contains $xe$ is a class of $\widehat R$, and every pair of two different values that packs into $R$ packs into $\widehat R$.*

*Proof.* Let $A_s=\lbrace ddd,uv\rbrace$ pack into $R$, with $s$ moved. Then $s\ne t$, and $s$ is unprotected (Theorem 9.51), so $ddd$ and $uv$ are classes of $R$. Replace them by $dd$ and $duv$. This gives a realization $R^*$. It is beside $t$: if $ccc$ and $xe$ were classes of $R^*$, they would be classes of $R$, because $dd$ and $duv$ do not have this form. If $cc$ and $cxe$ were classes of $R^*$, one of them would be new. If $cxe=duv$, then $s$ and $t$ have the same three values, hence the same centre, and $s=t$. If $cc=dd$ and $cxe$ is a class of $R$, then $ccc$ and $cxe$ are classes of $R$, and $A_t$ packs into $R$. Both are impossible. A class $G$ of $R$ that contains $xe$ is not $ddd$, and it is not $uv$, because $uv=xe$ would give $d=c$ and $s=t$. A pair of two different values does not pack into $ddd$, and $uv\subset duv$. The number of classes of the form $ddd$ drops by one, so the process ends. $\square$

**Lemma 3.** *If no $A_s$ with $s$ moved by $\beta$ packs into the realization $S$, and $xe$ is a class of $S$, then $\beta$ does not move the mark of $t$.*

*Proof.* Suppose it does. Let $C,X,E$ be the values of the core of $\beta t$, $X+E=2C$, named so that $\beta(m(t))=\langle CX\rangle$. Let $\gamma:{\downarrow}S\to{\downarrow}S'$ be the lift of Theorem 9.63. We write $S-xe$ for $S$ without the class $xe$.

(1) *$XE$ is a class of $S'$, and $\gamma(S-xe)=S'-XE$.* The family $S-xe$ has the content $W-\lbrace x,e\rbrace$ and the sums $y-\lbrace2c\rbrace$. These are also the content and the sums of $\lbrace ccc\rbrace\uplus R_0$ for a realization $R_0$ of $(W_0,y_0)$. So $q(S-xe)=E(\langle ccc\rangle,\hat1)$ by Lemma 2.5. By Theorem 9.64, $q'\gamma(S-xe)=E'(\langle CCC\rangle,\hat1)$, which has the content $W'-\lbrace X,E\rbrace$. Now $\gamma(S-xe)$ is a lower cover of $S'$, and the content of $S'$ is $W'$. A lower cover arises by splitting one class, and its content is smaller by two entries only if a class of two elements is deleted. So this class is $XE$.

(2) *Copies of the pair.* For $j\ge1$ let $xe^j$ be the family of $j$ copies of $xe$, and let $k$ be the largest $j$ with $xe^j\preceq S$. We show $\gamma(xe^j)=CX^j$ for $j\le k$. For $j=1$ this holds because $CX$ is the only representative of $\langle CX\rangle$. Let $j\ge2$ and $g=\gamma(xe^j)$. By induction, the only lower cover of $g$ is $CX^{j-1}$, which is also the only lower cover of $CX^j$. If $g$ has at least two members, then $g=CX^j$ by [P5, Lemma 3.2]. If $g$ has one member $T$, then $|T|\ge3$, and removing any value from $T$ gives a lower cover with one member. So $j=2$, and $T$ without any one of its values is $CX$. Then $T$ contains $C$ and $X$, and removing them gives $T=CCX$ and $T=CXX$, a contradiction.

(3) *Contradiction.* The largest number of copies of $xe$ that pack into a family is the sum of these numbers for its members. So $xe^k$ does not pack into $S-xe$. But $CX^k$ packs into $S'$, and the class $XE$ does not contain $C$, so $CX^k$ packs into $S'-XE=\gamma(S-xe)$. As $\gamma$ is an order isomorphism, $xe^k$ packs into $S-xe$. $\square$

*Proof of Theorem 9.68.* (a) Suppose $\beta$ moves the mark of $t$. By Lemmas 1 and 2 there is a realization as in Lemma 3, a contradiction. (b) Suppose the pair of $b$ packs into a realization beside $t$. By Lemma 2 it packs into such a realization $R$ that has a lift $R'$ by Theorem 9.63. No representative of $\beta t$ packs into $R'$, because its inverse image would be a representative of $t$ below $R$. So $R'$ is beside $\beta t$, and the pair of $\beta(b)=m'(\beta t)$ packs into it. By (a) for $\beta^{-1}$ and $\beta t$, we get $\beta^{-1}(m'(\beta t))=m(t)$. But this element is $b\ne m(t)$. $\square$

In the complete lists, (a) applies to 24 of the 235 unprotected elements in rank five and to 4,751 of the 18,729 in rank six.

**Corollary 9.69 (exchange of two arms).** Let $t$ be unprotected with core $c^3xe$, let $U$ and $V$ be nonempty multisets of values that do not contain $c$, and suppose that $W=c^3x^2e^2\uplus U\uplus V$ and that $\lbrace cxe,\ xe,\ cU,\ cV\rbrace$ is a realization. Then every isomorphism from $[W,y]$ to a reduced sum-free interval preserves the mark of $t$.

*Proof.* No class of this realization contains $c$ twice, so it is beside $t$. It has the class $xe$. $\square$

Here $cU$ is the group consisting of $c$ and the elements of $U$. An example of rank eight is $W=\lbrace7,13,24,29,83,90^2,100^3,110^2\rbrace$, $y=\lbrace173,183,200,300\rbrace$, $U=\lbrace83\rbrace$. For sets $U$, $V$ of different values, this was first proved in another way [A16] ([`squarefree.md`](squarefree.md)).

**Observation 9.70 (computed; ranks five and six).** For every unprotected element $t$ in the complete lists and every outer atom $b$ of $t$, the following are equivalent:
(i) some automorphism of $P$ fixes $t$ and maps $m(t)$ to $b$;
(ii) for some $\sigma$ with $\sigma(m(t))=b$, the twist $\tau_\sigma$ is an automorphism of $P$.

| | unprotected $t$ | pairs $(t,b)$ with (i) and (ii) | with neither | with exactly one |
|---|---|---|---|---|
| rank five | 235 | 437 | 268 | 0 |
| rank six | 18,729 | 25,004 | 31,183 | 0 |

The case $b=m(t)$ is included. (ii) $\Rightarrow$ (i) is trivial. The implication (i) $\Rightarrow$ (ii) holds in every rank by Corollary 9.85. It is the case $P=P'$, $\beta t=t$ of (TW). Rank five was computed by three programs and rank six by two. In each rank at least one of them works from the definition of the interval and finds the orbits by its own search for automorphisms (`obsS.py`). The run also confirms Theorem 9.66 in the 1 and 93 cases (automorphic twist that moves the mark of $t$, other element of type $\Delta$) that occur. For isomorphisms between different presentations, (TW) was checked in rank five (16,538 pairs of an isomorphism and an unprotected element, 9,440 with a moved mark; one program). In ranks at least seven there are only samples [A15, A16], without a counterexample.

**Exchange twists.** Let $t$ be unprotected, $b\ne m=m(t)$ an outer atom, $k=\langle cc\rangle$, and let $\sigma$ be the exchange of $m$ and $b$. Divide the elements $d\le t$ into three sets: $L_m=\lbrace m,k\vee m\rbrace$, $L_b=\lbrace b,k\vee b\rbrace$ (joins in $[\hat0,t]$), and $L_0$, the other seven. Put $U_b=E((L_m\cup L_b)\times P_0)$. Consider the conditions
- (M) if $E(d,z)=E(d',z')$, then $d$ and $d'$ lie in the same of the sets $L_m,L_b,L_0$;
- (T) if $f\preceq g$ pack into a realization beside $t$, $q(g)$ covers $q(f)$, and at least one of $q(f),q(g)$ lies in $U_b$, then $\tau_\sigma q(f)\le\tau_\sigma q(g)$;
- (N) no element of $U_b$ has a representative that packs into a realization beside $t$.

**Proposition 9.71 [A18].** (1) $\tau_\sigma$ is well defined if and only if (M) holds. (2) $\tau_\sigma$ is an automorphism of $P$ if and only if (M) and (T) hold. (3) If (M) and (N) hold, then $\tau_\sigma$ is an automorphism of $P$.

*Proof.* (1) Let $m=\langle xe\rangle$ and $b=\langle ce\rangle$; the other case is the same with $x$ and $e$ exchanged. By Lemma 2.5, an element is given by its content and its multiset of sums. Passing from $E(d,z)$ to $E(\sigma d,z)$ replaces one $x$ by $c$ in the content and one $2c$ by $c+e$ in the sums if $d\in L_m$. It does the reverse if $d\in L_b$, and nothing if $d\in L_0$. So if $d$ and $d'$ lie in the same set, $E(d,z)=E(d',z')$ implies $E(\sigma d,z)=E(\sigma d',z')$. If they lie in different sets, the contents change differently, and the images are different.

(2) An automorphism is well defined and preserves the order, so (M) and (T) are necessary. Conversely, let them hold. By (1), $\tau_\sigma$ is well defined. $\tau_\sigma^2=\mathrm{id}$, so it is a bijection, and it preserves rank and fixes every element outside $U_b$. It remains to show $\tau_\sigma u\le\tau_\sigma u'$ if $u'$ covers $u$. This is clear if neither is in $U_b$. Otherwise choose representatives $f\preceq g$ of $u$ and $u'$ and a realization $R$ with $g\preceq R$. If $R$ is beside $t$, use (T). If not, $R=A_t\uplus R_0$ or $R=B_t\uplus R_0$ with a realization $R_0$ of $(W_0,y_0)$. Hence $f=a\uplus f_0$ and $g=a'\uplus g_0$ with $a\preceq a'$ below $A_t$ or $B_t$ and $f_0\preceq g_0\preceq R_0$. So $u=E(d,z)$ and $u'=E(d',z')$ with $d\le d'$ and $z\le z'$, and $\tau_\sigma u=E(\sigma d,z)\le E(\sigma d',z')=\tau_\sigma u'$.

(3) (N) implies (T), since the hypothesis of (T) never holds. $\square$

**Observation 9.72 (computed; ranks five and six).** For every unprotected $t$ in the complete lists and every outer atom $b\ne m(t)$: some automorphism of $P$ fixes $t$ and maps $m(t)$ to $b$ if and only if (M) and (N) hold.

| | pairs $(t,b)$, $b\ne m(t)$ | (M) and (N) | only (M) | only (N) | neither | exceptions |
|---|---|---|---|---|---|---|
| rank five | 470 | 202 | 244 | 17 | 7 | 0 |
| rank six | 37,458 | 6,275 | 30,426 | 238 | 519 | 0 |

In all these cases (M) and (N) hold if and only if the twist by the exchange of $m(t)$ and $b$ is an automorphism.

"If" is Proposition 9.71 (3). Neither condition is sufficient alone. "Only if" holds in every rank by Corollary 9.85. It is the case $P=P'$, $\beta t=t$ of the following statement.

**(TW′) (proved in version 25, Theorem 9.83).** *Let $\beta$ move the mark of an unprotected element $t$ of $P$, and let $b=\beta^{-1}(m'(\beta t))$. Then (M) and (N) hold for $t$ and $b$.*

By Proposition 9.71, (TW′) implies (TW), and so Conjecture 9.39 in every rank. The converse also holds (Corollary 9.85). Two parts of (TW′) were proved in version 24. By Theorem 9.68, no representative of $m(t)$ or $b$ packs into a realization beside $t$; this is (N) for the elements $E(m(t),\hat0)$ and $E(b,\hat0)$. The other part concerns (M).

**Proposition 9.73 ((M) in low rank; every rank of $P$) [A18].** Let $t$ be unprotected.
(1) Let $m=m(t)$, $k=\langle cc\rangle$, $v=\langle cxe\rangle$. For all $z,w\in P_0$, $E(m,z)$ is different from $E(\hat0,w)$, $E(v,w)$ and $E(t,w)$, and $E(k\vee m,z)$ is different from $E(\hat0,w)$, $E(k,w)$ and $E(t,w)$.
(2) If $\beta$ moves the mark of $t$ and $b=\beta^{-1}(m'(\beta t))$, the same holds with $b$ in place of $m$. Moreover, $E(d,z)=E(d',z')$ implies that $d$ and $d'$ lie in the same of the sets $L_m,L_b,L_0$, provided that this element has rank at most two.

*Proof.* Let $F$ and $G$ be representatives of $z$ and $w$ in the diagram of $(W_0,y_0)$. By Lemma 2.5, equality of two values of $E$ means equality of contents and of sums. We use that a family with the content and the sums of $G$ is again a representative of $w$.

(1) *$E(m,z)=E(\hat0,w)$.* Then $\lbrace xe\rbrace\uplus F$ represents $w$, so $xe$ is a residual pair, against (U3).
*$E(m,z)=E(v,w)$.* Here $C(F)=C(G)\uplus\lbrace c\rbrace$, and the sums satisfy $S(F)\uplus\lbrace2c\rbrace=S(G)\uplus\lbrace3c\rbrace$. So $w$ has an entry $c$ and an entry $2c$, and $z$ arises from $w$ by replacing these two entries by $3c$. Hence $E(t,z)$ arises from $E(t,w)$ by merging an entry $c$ of $W_0$ with an entry $2c$. We may take for the latter the entry $2c$ of $t$. Since $E(t,z)\le y$, the value $c$ is attached to the class $cc$ of the representative $B_t$ below $y$, against (U2).
*$E(m,z)=E(t,w)$.* Cancelling $x,e$ and one $2c$, we see that $F$ and $\lbrace ccc\rbrace\uplus G$ have the same content and sums. So $ccc$ is a residual group. This is impossible, since no residual group properly contains $cc$ by (U2).
The element $k\vee m$ is represented by $\lbrace cc,xe\rbrace$. If $E(k\vee m,z)=E(\hat0,w)$, then $\lbrace cc,xe\rbrace\uplus F$ represents $w$, and $xe$ is a residual pair. If $E(k\vee m,z)=E(k,w)$, cancel $cc$; this gives $E(m,z)=E(\hat0,w)$. If $E(k\vee m,z)=E(t,w)$, use $B_t$ for $t$ and cancel $cc$; this gives $E(m,z)=E(v,w)$.

(2) By Theorem 9.64, $\beta$ maps an equality $E(d,z)=E(d',z')$ to one for $\beta t$ in which $\hat0,k,v,t$ go to the corresponding elements and $b$ to the mark of $\beta t$. So the first statement follows from (1) for $\beta t$. For the second statement, suppose $d$ and $d'$ lie in different sets. One of them lies in $L_m$ or $L_b$. Applying $\beta$ in the second case, it is enough to show for every unprotected $t$ that an element $u$ of rank at most two with $u=E(d,z)$, $d\in L_m$, has no other expression $u=E(d',w)$ with $d'\notin L_m$. If $u$ has rank one, then $u=E(m,\hat0)$, and $d'=\hat0$ is excluded by (1); the other atoms of $[\hat0,t]$ are different from $m$. Let $u$ have rank two.
*$d=m$, and $z$ is an atom with the residual pair $J$.* The content of $u$ is $xe\uplus J$. The case $d'=\hat0$ is excluded by (1). If $d'=k$ with a residual pair $J'$, then $cc\uplus J'=xe\uplus J$ and $J'=xe$, against (U3). If $d'=\langle cx\rangle$ with a residual pair $J'$, then $J=cu$ and $J'=eu$ for some value $u$, and $\lbrace2c,c+u\rbrace=\lbrace c+x,e+u\rbrace$. As $x\ne c$, we get $e+u=2c$, so $u=x$ and $J'=xe$, against (U3). The atom $\langle ce\rangle$ is treated in the same way. If $d'$ has rank two, then $w=\hat0$, and the content of $u$ is $ccc$ or $cxe$, which has three entries, or it contains $c$ three times. Neither is possible for $xe\uplus J$.
*$d=k\vee m$ and $z=\hat0$.* The content of $u$ is $c^2xe$ and its sums are $2c,2c$. The cases $d'=\hat0$ and $d'=k$ are excluded by (1). If $d'$ is another outer atom, the residual pair is the complementary one, and the sums are $c+x$ and $c+e$, which are not $2c$. The other elements of rank two of $[\hat0,t]$ have a different content. $\square$

In higher rank, elements of $L_m$ and $L_0$ can have the same image. The smallest rank of such an image is three. For example, let $c=1000$, $x=900$, $e=1100$ and
$$W=\lbrace900^2,1000^5,1100^2,2400,2500,7151,7251\rbrace,\qquad y=\lbrace2000,3000,3400,3500,8151,8251\rbrace$$
(rank seven, 432 elements). With $u=2500$ and $v=2400$, the families $\lbrace xe,cu,cv\rbrace$ and $\lbrace cc,xu,ev\rbrace$ have the same content and the same sums, so $E(m,z)=E(k,w)$ for suitable $z,w$ [A18]. Here Theorem 9.68 shows that the mark cannot be moved: with $a=7251$ and $b=7151$, $\lbrace cxe,xe,cu,cv,ca,cb\rbrace$ is a realization beside $t$.

**Examples 9.74 (information that does not determine the mark).** The three examples have rank five. They show that some weaker information about $t$ is not enough. None of them is a counterexample to (A) or (TW). The orbit of the mark is taken under the automorphisms of $P$ that fix $t$.

(a) *Proper lower intervals (39 elements).* $W=\lbrace3^4,4^3,5\rbrace$, $y=\lbrace8,9,12\rbrace$, $(c,x,e)=(4,3,5)$, with the realizations $\lbrace333,345,44\rbrace$, $\lbrace333,35,444\rbrace$, $\lbrace3333,44,45\rbrace$. The orbit of the mark $\langle35\rangle$ is $\lbrace\langle35\rangle,\langle34\rangle\rbrace$. For every proper lower interval that contains $t$, some automorphism maps $\langle35\rangle$ to the third outer atom $\langle45\rangle$. So the choice of $\langle45\rangle$ as a mark is not excluded by any proper lower interval, but it is excluded by the whole interval [A17]. Thus requiring a candidate mark to belong to the allowed orbit in every proper lower interval, tested separately, does not imply that it belongs to the allowed orbit in the whole interval.

For the other two examples let $F_d$, for $d\le t$, be the set of $z\in P_0$ such that $E(d,z)$ has a representative that packs into a safe realization beside $t$. By Theorems 9.63 and 9.64 an isomorphism maps the sets $F_d$ of $t$ to those of $\beta t$.

(b) *Emptiness of the sets $F_d$ (77 elements).* $W=\lbrace4,5,6^4,7^2,8\rbrace$, $y=\lbrace11,12,14,18\rbrace$, $(c,x,e)=(6,5,7)$. If all realizations beside $t$ are used instead of the safe ones, then in all 235 and 18,729 cases of ranks five and six (computed by one program) $F_{m(t)}\ne\emptyset$ if and only if $F_{\langle ccc\rangle}\ne\emptyset$. For the safe realizations, which are the ones that isomorphisms are known to respect, this rule fails here: $F_{\langle57\rangle}=\lbrace\hat1\rbrace$, but $F_{\langle666\rangle}=\emptyset$. The reason is a second unprotected element with core $6^3\,4\,8$. The only realization that gives an element of $F_{\langle666\rangle}$ is $\lbrace48,56,666,77\rbrace$, and it is not safe [A17].

(c) *All the sets $F_d$ (69 elements).* $W=\lbrace3^2,4,5^3,6,7^2\rbrace$, $y=\lbrace9,10,11,15\rbrace$, $(c,x,e)=(5,3,7)$, with the realizations $\lbrace357,36,47,55\rbrace$, $\lbrace36,37,47,555\rbrace$, $\lbrace357,37,45,56\rbrace$. Here $F_d=\lbrace\hat0\rbrace$ for $d=\hat0$, $\langle357\rangle$ and all three outer atoms, and $F_d=\lbrace\hat1\rbrace$ for the other $d\le t$. So the sets $F_d$ do not distinguish the outer atoms, and neither do the proper lower intervals. But every automorphism that fixes $t$ fixes the mark $\langle37\rangle$: it is the only outer atom that is the only atom below some element of rank two, namely below the value of $\lbrace37,37\rbrace$ [A17]. (Theorem 9.68 applies here as well, since $37$ is a class of the last realization.)

In all three examples the twists give the right answer (Observation 9.70): the identity of the outer atoms and, in (a), the exchange of $\langle35\rangle$ and $\langle34\rangle$ are the possible effects on the mark.

**Remark 9.75 (what was left in version 24).** Both statements (TW) and (TW′) are proved in version 25 (Theorems 9.77, 9.82, 9.83); this remark describes the situation before. Conjecture 9.39 is proved in rank at most seven (Theorems 9.45, 9.54, 9.61). In every rank it follows from (TW), and (TW) follows from (TW′). Neither is proved. By Theorem 9.68 only those unprotected elements $t$ matter for which no realization beside $t$ contains the pair of $m(t)$ in a class. What remains of (TW′) for them is (N) for the elements $E(d,z)$ of $U_b$ other than $m(t)$ and $b$, and (M) for elements of rank at least three. The proof of Theorem 9.68 suggests seeking an argument that uses the arithmetic of both presentations for general realizations beside $t$; no such argument is established here. Example 9.74 (a) shows that separate tests on proper lower intervals are insufficient.

The following results are from version 25. They prove (TW′), and with it Conjecture 9.39 in every rank. Sources: OpenAI Codex, [`ANS-344`](../../reviews/ANS-344-codex-general-z.md) and [`ANS-345`](../../reviews/ANS-345-codex-remaining-witnesses.md) cited as [A19], [`ANS-347`](../../reviews/ANS-347-codex-central-coatom.md) as [A20]; two notes of Anthropic Claude ([1](../../reviews/mfibres-note.md), [2](../../reviews/condK-note.md)) cited as [A21]. Referee reports: Anthropic Claude ([1](../../reviews/ANS-344-345-claude-review.md), [2](../../reviews/ANS-347-claude-review.md); for Lemma 9.81 also an independent second review by another Claude instance, [3](../../reviews/ANS-347-lemma41-claude-review.md): correct, with 337 families and 70,511 isomorphisms checked by its own program) cited as [R18]; OpenAI Codex, [`ANS-348`](../../reviews/ANS-348-codex-confirm-v25.md), for the text of version 25 (accepted with listed corrections, which are made), cited as [R19]. Programs: [`../../scripts/general-intervals/v25/`](../../scripts/general-intervals/v25/README.md). **Not in Lean; no human has checked them.** The results on which they depend, several of them computer-assisted, are listed after Theorem 9.84.

Two parts were found twice. Theorem 9.77 was proved by a Claude instance and by Codex with the same substitution, neither knowing the proof of the other. The same holds for Lemma 9.80 (2), (3) and the case $J\ne K$ of Theorem 9.82: the Claude note was finished before its author read [A20]. The case $J=K$ was found only by Codex.

**Notation.** We keep the notation of Theorems 9.63–9.75. $P=[W,y]$ is reduced and sum-free, and $t$ is an unprotected element of type $\Delta$ with core $c^3xe$, $x+e=2c$. $A_t=\lbrace ccc,xe\rbrace$, $B_t=\lbrace cc,cxe\rbrace$, $W_0=W-c^3xe$, $y_0=y-\lbrace2c,3c\rbrace$, $m=m(t)=\langle xe\rangle$ and $k=\langle cc\rangle$. *Residual* means: belonging to $(W_0,y_0)$. A *group* has at least two elements, a *member* of a family is one of its groups, and $\sigma(G)$ is the sum of $G$. $C(f)$ is the content and $S(f)$ the multiset of sums of the members of $f$. By Lemma 2.5, two families of $D$ have the same value if and only if $C$ and $S$ agree; we call this *comparison of content and sums*. Replacing a family $f\preceq R$ by a family $g$ with $C(g)=C(f)$ and $S(g)=S(f)$, each member by one with the same sum, turns a realization $R$ into a realization.

If $\beta$ moves the mark of $t$, then $\beta t$ is unprotected as well (Theorem 9.51 for $\beta^{-1}$). We write its core as $C^3XE$, $X+E=2C$, and choose the names so that
$$\beta(m)=\langle CX\rangle,\qquad m'(\beta t)=\langle XE\rangle .$$
$W_0'$, $y_0'$, $E'$ and $k'=\langle CC\rangle=\beta(k)$ belong to $\beta t$. The letter $E$ for the third value of this core and the maps $E$, $E'$ of Theorem 9.64 cannot be confused, because the maps always have two arguments. We put $b=\beta^{-1}(m'(\beta t))$. The inverse $\beta^{-1}$ moves the mark of $\beta t$, and the atom that plays the role of $b$ for it is $\beta(m)=\langle CX\rangle$.

We use the following facts without further reference.

- (F1) *If $A_t$ or $B_t$ packs into a family of $D$, its two groups go onto two whole members.* By (U1) they do not lie in one member, and a larger member would contain a value of $W_0$ attached to a representative of $t$, against (U2). So a realization that is not beside $t$ is $A_t\uplus R_0$ or $B_t\uplus R_0$ with a residual realization $R_0$. This holds for every unprotected element.
- (F2) *Normalization.* If $A_s=\lbrace ddd,uv\rbrace$ with $s$ moved by $\beta$ packs into a realization $R$ beside $t$, then $ddd$ and $uv$ are members of $R$, and replacing them by $dd$ and $duv$ gives a realization beside $t$. After finitely many steps no such $A_s$ packs into the realization (Lemma 2 in the proof of Theorem 9.68). Only members that are cubes $ddd$ or pairs are changed. A family into which no $A_s$ with $s$ moved packs is called *$\beta$-admissible*. It has a unique lift by Theorem 9.63, and the lifts of two such families agree on common families.

**Lemma 9.76 (frozen groups; every rank) [A19, 2.1].** Let $R_0$ be a residual realization and $J$ a group contained in a member of $R_0$ with $\sigma(J)\in\lbrace2c,3c\rbrace$. Then $J$ is the whole member. Consequently no residual group contains $ccc$ or $xe$, and wherever $cc$ packs into a residual realization, it goes onto a whole member.

*Proof.* Let $J\uplus U$ be the member and $U\ne\varnothing$. In the realization $B_t\uplus R_0$ exchange $J$ with the group of $B_t$ that has the same sum. The result is a realization that contains $cc\uplus U$ and $cxe$ if $\sigma(J)=2c$, and $cc$ and $cxe\uplus U$ if $\sigma(J)=3c$. So a value of $U\subseteq W_0$ is attached to a class of $B_t$ below $y$, against (U2).

If a residual group contained $ccc$, the group $cc$ in it would be a proper part with the sum $2c$. If it contained $xe$, this would be a residual pair with the sum $2c$, against (U3). $\square$

- (F3) *A realization with a member $ccc$ and without a member $xe$ is beside $t$.* $A_t$ does not pack into it by (F1). If $B_t$ does, the realization is $B_t\uplus R_0$ and $ccc$ is a residual group, against Lemma 9.76.

**Theorem 9.77 (condition (M); every rank) [A19, 3.1, 3.2; A21].** (1) If $E(d,z)=E(d',w)$ with $d\in L_m=\lbrace m,k\vee m\rbrace$ and $d'\notin L_m$, then $xe$ packs into a realization beside $t$. (2) If $\beta$ moves the mark of $t$ and $b=\beta^{-1}(m'(\beta t))$, then (M) holds for $t$ and $b$.

*Proof.* (1) Let $F$ and $G$ be residual representatives of $z$ and $w$, and let $G\preceq R_0$ with a residual realization $R_0$. Let $D_d$ be the representative $\lbrace xe\rbrace$ or $\lbrace cc,xe\rbrace$ of $d$.

*Case $d'\ne\langle ccc\rangle$.* Then $d'$ has a representative $D_{d'}$ that packs into $B_t$. The families $D_{d'}\uplus G$ and $D_d\uplus F$ have the same content and sums, so we can replace the first by the second in $B_t\uplus R_0$. Let $R^*$ be the result. A group with the sum $2c$ of $D_d\uplus F$ replaces a group with the sum $2c$ of $D_{d'}\uplus G$. The latter is the group $cc$ of $B_t$, because $xe$ is not a member of $D_{d'}$, or it is a member of $G$ and then a whole member of $R_0$ by Lemma 9.76. In both cases it is a whole class. So each inserted group with the sum $2c$ is a class of $R^*$. In particular $xe$ is a class of $R^*$.

$ccc$ is not a class of $R^*$: $B_t\uplus R_0$ has no such class, $ccc\notin F$ by Lemma 9.76, and an inserted $cc$ has the sum $2c$ and is a whole class. So $A_t$ does not pack into $R^*$. If $B_t$ does, $R^*=B_t\uplus R_0^*$ and $xe$ is a residual group, against Lemma 9.76. So $R^*$ is beside $t$.

*Case $d'=\langle ccc\rangle$.* Replace $\lbrace ccc\rbrace\uplus G$ by $D_d\uplus F$ in $A_t\uplus R_0$. The inserted $xe$ replaces a member of $G$ with the sum $2c$, because $\sigma(ccc)=3c$. This is a whole class as before. So the result has two classes $xe$, the inserted one and the one of $A_t$. A realization $A_t\uplus R_0^*$ or $B_t\uplus R_0^*$ has at most one, by Lemma 9.76. So the result is beside $t$.

(2) By (1) and Theorem 9.68 (a), no value $E(d,z)$ with $d\in L_m$ equals a value $E(d',w)$ with $d'\notin L_m$. The same holds for $\beta^{-1}$, $\beta t$ and the mark $\langle XE\rangle$. By Theorem 9.64, $\beta$ maps an equality $E(d,z)=E(d',w)$ to an equality for $\beta t$, and $L_b=\lbrace b,k\vee b\rbrace$ to $\lbrace\langle XE\rangle,k'\vee\langle XE\rangle\rbrace$. So $E(d,z)=E(d',w)$ with $d\in L_b$ and $d'\notin L_b$ is impossible as well. If $d$ and $d'$ lie in different ones of the sets $L_m,L_b,L_0$, then one of the two cases occurs. $\square$

This contains Proposition 9.73 for moved marks, without a restriction on the rank.

**Lemma 9.78 (two cores with one centre; every rank) [A19, 4.1].** Let $s\ne t$ be unprotected elements of type $\Delta$ whose cores have the same centre $c$. Then no isomorphism from $P$ to a reduced sum-free interval moves the mark of $s$ or $t$.

*Proof.* Let $E_t$, $E_s$ be the maps of Theorem 9.64 for $t$ and $s$. The elements $E_t(m(t),\hat1)$ and $E_s(m(s),\hat1)$ both have the content $W-ccc$ and the sums $y-\lbrace3c\rbrace$. So they are the same element $u$. In an interval of type $\Delta$, $\langle ccc\rangle$ is the only element of rank two with only one atom below it. So $\beta\langle ccc\rangle$ is the corresponding element of $\beta t$ and of $\beta s$, and these two cores have the same centre $C$. By Theorem 9.64, applied to $t$, the content of $\beta u$ is $W'-CCC$ if the mark of $t$ is not moved, and $W'-CCE$ if it is moved, where $E\ne C$ is the outer value that does not occur in $\beta(m(t))$. The same holds for $s$. So either no mark is moved, or both are moved with the same $E$. In the second case $\beta t$ and $\beta s$ have the same values $C$, $E$, $2C-E$. Then $\beta t=\beta s$, a contradiction. $\square$

**Theorem 9.79 (cubes beside $t$; every rank) [A19, 4.3].** If $ccc$ packs into a realization beside $t$, then no isomorphism from $P$ to a reduced sum-free interval moves the mark of $t$.

*Proof.* Suppose that $\beta$ moves it.

*A realization to start from.* Let $R$ be a realization beside $t$ with a class $ccc\uplus U$. We may assume $U=\varnothing$. Otherwise $R$ has another class $J$ with $\sigma(J)=3c$, because $3c\in y$. Replace the two classes by $ccc$ and $J\uplus U$. The class $xe$ does not occur in $R$, since $A_t$ does not pack into $R$, and $J\uplus U$ has at least three elements. So the new realization is beside $t$ by (F3). Now normalize (F2). The class $ccc$ survives: if $A_s$ with $s$ moved packs into a realization beside $t$, then $s\ne t$, and by Lemma 9.78 the centre of $s$ is not $c$. So there is a $\beta$-admissible realization $S$ beside $t$ with the class $ccc$. Let $\gamma$ be its lift.

*Two covers.* Put $g=S-\lbrace ccc\rbrace$ and $a=g\uplus\lbrace cc\rbrace$, so that $g\prec a\prec S$. Comparison of content and sums gives $q(g)=E(m,\hat1)$ and $q(a)=E(k\vee m,\hat1)$. By Theorem 9.64,
$$C(\gamma g)=W'-CCE,\qquad C(\gamma a)=W'-E,\qquad C(\gamma S)=W'.$$
A cover merges two values to a new pair, attaches one value to a member, or merges two members. So $\gamma a$ arises from $\gamma g$ by adding the pair $CC$ as a new member, and $\gamma S$ from $\gamma a$ by attaching $E\ne C$ to a member.

*Counting cubes.* Let $\nu_c(f)$ be the largest $j$ such that the family $ccc^j$ of $j$ copies of $ccc$ packs into $f$. It is the sum of $\lfloor n/3\rfloor$ over the members of $f$, where $n$ is the multiplicity of $c$ in the member. We show $\gamma(ccc^j)=CCC^j$ if $ccc^j\preceq S$. The family $ccc^j$ has only one atom and only one lower cover below it. So all members of its image are powers of $C$. If such a family has a member $C^n$ with $n\ge4$, or members $CC$ and $CCC$, it has at least two lower covers. So all members of the image are equal to $CC$, or all are equal to $CCC$. The image contains $\gamma(ccc)=CCC$ below it, and it has the rank $2j$. So it is $CCC^j$. The same holds for $\gamma^{-1}$. Hence $\nu_c(f)=\nu_C(\gamma f)$ for $f\preceq S$. But $\nu_C(\gamma S)=\nu_C(\gamma a)=\nu_C(\gamma g)$ by the description of the two covers, and $\nu_c(S)=\nu_c(g)+1$. This is a contradiction. $\square$

**Lemma 9.80 (sums on the other side; every rank) [A20, 3.1–3.3; A21].** Let $\beta$ move the mark of $t$, $\beta(m)=\langle CX\rangle$ and $m'(\beta t)=\langle XE\rangle$.
(1) $CX$ is not a residual pair of $\beta t$.
(2) $C+X\notin y_0'$.
(3) If $f'\in D'$ represents $E'(k'\vee\langle CX\rangle,\hat1)$, then $f'$ has exactly one member with the sum $C+X$. If $f'\preceq R'$ for a realization $R'$, then $R'$ arises from $f'$ by attaching $E$ to this member. In particular there is at most one such $R'$.

*Proof.* (1) Otherwise $E'(\hat0,z')=E'(\langle CX\rangle,\hat0)$ for a residual atom $z'$. Theorem 9.64 for $\beta^{-1}$ gives $E(\hat0,z)=E(m,\hat0)$ for a residual atom $z$. So $xe$ is a residual pair, against (U3).

(2) Suppose that a residual realization $R_0'$ of $\beta t$ has a member $L$ with $\sigma(L)=C+X$. By (1), $L\ne CX$. In the realization $\lbrace CC,CXE\rbrace\uplus R_0'$ exchange $L$ with the part $CX$ of $CXE$. This gives the realization
$$T=\lbrace CC,\ L\uplus E,\ CX\rbrace\uplus(R_0'-L).$$
$CCC$ is not a class of $T$, because it is not a residual group and $E\ne C$. $CXE$ is not a class of $T$ either: $L\uplus E=CXE$ would give $L=CX$, and a residual group $CXE$ would contain the residual pair $XE$. So neither representative of $\beta t$ packs into $T$, that is, $T$ is beside $\beta t$. But $CX$ is a class of $T$. This contradicts Theorem 9.68 (b) for $\beta^{-1}$ and $\beta t$, since $\beta(m)=\langle CX\rangle$ is the outer atom that $\beta^{-1}$ maps to the mark of $t$.

(3) $C(f')=W'-E$ and $S(f')=\lbrace2C,C+X\rbrace\uplus y_0'$. By (2) and $X\ne C$, exactly one member of $f'$ has the sum $C+X$. A realization $R'\succeq f'$ has the content $W'$, and its value has rank one more than that of $f'$. So it arises by attaching $E$ to a member $M$ of $f'$. Its sums are $\lbrace2C,3C\rbrace\uplus y_0'$. Comparing the sums gives $\sigma(M)=C+X$. $\square$

**Lemma 9.81 (a repeated member; formal families) [A20, 4.1].** Let $R=\lbrace J,cJ\rbrace\uplus H$ be a formal family, where $c$ is a value, $c\notin J$, $|J|\ge2$ and $J$ is not a square $aa$. Put $f=\lbrace J,J\rbrace\uplus H$. Let $\gamma:{\downarrow}R\to{\downarrow}R'$ be an order isomorphism onto the set of families that pack into a formal family $R'$. Then there are a group $Q$ and a value $v\notin Q$ such that $Q$ and $vQ$ are members of $R'$ and
$$\gamma f=R'-\lbrace vQ\rbrace\uplus\lbrace Q\rbrace .$$
In particular $Q$ occurs at least twice in $\gamma f$.

Here $cJ$ is the group $J\uplus c$. The proof is in [`tw.md`](tw.md), Section 1. It uses the normal form of [P5] and the description of all isomorphisms between normal forms ([P5, Theorem 1.2]). In outline: $J$ and $cJ$ prevent each other from being changed by the normalization. The component of the normal form that contains them is not one of the nine exceptional components. So the isomorphism of the normal forms acts on $J$ and $cJ$ through a bijection of values and gives members $Q$ and $vQ$. These cannot have been created by the normalization of $R'$. The condition $J\ne aa$ is necessary: ${\downarrow}\lbrace aa,aac\rbrace\cong{\downarrow}\lbrace aaac\rbrace$, and an isomorphism maps $\lbrace aa,aa\rbrace$ to $\lbrace aaa\rbrace$.

**Theorem 9.82 (statement (K); every rank) [A20, 5.1; for $J\ne K$ also A21].** If some isomorphism from $P$ to a reduced sum-free interval moves the mark of $t$, then no realization beside $t$ has a class with the sum $3c$ that contains $c$.

*Proof.* Let $\beta$ move the mark, and suppose that a realization beside $t$ has the class $cK$ with $\sigma(K)=2c$. $K$ has at least two elements, because $2c$ is the sum of the group $cc$ and $[W,y]$ is sum-free, so $2c\notin W$. $K\ne cc$ by Theorem 9.79, and $K\ne xe$ by Theorem 9.68 (a). So $cK$ is neither a pair nor a cube, and it survives normalization (F2). We obtain a $\beta$-admissible realization
$$R_K=\lbrace J,cK\rbrace\uplus H$$
beside $t$, where $J$ is a class with the sum $2c$; it exists because $2c\in y$. By Theorem 9.68 (a), $xe$ does not pack into $R_K$. If $J=cc$, then $\lbrace ccc,K\rbrace\uplus H$ is a realization with the class $ccc$ and without a class $xe$. It is beside $t$ by (F3), which contradicts Theorem 9.79. So $J\ne cc$.

*The groups $J$ and $K$ contain none of $c,x,e$.* A group with the sum $2c$ that contains $c$ is $cc$, or the rest is a group with the sum $c\in W$, and $[W,y]$ is not sum-free. A group with the sum $2c$ that contains $x$ is $xe$, or the rest is a group with the sum $e\in W$. The case of $e$ is the same.

*The lower cover $f$.* Put $f=\lbrace J,K\rbrace\uplus H\prec R_K$. Its content is $W-c$ and its sums are $\lbrace2c,2c\rbrace\uplus y_0$. So $q(f)=E(k\vee m,\hat1)$. The family $f$ is $\beta$-admissible, because $f\preceq R_K$. Let $\gamma$ be the lift of $R_K$ and $R_K'=\gamma R_K$. By Theorem 9.64, $\gamma f$ represents $E'(k'\vee\langle CX\rangle,\hat1)$, and Lemma 9.80 (3) applies to it.

*Case $J\ne K$.* The family $R_J=\lbrace cJ,K\rbrace\uplus H$ is a realization, and $R_J\ne R_K$.
It is beside $t$: $xe$ is not a member of $f$, and $cJ$ has at least three elements, so $A_t$ does not pack into $R_J$. If $B_t$ did, $cc$ and $cxe$ would be classes. Neither is $cJ$, since $c,x,e\notin J$, and neither is $K$. So both would be members of $H$, and $B_t$ would pack into $R_K$.
It is $\beta$-admissible: the groups of an $A_s$ with $s$ moved are whole members by (F1), a cube and a pair. Neither is $cJ$, because $c\notin J$ and $|J|\ge2$. So they would be members of $f$.
Hence $R_J$ has a lift as well. The two lifts agree on $f$, so $\gamma f$ packs into the realizations $R_J'$ and $R_K'$. These are different, because the lift of $R_K'$ along $\beta^{-1}$ is unique (Theorem 9.63). This contradicts Lemma 9.80 (3).

*Case $J=K$.* Now $R_K=\lbrace J,cJ\rbrace\uplus H$ and $f=\lbrace J,J\rbrace\uplus H$, with $c\notin J$. $J$ is not a square, because $2a=2c$ would give $a=c$. By Lemma 9.81, $\gamma f=R_K'-\lbrace vQ\rbrace\uplus\lbrace Q\rbrace$, and $Q$ occurs at least twice in $\gamma f$. Since $R_K'$ arises from $\gamma f$ by attaching a value to a copy of $Q$, Lemma 9.80 (3) gives $v=E$ and $\sigma(Q)=C+X$. So $\gamma f$ has two members with the sum $C+X$, a contradiction. $\square$

In the case $J=K$ the exchange of the roles of $J$ and $K$ gives no second realization. The case occurs: see Example 9.87 (b).

**Theorem 9.83 (statement (TW′); every rank) [A20, Section 6].** Let $\beta$ move the mark of $t$ and $b=\beta^{-1}(m'(\beta t))$.
(1) If $q(f)=E(d,z)$ with $d\in\lbrace m,k\vee m\rbrace$, then $xe$ packs into $f$.
(2) No element $E(d,z)$ with $d\in\lbrace m,k\vee m,b,k\vee b\rbrace$ has a representative that packs into a realization beside $t$. That is, (N) holds.
(3) (TW′) holds.

*Proof.* (1) *Let $d=k\vee m$*, and suppose that $xe$ does not pack into $f$. The element $u=E(t,z)$ covers $q(f)$. By Lemma 1.1 there is a family $g\succ f$ with $q(g)=u$. The contents of $g$ and $f$ differ by one $c$, and in the sums one $2c$ is replaced by $3c$. So $g$ arises from $f$ by attaching $c$ to a member $K$ with $\sigma(K)=2c$. Since $c\ne x,e$, the pair $xe$ does not pack into $g$.

By Proposition 9.40, $[\hat0,u]$ is the interval of a reduced sum-free pair whose realizations are the representatives of $u$, and the same holds for $[\hat0,\beta u]$. In these presentations the marks of $t$ and of $\beta t$ are again $\langle xe\rangle$ and $\langle XE\rangle$. So the restriction of $\beta$ to $[\hat0,u]$ moves the mark of $t$, and $t$ is unprotected in $[\hat0,u]$ by Theorem 9.51. The realization $g$ of this pair is beside $t$, because $xe$ packs into $A_t$ and into $B_t$, but not into $g$. It has the class $cK$ with the sum $3c$. This contradicts Theorem 9.82 for the interval $[\hat0,u]$.

*Let $d=m$.* The element $E(k\vee m,z)$ covers $E(m,z)$. Take $g\succ f$ with $q(g)=E(k\vee m,z)$ (Lemma 1.1). The contents differ by $cc$, so $g=f\uplus\lbrace cc\rbrace$. By the first case $xe$ packs into $g$. Hence it packs into $f$.

(2) Suppose $f\preceq S$, where $S$ is a realization beside $t$ and $q(f)=E(d,z)$. If $d\in\lbrace m,k\vee m\rbrace$, then $xe$ packs into $S$ by (1), against Theorem 9.68 (a).

Let $d\in\lbrace b,k\vee b\rbrace$. Suppose that $A_s=\lbrace r^3,uv\rbrace$ with $s$ moved packs into $f$. By (F1) its groups are members of $f$ and classes of $S$. Replace them by $rr$ and $ruv$ in $f$ and in $S$. The new families again satisfy $f\preceq S$, the value of $f$ is the same, and $S$ is beside $t$ by (F2). The number of members of $f$ that are cubes drops by one. So we may assume that $f$ is $\beta$-admissible. (We do not need that $S$ is.) Let $\gamma$ be the lift of $f$. By Theorem 9.64, $\gamma f$ represents $E'(d',\beta_0z)$ with $d'\in\lbrace\langle XE\rangle,k'\vee\langle XE\rangle\rbrace$. By (1) for $\beta^{-1}$ and $\beta t$, the pair $XE$ packs into $\gamma f$. Applying $\gamma^{-1}$, we see that the pair of $b$ packs into $f$, hence into $S$. This contradicts Theorem 9.68 (b).

(3) is (2) together with Theorem 9.77. $\square$

Theorem 9.82 is used here for the interval $[\hat0,u]$ and not only for $P$. This is why it is stated for all reduced sum-free intervals.

**Theorem 9.84 (the interval determines the diagram).** Conjecture 9.39 is true in every rank: if $(W,y)$ and $(W',y')$ are reduced and sum-free and $[W,y]\cong[W',y']$, then the diagrams $\mathcal Q(W,y)$ and $\mathcal Q(W',y')$ are isomorphic.

*Proof.* Let $\beta$ move the mark of $t$, and let $\sigma$ exchange $m(t)$ and $b$. By Theorem 9.83, (M) and (N) hold. By Proposition 9.71 (3), $\tau_\sigma$ is an automorphism. This is (TW), and Theorem 9.67 gives the result. In the notation used there: $\beta\tau_\sigma$ does not move the mark of $t$ and moves the same other marks as $\beta$ (Theorem 9.66). After finitely many steps we have an isomorphism that moves no mark, and it lifts to the diagrams by Theorem 9.49. $\square$

One point in the proof of Proposition 9.71 (2), (3) should be explicit. For a cover $u<u'$ one chooses representatives $f\preceq g$ and a realization $R\succeq g$, and one splits $f$ and $g$ into a part below $A_t$ or $B_t$ and a residual part. The packing of $f$ into $R$ must be the composition of the packings of $f$ into $g$ and of $g$ into $R$. Then the parts of $f$ pack into the corresponding parts of $g$.

The theorem says that *some* isomorphism lifts. It does not say that every isomorphism lifts; $\Delta$ itself has automorphisms that do not.

**What Theorem 9.84 depends on.** The proof is not in Lean, and no human has checked it. It was written by AI systems and refereed by AI systems. The steps 9.76–9.83 are arguments by hand, but they use the following results.

| result | used for | status |
|---|---|---|
| Lemmas 1.1, 2.5 | comparison of content and sums | Lemma 1.1 in Lean; Lemma 2.5 by hand |
| Theorem 9.27, Proposition 9.40 | elements of type $\Delta$, lower intervals | by hand |
| Theorem 9.30, Proposition 9.43 (rank four) | Theorems 9.49, 9.51, 9.63, Proposition 9.60 | **computer-assisted** (8,144 rank-four enriched types; five exceptional classes in rank four, together with $\Delta$ in rank three) |
| Theorem 9.49 (marks and lifts), [`lifting.md`](lifting.md) | last step of 9.84; base of 9.63 | by hand with four finite checks; uses Theorem 4.1 and 9.43, which are **computer-assisted** |
| Theorem 9.51 (protected marks) | a moved mark is unprotected | (a) by hand, (b) **computer-assisted** |
| Proposition 9.60 ((U1)–(U3)) | everywhere | **computer-assisted** (rank-four types) |
| Theorem 9.63 (lifting one branch), [`branch.md`](branch.md) | everywhere | by hand; the ranks at most four are a **finite table**, recomputed by a second program |
| Theorem 9.64 (coordinates), [`branch.md`](branch.md) | everywhere | by hand, from 9.63 and one finite statement on the class $C_5$ |
| Theorems 9.66, 9.67, 9.68, Proposition 9.71 | (TW) $\Rightarrow$ conjecture; outer pairs beside $t$; twists | by hand |
| [P5, Theorem 1.2] (isomorphisms of normal forms) | Lemma 9.81 | by hand with a finite computation; also in Lean (`theorem12'`) |
| [P5, Proposition 3.7] (local isomorphisms) | Lemma 9.81 | by hand with a finite computation; also in Lean (`localIso_deg2`, `localIso_deg3_iff`) |
| [P5, Theorem 5.2, Lemma 5.3, Proposition 5.5] (normalization) | Lemma 9.81 | in Lean (`ruleR2`, `lower_interval_tfae`, `iic_iso_normalForm`) as statements that the intervals are isomorphic |
| [P5, Lemma 5.1] (the explicit form of these isomorphisms) | Lemma 9.81 | **by hand**; only the packing step is in Lean |

The enumerations of ranks five, six and seven (Theorems 9.45, 9.54, 9.61) are not used. For these ranks Theorem 9.84 is a second proof, which shares with the first one the results on rank four and Theorems 9.49 and 9.51.

**Corollary 9.85.** (1) Let $t$ be unprotected, $b\ne m(t)$ an outer atom of $t$ and $\sigma$ the exchange of $m(t)$ and $b$. The following are equivalent: (i) there is an isomorphism $\beta$ from $P$ to a reduced sum-free interval with $\beta(b)=m'(\beta t)$; (ii) some automorphism of $P$ fixes $t$ and maps $m(t)$ to $b$; (iii) (M) and (N) hold for $t$ and $b$; (iv) $\tau_\sigma$ is an automorphism of $P$.
(2) Every isomorphism $\beta$ of reduced sum-free intervals is a composition $\beta=\beta_0\tau_n\cdots\tau_1$, where $\tau_1,\ldots,\tau_n$ are exchange twists at different elements of type $\Delta$ and $\beta_0$ lifts to the diagrams.
(3) Every isomorphism of sum-free intervals preserves the number of representatives of every element. In particular it preserves the number of realizations.

*Proof.* (1) (i) $\Rightarrow$ (iii): $\beta$ moves the mark of $t$, because $\beta(m(t))\ne\beta(b)$. Apply Theorem 9.83 (3). (iii) $\Rightarrow$ (iv) is Proposition 9.71 (3). (iv) $\Rightarrow$ (ii): $\tau_\sigma$ fixes $t$ and maps $m(t)$ to $b$. (ii) $\Rightarrow$ (i): if $\alpha$ is such an automorphism, take $\beta=\alpha^{-1}$. (2) In the proof of Theorem 9.84, each step replaces $\beta$ by $\beta\tau$ with $\tau^2=\mathrm{id}$ and corrects one mark without moving another. (3) follows from Proposition 9.40 and Theorem 9.84, applied to the reduced presentations of corresponding lower intervals. $\square$

So the equivalences of Observations 9.70 and 9.72 hold in every rank.

**Proposition 9.86 (what holds without Theorem 9.82) [A19, 5.1, 5.2, 6.2, 6.3].** Let $\beta$ move the mark of $t$ and $b=\beta^{-1}(m'(\beta t))$. The following statements have proofs that do not use Lemma 9.81 or Theorem 9.82.
(1) If $q(f)=E(m,z)$, then $xe$ is a member of $f$.
(2) No representative of an element $E(m,z)$ or $E(b,z)$ packs into a realization beside $t$.
(3) If a $\beta$-admissible family $f$ represents $E(d,z)$ with $d\in L_m\cup L_b$ and packs into a realization beside $t$, then every realization into which its lift packs is beside $\beta t$.
(4) If $f$ represents $E(k\vee m,z)$ and packs into a realization beside $t$, then there are a $\beta$-admissible representative $\hat f$ of the same element and a representative $g$ of $u=E(t,z)$ such that $g$ is a $\beta$-admissible realization of the presentation of $[\hat0,u]$ beside $t$, and $g$ arises from $\hat f$ by attaching $c$ to a member with the sum $2c$.

The proofs are in [`tw.md`](tw.md), Section 2. Statement (1) is stronger than Theorem 9.83 (1) for $d=m$, where $xe$ only packs into $f$. By Theorem 9.83 the hypotheses of (3) and (4) are never satisfied. We record (3) and (4) because together with (2) and Theorem 9.77 they show, without the normal forms of [P5], that (TW′) for all intervals is equivalent to (K) for all intervals. So the only place where the classification of [P5] enters after Theorem 9.64 is the case $J=K$ of (K).

**Examples 9.87 (the two cases of Theorem 9.82).** In both examples a realization beside $t$ has a class $cK$ with $\sigma(K)=2c$, but neither $xe$ nor $ccc$ packs into any realization beside $t$. So Theorems 9.68 (a) and 9.79 do not apply. Theorem 9.82 shows that no isomorphism moves the mark. In both cases $(c,x,e)=(60,44,76)$, the element $t$ is unprotected, and the interval is reduced and sum-free.

(a) *$J\ne K$ (700 elements, rank eight)* [A19, Section 8]. Let
$$W=\lbrace40^3,44,51,60^3,69,76,980,1000,1005,1025\rbrace,\qquad y=\lbrace120,180,1056,1060,1065,1069\rbrace.$$
There are four realizations: $A_t\uplus F_0$, $B_t\uplus F_0$, $\lbrace cJ,K\rbrace\uplus H$ and $\lbrace J,cK\rbrace\uplus H$ with $J=\lbrace51,69\rbrace$, $K=\lbrace40,40,40\rbrace$ and
$$F_0=\lbrace\lbrace40,40,980\rbrace,\lbrace40,1025\rbrace,\lbrace51,1005\rbrace,\lbrace69,1000\rbrace\rbrace,\quad H=\lbrace\lbrace44,1025\rbrace,\lbrace60,1000\rbrace,\lbrace60,1005\rbrace,\lbrace76,980\rbrace\rbrace.$$
The diagram has 750 families. The map $E$ is injective (352 pairs $(d,z)$), so (M) holds for both choices of $b$. The only elements of $\mathrm{im}\,E$ with a representative below a realization beside $t$ are $E(\hat0,\hat0)$, $E(\hat0,\langle40,40\rangle)$, $E(k\vee m,\hat1)$ and $E(t,\hat1)$. So (N) fails only at $E(k\vee m,\hat1)$.

(b) *$J=K$ (1,868 elements, rank nine)* [A20, 9.2]. Let
$$W=\lbrace31^2,40^2,44,49^2,60^3,76,975,1000,1002,1004\rbrace,\qquad y=\lbrace120,180,1044,1051,1062,1064\rbrace.$$
There are three realizations: $A_t\uplus F_0$, $B_t\uplus F_0$ and $\lbrace J,cJ\rbrace\uplus H$ with $J=\lbrace31,40,49\rbrace$ and
$$F_0=\lbrace\lbrace31,31,1000\rbrace,\lbrace40,49,975\rbrace,\lbrace40,1004\rbrace,\lbrace49,1002\rbrace\rbrace,\quad H=\lbrace\lbrace44,1000\rbrace,\lbrace60,1002\rbrace,\lbrace60,1004\rbrace,\lbrace76,975\rbrace\rbrace.$$
The diagram has 1,950 families. There is only one realization beside $t$.

The numbers of realizations, families and elements were computed by Codex and again by Claude, with separate programs. We do not claim that the examples are the smallest ones.

**Observation 9.88 (computed; checks of the theorems above).** These computations are not used in the proofs.

(a) *Ranks five and six, complete lists.* We call $t$ *movable* if some automorphism of $P$ fixes $t$ and moves its mark. One program.

| | rank five | rank six |
|---|---|---|
| unprotected $t$ / movable | 235 / 157 | 18,729 / 5,566 |
| another unprotected core with the same centre (Lemma 9.78): movable $t$ / other $t$ | 0 / 22 | 0 / 4,024 |
| $ccc$ packs into a realization beside $t$ (Theorem 9.79): movable / other | 0 / 24 | 0 / 4,613 |
| a class with the sum $3c$ containing $c$ beside $t$ (Theorem 9.82): movable / other | 0 / 40 | 0 / 6,689 |
| representatives of elements $E(m,z)$ without the member $xe$, movable $t$ (Proposition 9.86 (1)) | 0 of 624 | 0 of 47,767 |

The exclusions therefore occur often, and never for a movable $t$.

(b) *Rank seven, three samples.* The equivalence of Observation 9.72 was tested for 47,492 unprotected elements $t$, using one presentation for each of 32,227 types, giving 94,984 pairs $(t,b)$ with $b\ne m(t)$. There was no exception.

| | (M) and (N) | only (M) | only (N) | neither |
|---|---|---|---|---|
| in the orbit of $m(t)$ | 1,892 | 0 | 0 | 0 |
| not in the orbit | 0 | 92,688 | 4 | 400 |

**These are biased samples, not a census of rank seven.** The three parts contain 2,000, 183 and 30,102 distinct types. The first two are disjoint; their intersections with the third contain 11 and 47 types, respectively. Thus their union contains 32,227 types. The first part contains all 2,296 unprotected elements of the earlier 2,000-type sample. The third part was selected from types with at least two candidate $\Delta$-cores and supplies most pairs. Of its 30,321 selected rows, 95 were not run. One program computed the conditions and orbits; on the first part its orbits agree with an earlier program.

(c) *Lemma 9.81.* Codex enumerated all isomorphisms from ${\downarrow}R$ for 39 families $R$ (up to 3,560 families below $R$); all 221 assignments satisfy the lemma. A separate program of Claude found 144 isomorphisms from the realization $\lbrace J,cJ\rbrace\uplus H$ of Example 9.87 (b) (992 families below it) to a relabelled family, and all satisfy it. In the excluded case $J=aa$ both programs find isomorphisms that violate the conclusion.

**Remark 9.89 (what is left).** Conjecture 9.39 is settled, subject to the reliability of the proofs and computations listed after Theorem 9.84. The following is not settled. (a) Which moves connect all presentations with isomorphic diagrams (Question 9.35, Remark 9.59) is not answered: Theorem 9.84 concerns the invariant and not the moves. (b) The proofs depend on the computer-assisted classification in rank four; we have no proof of Proposition 9.60 or of the base of Theorem 9.63 without it. (c) Nothing after Theorem 5.2 of this paper is in Lean. A formalization would have to include the rank-four classification, or replace it.


**Checks.** The counts in 9.5–9.7 were recomputed by the referee with its own programs (`../../scripts/general-intervals/referee271/`): sizes 11, 17, 23, 29 and 6 automorphisms for $k\le3$ and three choices of $(a,b,c)$; 72 automorphisms, all from local gluings; 4 automorphisms, 2 preserving simple elements. The referee also found (C3) in all 73,077 cases with (C1) and (C2) among values 1 to 5, at most 10 blocks and $|y|\le6$ (`c3check.py 5 10 6`), and equality of the numbers of automorphisms and local gluings in 770 intervals of the kind of Theorem 9.6 (`thm5check.py 14`). For Theorem 9.9 the second referee compared automorphisms with local gluings in 725 intervals of rank four (values 1 to 8, exhaustive; 704 with a pair shared by two realizations, 244 with a repeated pair), 882 and 422 further intervals of ranks four and five, and 9,681 isomorphic pairs of different intervals, without a mismatch (`../../scripts/general-intervals/referee272/`). For 9.13 and 9.14 the third referee enumerated all five-block intervals of the kind of Theorem 9.13 with two realizations for values 1 to 12 (451, 287, 206, 26, 53 of types A to E) and in $\mathbb N^2$ with coordinates at most 3 (1,137, 486, 221, 18, 39), with the numbers of the table in every case and a local gluing between any two isomorphic ones, and recomputed Example 9.14 (`../../scripts/general-intervals/referee273/`). For Theorem 9.17 the fourth referee tested every isomorphism with 1 and 2 in four exhaustive ranges (for instance values 1 to 7, at most 7 blocks: 9,458 intervals, of which 7,504 have a class of four or more elements; 28,240 automorphisms and 55,854 isomorphisms between different intervals), all induced by local gluings, and recomputed the 69 types of Remark 9.19 (`../../scripts/general-intervals/referee274/`). For Example 9.20, three programs written independently (by the instance that found it, by the coordinating instance and by Codex) agree on the realizations, on $|M|$ (556 for $(W,y)$, 554 for $F_1$ and $F_2$), on (C1)–(C3) for all candidates, on the 15, 31 and 31 splittings with (P1), and on the numbers of elements of ranks 1 to 3; the absence of a local gluing was found by a colour refinement on $M$ in two of them and by the invariant of item 5 and a direct search in [A5]. The 27-block example was recomputed by the coordinating instance (`order_example.py 27`). For Theorem 9.24 the sixth referee checked the four local maps of the proof (9, 49, 25 and 144 comparisons), and for all 3,349 groups with (C1) and (C2) in the 18,014 reduced sum-free intervals with values 1 to 5 and 3 to 9 blocks found (C3), equal numbers of realizations, equal numbers of elements and an isomorphism of the intervals; in this range (C3) cannot fail (Corollary 9.2), so the other direction was checked only in Examples 9.8, 9.16, 9.20 and the 26-block example. For Theorem 9.25 it checked 19,270 splittings by Proposition 2.6 (`../../scripts/general-intervals/referee276/`). For Theorem 9.27 three programs written independently enumerated all reduced sum-free intervals of rank at most three in a range and counted isomorphism types by the incidences of atoms and coatoms: the coordinating instance for values 1 to 8 (`rank3_census.py 8`: 36, 642 and 7,141 intervals of ranks 1, 2, 3, of which 193 with two realizations), the seventh referee for values 1 to 10 (55, 1,485 and 25,029; 582) and in $\mathbb N^2$ with coordinates at most 2 (36, 687 and 8,860; 114), and [A7] for values 1 to 8 and 11 to 18; every run gives 1, 3 and 15 types with the table of Theorem 9.27, at most two realizations and $|D|=|[W,y]|+\rho-1$. The referee also found by brute force a local gluing between every interval with two realizations and a fixed one of its type (577 and 109 cases; `../../scripts/general-intervals/referee277/`). The exhaustiveness of the table for all values rests on the proof, not on these ranges. For Theorem 9.30 three programs written independently enumerated the reduced sum-free intervals of rank four with values 1 to 8 and found 57,218 intervals in 145 isomorphism classes (the coordinating instance, `rank4_census.py 1 8`; the eighth referee; [A8]); for values 1 to 12 the referee and [A8] both find 1,195,333 intervals in 162 classes (the class not reached is that of $(\lbrace1,4,6,11,13,16\rbrace,\lbrace17,34\rbrace)$, with three realizations), and the referee for six blocks and values 1 to 20 finds 1,444,008 intervals in the 83 classes of the table. In the referee's runs every interval that is not value-injective has a local gluing, verified against Definition 1.2, to a fixed interval of its class (4,307, 75,152 and 172,884 cases), no class mixes the two kinds, and no element of rank three has more than two representatives (`../../scripts/general-intervals/referee278/`). No type outside the list of 8,144 appeared; these ranges are bounded and do not replace the completeness proof. For Theorem 9.33 and Proposition 9.34 the coordinating instance (`rank5_examples.py`) and the ninth referee (`../../scripts/general-intervals/referee279/`), with programs written independently from the definitions, recomputed for the seven pairs the realizations, sum-freeness, $|M|$ (10, 8, 11, 11, 9, 12, 10), $|D|$ (47, 55, 63), the numbers of elements (46, 54, 62) and of elements of each rank, that only the top has two representatives, and the isomorphisms within the three classes by an isomorphism test; the referee also built $H(X,X)$, $H(X,Y)$, $H(Y,Y)$ and found them isomorphic to the intervals, and found no bijection of the sets of groups preserving sizes and inclusions for any two of the pairs in a class. Both recomputed $P$ and $Q$ of Proposition 9.34. For Proposition 9.43 the eleventh referee recomputed the six classes (numbers of automorphisms and of lifts as in the table) and found in exhaustive ranges (rank three, values 1 to 12: 71,319 pairs; rank four, values 1 to 9: 137,522 pairs in 153 of the 163 classes) exactly these classes with an automorphism that does not lift, no disagreement between lifting and preserving marks on 30,882 and 44,530 automorphisms, and one lift over the identity for all 11,675 pairs that are not value-injective; for Proposition 9.40 it tested rank five with values 1 to 6 (33,423 pairs, 802 classes; all automorphisms of representatives and one isomorphism per member; `../../scripts/general-intervals/referee281/`). For item 3 of Theorem 9.30, [R12] enumerated the enriched types with its own programs (exact simplex method, every call compared with Fourier–Motzkin elimination; types computed by brute force from integer witnesses): 40, 727, 3,837 and 3,540 types for 5 to 8 blocks, the brute-force types of the 8,144 witnesses of [A8] being exactly these; 163 isomorphism classes; and among all 3,968,912 sum-free pairs with values 1 to 14 and 5 to 8 blocks no type outside the list (`../../scripts/general-intervals/referee282/`).

**Reference.** [P5] *Intervals in the factorization posets*, `../intervals/paper.md`, version 11 or later.
