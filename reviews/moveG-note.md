# A common form of the moves (N\*) and (B′): rewriting in normal form, then units

Status: **not refereed.** 2026-12-24. Notes towards Question 9.35, continuing `moves25b.md`, which was under review (ANS-354) and is not changed here. Proofs are by hand (Sections 1–3). Computations are in Section 4, with programs in `moveG/` (of these, `combo.py`, `cfull.py` and their libraries are in [`v26/moves-R/`](../scripts/general-intervals/v26/moves-R/)).

References: [P5] = `papers/intervals/paper.md`; moves.md = `papers/general-intervals/moves.md` (Definitions 19.1, 19.2, Theorem 19.3); "Lemma 6.3" etc. refer to `moves25b.md`.

## 0. Summary

- **What the conditions mean (Section 1).** Condition (A) of move (N\*) says exactly that, in each realization $R$ having $g$ as a class, the normal form of [P5, Definition 1.0′] rewrites the class $g$. For $u^3$, $u^3v$ this is step (1), rule R2 with $k=3$; for $uuv$ it is step (2). The map $e_X$ performs these rewritings simultaneously, for the classes in $X$, in every branch.
- **A fifth shape (Section 1, proved).** Rule R2 with $k=4$ and $\varepsilon=0$, that is $u^4\to\lbrace u^2,u^3\rbrace$, is also member by member. It can be added to (N\*) without changing any proof except for a few lines. With it, the six random pairs of `moves25b.md` Section 7.3, which were joined only by (B′), are joined by a single move (N\*). R2 with $k=4$, $\varepsilon=1$ ($u^4v$) cannot be added: its isomorphism is not member by member.
- **The common form (Section 2, proved).** Move (R): rewrite with $e_X$ (open part), then apply a move (B′) to the *rewritten* systems of realizations (closed part), then decode. (N\*) is the case without units, and (B′) the case $X=X'=\varnothing$. Theorem 2.3: a move (R) gives an isomorphism of the diagrams, and so of the intervals, preserving the marks. The proof composes Lemma 6.4 with Steps 1–4 of the proof of Theorem 19.3, which use only packing and overlap.
- **Why two layers are needed (Section 3).** A rewriting can be applied in a branch whose subgroups are also seen by other branches only if it is member by member (Remark 3.1). The non-member-by-member isomorphisms of [P5] are R2 for $u^4v$ and the automorphisms of the nine exceptional components. They can be used only where nothing is shared, which is what (U1) of a unit says. Lemma 3.2: a unit of the original pair that contains no class of $X$ is a unit of the rewritten system. So (R) contains "(N\*) and (B′) at the same time on separate parts". It also allows units that exist only after rewriting.
- **Computations (Section 4).** Random tests of the new shape found no exceptions. In 132 random pairs with isomorphic diagrams that are not joined by a local gluing, every pair is joined by a single (N\*) or (B′). At the level of single isomorphisms, 8 isomorphisms are moves (R) but neither (N\*) nor (B′). Example 4.1 shows one of them. I found no *pair* that needs (R).

## 1. The open part: simultaneous rewriting in normal form

Recall [P5, Definition 1.0′].

- Step (1) replaces a member $T=u^kv^\varepsilon$, with $k\in\lbrace3,4\rbrace$, by $\lbrace u^2,u^{k-1}v^\varepsilon\rbrace$ if every other member $C$ has $C_u\le1$.
- Step (2) replaces a member $u^2v$ that is adjacent to no other member (shares no degree-two monomial with it) by $\lbrace u^2,uv\rbrace$.

Each single step gives an isomorphism of lower intervals [P5, Theorem 5.2, Lemma 5.3].

**Remark 1.1 ((A) is "the normal form rewrites $g$ in $R$").** Let $g$ be a class of a realization $R$.

- For $g$ of shape T3a, T3b, T4a, condition (A) of Definition 6.1 (every other class of $R$ contains the apex at most once) is the hypothesis of step (1).
- For $g=uuv$ (T2), (A) says that every other class contains $u$ at most once and has at most one element in common with $g$. This is "adjacent to no other class": a class $C$ is adjacent to $uuv$ if and only if it contains $uu$ or $uv$.

So $e_X$, restricted to the branch of $R$, applies the normal-form steps to the classes in $R\cap X$ and leaves all other classes alone. The steps for different classes do not interfere (Lemma 6.4, part 3). Conditions (N2), (N3), (B) make the result independent of the branch: a group in $X$ occurs only as a class, or as $uuu$ inside $uuuv$ (N2). Its rewriting is therefore the same in every branch where it occurs. And the rewritten families are not families of $D$ (B), so they can be decoded.

**Definition 1.2 (shape T4a).** Add to Definition 2.1 the shape T4a: $g=uuuu$, apex $u$, $\varepsilon(g)=\lbrace uu,uuu\rbrace$ (step (1) with $k=4$, $\varepsilon=0$). Admissible\* sets may contain groups of shape T4a, with (A), (B), (N2) as in Definition 6.1. (N2) is unchanged; its exception concerns only $uuu$ inside $uuuv$. In particular, if $u^4\in X$ is a class, then $uuu\notin X$.

**Proposition 1.3.** Lemmas 6.3, 6.4, Theorem 6.5 and Proposition 6.6 hold with shape T4a allowed.

*Proof.* Only the places that list shapes have to be checked.

- *Lemma 6.3.* An expansion determines the group. $\lbrace uu,uuu\rbrace$ is a family of a type different from the other three, and the group is the sum minus one copy of $u$.
- *Lemma 6.4, part 2.* The subgroups of $uu$ and $uuu$ are $uu$ and $uuu$. Neither is in $X$: $uu$ is not expandable, and $uuu\in X$ would violate (N2) at the class $u^4$.
- *Lemma 6.4, part 3.* By (A), every other member contains $u$ at most once, so $u^4$ and the members of $\varepsilon(u^4)$ are adjacent to no other member. They form separate components, as for T3a [P5, proof of Theorem 5.2, case $\varepsilon=0$].
  - The map ${\downarrow}\langle u^4\rangle\to{\downarrow}\langle u^2,u^3\rangle$ that replaces the member $u^4$ by $u^2,u^3$ and fixes everything else is an isomorphism. Both posets have five elements: $\varnothing<\langle u^2\rangle$, then $\langle u^3\rangle$ and $\langle u^2,u^2\rangle$, both below the top. The map sends top to top and fixes the rest. (It is one of the two isomorphisms counted in [P5, Theorem 5.2].)
  - The map $E_j$ for T4a replaces only the member $u^4$. It commutes with the other $E_i$ for the same reason as before.
- *Theorem 6.5, part (a) of Theorem 4.2.* The proper subgroups of $C=u^4$ outside $X$ are $uu$ and $uuu$. Each divides a member of $\varepsilon(C)$.
- *Proposition 6.6.* The proof of (N2) for $X_0$ uses (N2) for the witnessing set $Y$, which forbids $uuu\in Y$ below a class $u^4$, and $X_0\subseteq Y$. $\square$

**Remark 1.4 ($u^4v$ is not possible).** For $T=u^4v$ the only isomorphism ${\downarrow}\langle u^4v\rangle\to{\downarrow}\langle u^2,u^3v\rangle$ maps $\langle u^2,u^2v\rangle$ to $\langle u^3v\rangle$ and $\langle u^3v\rangle$ to $\langle u^2,u^2v\rangle$ [P5, Theorem 5.2]. The replacement of members alone would fix both. Read as a move, the group $u^3v$ of the source goes to a family of two members, and the group $u^3v$ of the target comes from one. The target $u^3v$ is a member of $\langle u^2,u^3v\rangle$, whose other member $u^2$ contains the apex twice. So (A) fails on the target side.

## 2. The common form

For an admissible\* set $X$, the *rewritten system* $\Sigma_X$ consists of:

- the families $e_X(R)$, one for each realization $R$, called its realizations;
- the families $e_X(D)=\bigcup_R{\downarrow}e_X(R)$;
- the groups $M_X$ occurring in them, a subset of $M\setminus X$ (Lemma 6.4, part 2);
- the equivalence $e_X(f)\approx e_X(g):\iff f\approx g$.

By Lemmas 6.3 and 6.4, $e_X\colon D\to e_X(D)$ is an order isomorphism. It is bijective, and if $e_X(f)\preceq e_X(g)$, choose $R$ with $g\preceq R$. Then both lie in ${\downarrow}e_X(R)$, and part 3 of Lemma 6.4 gives $f\preceq g$.

**Definition 2.1 (units of a rewritten system).** As moves.md Definition 19.1, with "classes of a realization" replaced by "members of $e_X(R)$", $D$ by $e_X(D)$, and $\approx$ by the transported equivalence. Systems of units, $M^K_X$ and $f^K$ are defined as there.

**Definition 2.2 (move (R)).** Let $X$, $X'$ be admissible\* (shapes T2, T3a, T3b, T4a) for $(W,y)$ and $(W',y')$. Let $U_1,\dots,U_s$ and $U'_1,\dots,U'_s$ be systems of units of $\Sigma_X$ and $\Sigma'_{X'}$. Let $a_j$ be order isomorphisms $\lbrace k\preceq U_j\rbrace\to\lbrace k\preceq U'_j\rbrace$, and $\psi\colon M_X^K\to M'^K_{X'}$ a bijection, such that (a), (b), (c) of moves.md Definition 19.2 hold for the rewritten systems. Put
$$\Phi(k)=\psi(k^K)+\sum_j a_j(k|_{U_j})\quad(k\in e_X(D)),\qquad \alpha=c_{X'}\circ\Phi\circ e_X .$$
With $s=0$ this is a move (N\*). With $X=X'=\varnothing$ it is a move (B′).

**Theorem 2.3.** For a move (R), $\alpha\colon D\to D'$ is an isomorphism of the diagrams. Hence the intervals are isomorphic by an isomorphism that preserves all marks.

*Proof.* $e_X$ and $e_{X'}$ are order isomorphisms onto $e_X(D)$ and $e_{X'}(D')$, and they preserve the equivalences by definition. So it is enough that $\Phi$ is an order isomorphism $e_X(D)\to e_{X'}(D')$ that preserves the equivalence.

Steps 1–3 of the proof of moves.md Theorem 19.3 use the following:

- every family lies below a realization;
- packing a family into a member;
- overlap of members;
- (U1), (a), (b).

They do not use values or the pair $(W,y)$. So they hold verbatim for $\Sigma_X$ and $\Sigma'_{X'}$: $\Phi$ is an order isomorphism mapping $e_X(R)$ to the corresponding $e_{X'}(R')$.

Step 4 uses that equivalent families are both realizations or both not, and (U2) and (c). The realizations of $\Sigma_X$ are the maximal elements $e_X(R)$. A family equivalent to a realization is a realization, in $D$ and therefore in $\Sigma_X$. So Step 4 holds as well.

Marks: Theorem 9.49, as in Theorem 3.4. $\square$

A move (R) is again defined by finite conditions: (A), (B), (N2), (N3) on groups and realizations, and (U1), (U2), (a), (b), (c) on the finite rewritten systems.

## 3. Why the two layers cannot be merged

**Remark 3.1 (shared groups force member-by-member rewriting).** Let $\alpha$ be an isomorphism of diagrams and $h$ a group with $\lbrace h\rbrace\preceq R$ and $\lbrace h\rbrace\preceq S$. Then $\alpha\langle h\rangle$ is one element, which lies in both branches. So, if a rewriting of a class of $R$ changes elements built from groups that also occur in other branches, it must change them in the same way there.

- For the rewritings T2–T4a the elements built from proper subgroups are unchanged. Only the class itself is replaced (Lemma 6.4).
- For $u^4v$ the element $\langle u^2,u^2v\rangle$ is changed into $\langle u^3v\rangle$ (Remark 1.4).
- For the exceptional automorphism of ${\downarrow}\langle u^4,u^2\rangle$ [P5, Example 6.1], $\langle u^3,u^2\rangle$ is changed into $\langle u^4\rangle$.

If such an element also occurs in a branch that does not contain the class, the two branches disagree, unless that branch is changed in the same way by another rewriting. (U1) excludes this situation. That is why these isomorphisms occur only inside units.

The case $\langle u^4,u^2\rangle$ also fails (B) as an expansion: $\varepsilon(u^4)=\lbrace u^2,u^3\rbrace$ packs into $\langle u^4,u^2\rangle$. So it cannot be decoded. This is the same obstruction in another form.

**Lemma 3.2 (units survive rewriting).** Let $X$ be admissible\* and $U$ a unit of $(W,y)$ (moves.md Definition 19.1) none of whose classes is in $X$. Then $U$ is a unit of $\Sigma_X$, and $e_X(f)|_U=f|_U$ for $f\in D$. Conversely, a unit of $\Sigma_X$ whose members are classes of realizations not in $X$ is a unit of $(W,y)$.

*Proof.* We first show an *overlap fact*: if a class $C$ of some realization overlaps $g\in X$, then $C$ overlaps a member of $\varepsilon(g)$. A common part of two elements of $g$ is $uu$ or $uv$ ($g=uuv$, contained in a member of $\varepsilon(g)$); $uu$ ($g=uuu$, $u^4$); or $uu$ or $uv$ (in $uuv$) for $g=uuuv$.

*(U1) for $\Sigma_X$.* Let $R$ be a realization.

- If $U\subseteq R$, then $U\subseteq e_X(R)$, since the classes of $U$ are not in $X$. The other members of $e_X(R)$ are subgroups of the other classes of $R$, so they do not overlap $U$.
- If no class of $R$ overlaps $U$, then no member of $e_X(R)$ does.

*Restrictions.* A member $p\in\varepsilon(g)$ of $e_X(f)$, $g\in X$, cannot lie in a class $E$ of $U$. Otherwise $g$, a class of some realization $S$, overlaps $E$. By (U1), $U\subseteq S$ and $g\in U$, which contradicts the choice of $U$. Hence $e_X(f)|_U=f|_U$, and (U2) carries over.

*Converse.* Let $C$, a class of $S$, overlap a class of $U$. If $C\notin X$, then $C$ is a member of $e_X(S)$, so $U\subseteq e_X(S)$, hence $U\subseteq S$. If $C\in X$, a member of $\varepsilon(C)$ overlaps $U$ (overlap fact), so $U\subseteq e_X(S)$, and this member is in $e_X(S)-U$, against (U1). The rest is as above. $\square$

So a move (N\*) with sets $X,X'$ and a move (B′) whose units avoid $X$ (and their images) can be performed as one move (R). In addition, $\Sigma_X$ may have units that contain members of expansions. Example 4.1 needs such a unit: $\lbrace uu,uuu\rbrace=\varepsilon(u^4)$.

**Remark 3.3 (relation to [P5, Theorem 1.2]).** On each branch, an isomorphism of diagrams is an isomorphism ${\downarrow}R\to{\downarrow}R'$. By [P5, Theorem 1.2], after the normal forms it is a gluing composed with automorphisms of exceptional components. Move (R) takes the part "normal form" from the steps T2–T4a, done in all branches at once, plus anything inside units. It takes the gluing from $\psi$, and the exceptional automorphisms and R2 for $u^4v$ only inside units. Whether every isomorphism of diagrams is a *composition* of moves (R), (i)–(iv), is exactly the open question. Section 4 found no counterexample among pairs.

## 4. Computations [not refereed]

Programs in `moveG/`. `moveN.py` there is the checker of `moves25b/` with shape T4a added (and the exception of (N2) restricted to classes of shape T3b). `combo.py` tests a given isomorphism of diagrams for: (N\*), (B′), and (R). For (B′) and (R), the units used are the smallest units containing the groups that are not mapped to groups. Then it checks that the formula $\Phi(k)=\psi(k^K)+\sum a_j(k|_{U_j})$ holds on all families and that the image units are units. For (R), $X$ is the largest admissible\* subset of the canonical set. These tests are sufficient, not complete: a negative answer for (B′) or (R) is not a proof.

1. **Shape T4a, random tests** (`randG.py`, reduced sum-free pairs, generator with groups $u^4$; output above in the session, counts summed over two runs each).
   - Lemmas 6.3/6.4 with T4a: 3,856 admissible\* sets (1,263 containing a group $u^4$), no failure. Controls: without (A)/(B), 2,247 sets, all fail injectivity; without (N2), 2,137, all fail the branch isomorphism.
   - Isomorphisms between random pairs: 5,203 isomorphisms whose canonical sets are admissible\* and contain $u^4$. All are of expansion form. No isomorphism that fails (A), (B) or (N2) was of expansion form (6,113 and 46,476).
2. **The six pairs of `moves25b.md` Section 7.3** (`u4.py`): each is now joined by a single move (N\*) with one group $u^4$ in $X$ or $X'$.
3. **Random pairs** (`search3.py`, two runs of about 4 minutes, at most 10 or 11 elements in $W$, at least two realizations): 132 pairs with isomorphic diagrams not joined by a local gluing. In every pair some isomorphism is a single (N\*), and in 130 of them some isomorphism is also a single (B′). Over all 425 isomorphisms tested:

| (N\*) | (B′) | (R) only | none of the three |
|---|---|---|---|
| 346 | 361 | 8 | 20 |

The 20 "none" fail (N2) (for example $X_0=\lbrace10{\cdot}10{\cdot}11\rbrace$ below the class $10{\cdot}10{\cdot}10{\cdot}11$), and their pairs are joined by other isomorphisms. (`search2.py`, with three or more realizations, found too few pairs to count.)

**Example 4.1 (an isomorphism that is a move (R) but neither (N\*) nor (B′)).** Let
$$W=\lbrace27,30^2,33^2,37^4\rbrace,\ y=\lbrace60,93,148\rbrace,\qquad W'=\lbrace1^5,6,8^2,10^2\rbrace,\ y'=\lbrace2,3,16,26\rbrace.$$
Realizations:

- $\lbrace27{\cdot}33,\ 30{\cdot}30{\cdot}33,\ 37^4\rbrace$ and $\lbrace27{\cdot}33{\cdot}33,\ 30{\cdot}30,\ 37^4\rbrace$;
- $\lbrace1{\cdot}1,\ 1{\cdot}1{\cdot}1,\ 6{\cdot}10,\ 8{\cdot}8{\cdot}10\rbrace$ and $\lbrace1{\cdot}1,\ 1{\cdot}1{\cdot}1,\ 6{\cdot}10{\cdot}10,\ 8{\cdot}8\rbrace$.

For one isomorphism the canonical sets are $X_0=\lbrace27{\cdot}33{\cdot}33,\ 30{\cdot}30{\cdot}33,\ 37^3,\ 37^4\rbrace$ and $X_0'=\lbrace1^3,\ 6{\cdot}10{\cdot}10,\ 8{\cdot}8{\cdot}10\rbrace$.

- *Not (N\*):* $37^3\in X_0$ lies below the class $37^4$, against (N2).
- *Not (B′):* the class $27{\cdot}33{\cdot}33$ overlaps $27{\cdot}33$, so it lies in no unit.
- *A move (R):* take $X=\lbrace27{\cdot}33{\cdot}33,\ 30{\cdot}30{\cdot}33,\ 37^4\rbrace$ and $X'=\lbrace6{\cdot}10{\cdot}10,\ 8{\cdot}8{\cdot}10\rbrace$, with the single unit $\lbrace37{\cdot}37,\ 37{\cdot}37{\cdot}37\rbrace=\varepsilon(37^4)$ of $\Sigma_X$. Its image is $\lbrace1{\cdot}1,\ 1{\cdot}1{\cdot}1\rbrace$, a pair of classes common to both realizations of the second pair. On this unit, $a$ maps $\langle37^3\rangle\mapsto\langle1{\cdot}1,1{\cdot}1\rangle$ and $\langle37^2,37^2\rangle\mapsto\langle1^3\rangle$, and $\alpha\langle37^4\rangle=\langle1{\cdot}1,1{\cdot}1{\cdot}1\rangle$ (computed). After the member-by-member rewriting $37^4\to\lbrace37^2,37^3\rbrace$, this is the isomorphism that exchanges the twins $\langle u^3\rangle$ and $\langle u^2,u^2\rangle$. Together they give the second of the two isomorphisms ${\downarrow}\langle u^4\rangle\to{\downarrow}\langle u^2,u^3\rangle$ of [P5, Theorem 5.2]. It cannot be decoded, because $1{\cdot}1{\cdot}1$ would have to come from a family of two members.

The class $37^4$ lies in both realizations, so a replacement (ii) could also remove it. The pair itself is joined by a single (N\*) using another isomorphism.

## 5. What is open

1. Whether some pair needs (R), that is, is joined by (R) and not by a single (N\*) or (B′). Composing (N\*) and (B′) through an intermediate pair needs that intermediate pair to exist, and in general it need not exist. No example was found.
2. Whether (R), together with (i)–(iv), connects all presentations with isomorphic diagrams in every rank. This is unchanged from `moves25b.md`, Section 8.
3. A proof that an isomorphism of expansion form satisfies (A), (B) and (N2). Observed, not proved.
4. The choice of $X$ in `combo.py` (largest admissible\* part of the canonical set) is a heuristic. I have not shown that it finds a move (R) whenever one exists. This would need a statement like Lemma 4.4 for (R).

## 6. Files (`moveG/`)

- `moveN.py`: checker with shape T4a.
- `randG.py`: Section 4.1.
- `u4.py`: 4.2.
- `combo.py`: tests for (N\*), (B′), (R).
- `search.py`, `search2.py`, `search3.py`, `search4.py`: 4.3 and Example 4.1.
- Copies of `lib.py`, `strict.py`, `runpairs.py`, `units.py`, `randtest.py`, `pairtest2.py` from `moves25b/`.
