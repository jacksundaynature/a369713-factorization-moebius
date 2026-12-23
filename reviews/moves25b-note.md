# Question 9.35: a local move by expansion of groups, and the 18 classes of rank six

Status: version b, 2026-12-24. **Refereed by Codex (ANS-352, AI referee only): Sections 2–4 of the first version (`moves25.md`), judged correct except for one gap, which Lemma 4.4 closes.** Lemma 4.4 is the referee's; the write-up here is not refereed. **Not refereed: Sections 6 and 7 and the revised computations.** Proofs: Sections 2–4, 6 (hand proofs that use Theorem 2.2, Lemmas 3.1, 3.2, 5.1, 5.3 and Theorem 5.2 of [P5]). Computations: Sections 5, 6.4, 7 (programs in `moves25b/`). Section 8 lists what is open.

Changes from `moves25.md`: Lemma 4.4 and the wording of the decision statement; seven representatives in rank six replaced (Section 5.0); random tests repeated on reduced sum-free pairs only; Section 6 (move (N\*)) and Section 7 (rank seven) added; the total number of moves (N) in the 17 cases is 3,532 (an earlier report said 3,580, which was wrong).

References: paper.md = `papers/general-intervals/paper.md` (version 25); moves.md = `papers/general-intervals/moves.md`; [P5] = `papers/intervals/paper.md`.

## 0. Summary

- **Move (N)** (Definition 2.3) exchanges groups $uuv$, $uuu$, $uuuv$ for their expansions $\lbrace uu,uv\rbrace$, $\lbrace uu,uu\rbrace$, $\lbrace uu,uuv\rbrace$ (the rewritings of the normal form of [P5]) on a set $X$ of groups, and is a bijection $\psi$ of all other groups. It is condition (B″) of moves.md Section 22 with the global conditions (E) and (O) replaced by local ones: a multiplicity condition (N1) and a rigidity condition (N2) on $X$, the containment condition (a) on groups, and condition (b) on realizations. Condition (c) on fibres has the same form as in a local gluing (Definition 1.2) and in (B′).
- **Theorem 3.4 (proved).** A move (N) gives an isomorphism of the diagrams, hence an isomorphism of the intervals that preserves all marks. On each branch the map is: normal-form rewriting of the classes in $X$, then a gluing in the sense of [P5], then the inverse rewriting.
- **Theorem 4.2 (proved).** Conversely, let $\alpha$ be an isomorphism of diagrams. If the groups that $\alpha$ does not map to groups (and the same for $\alpha^{-1}$) form sets that satisfy (N1) and (N2), then $\alpha$ is the map of a move (N). By Lemma 4.4 this condition is also necessary. In particular (Corollary 4.3), an isomorphism of diagrams that maps groups to groups in both directions is a local gluing.
- **Move (N\*)** (Section 6, proved, not refereed). (N1) can be replaced by two weaker conditions: (A) on the classes of the realizations that contain an expanded class, and (B) $\varepsilon(g)\notin D$. All results of Sections 3 and 4 remain true.
- **Rank seven (computed, Section 7).** None of the 20 pairs of moves.md Section 19 is joined by a local gluing. (N\*) joins all 20, (N) joins 17, and (B′) joins all 20. In a sample of 2.9% of another list, 13 sets split under local gluing. (N\*) joins all 13, (N) joins 7, (B′) joins 12, and (N) joins the set that (B′) does not. So no set tested in rank seven needs (N\*) once (N) and (B′) are both available.
- **Rank six (computed).** For each of the 18 intervals of moves.md Section 21, the two classes of presentations are joined by a move (N). In the 17 cases with three realizations, *every* isomorphism of diagrams between the two representatives is a move (N). In the two-group form the change lies in a single branch: two classes $uuv$ and two pair classes of one realization $R$, expanded, give six pairs, and these are matched bijectively with the six pairs of $R'$ (Table 5.2). Case 117 (Example 20.3 / Proposition 9.58) needs one group $uuuv$ together with the group $uuu$ inside it. If the lists of types in rank six are complete (Theorem 9.54) and the computations of moves.md Section 20.5 are correct, then (i)–(iv), (B′) and (N) connect all presentations of every interval of rank at most six.
- **Open.** Sufficiency in every rank (part (c) of the task). Section 8 lists the obstructions that are known.

## 1. Notation

$W,y,M,D,\preceq,\approx$, realizations, and "packs into" are as in paper.md Section 1. For a family $f$ we write ${\downarrow}f$ for the set of families that pack into $f$. For a realization $R$ this is the branch $\mathcal F(R)$. Regard the distinct values of $W$ as colours. A group is then a monomial, and ${\downarrow}f$ is the lower interval ${\downarrow}f$ of the universal poset $\mathcal U$ of [P5], since both are defined by packing. The order $\preceq$ on all families of groups (members distributed over the members of the other family, each sum contained) is the order of $\mathcal U$. For a value $w$ and a family $k$ let $\kappa_w(k)=\sum_{h\in k}h_w$ (the number of copies of $w$ in all members), and let $\mu(w)$ be the multiplicity of $w$ in $W$. If $f\in D$, its members are disjoint parts of $W$, so $\kappa_w(f)\le\mu(w)$.

## 2. The move

**Definition 2.1 (expandable groups, expansion).** A group $g$ is *expandable* if it has one of the shapes

| name | $g$ | apex | expansion $\varepsilon(g)$ | rewriting of [P5, Def. 1.0′] |
|---|---|---|---|---|
| T2 | $uuv$ ($v\ne u$) | $u$ | $\lbrace uu,uv\rbrace$ | step (2) (isolated $u^2v$) |
| T3a | $uuu$ | $u$ | $\lbrace uu,uu\rbrace$ | step (1), $k=3,\varepsilon=0$ |
| T3b | $uuuv$ ($v\ne u$) | $u$ | $\lbrace uu,uuv\rbrace$ | step (1), $k=3,\varepsilon=1$ |

For a set $X$ of expandable groups and a family $f$, $e_X(f)$ is obtained by replacing every member $g\in X$ of $f$ by the two members of $\varepsilon(g)$ (no iteration).

**Definition 2.2 (admissible set).** A set $X\subseteq M$ of expandable groups is *admissible* if

- (N1) for $g\in X$ with apex $u$: $\mu(u)=2$ if $g$ has shape T2, and $\mu(u)=3$ if $g$ has shape T3a or T3b;
- (N2) if $g\in X$ is contained in a class $C$ of a realization, then $C\in X$, and $C=g$ or ($g=uuu$ and $C=uuuv$);
- (N3) if $uuuv\in X$, then $uuu\in X$.

(N3) is needed because $uuu\in M$ whenever $uuuv\in M$. (N1) and (N2) can fail; the controls in Section 6.4 show that both kinds of condition are needed.

**Definition 2.3 (move (N)).** Let $X\subseteq M$ and $X'\subseteq M'$ be admissible for $(W,y)$ and $(W',y')$. The pairs are *related by (N)* if there is a bijection $\psi:M\setminus X\to M'\setminus X'$ with

- (a) for $T,D_1,\ldots,D_r\in M\setminus X$: $\sum D_i\subseteq T$ if and only if $\sum\psi(D_i)\subseteq\psi(T)$;
- (b) there is a bijection $R\mapsto R'$ between the sets of realizations with $\psi(e_X(R))=e_{X'}(R')$, where $\psi$ is applied member by member;
- (c) for $f,g\in D$ that are not realizations: $f\approx g$ if and only if $\alpha(f)\approx\alpha(g)$, where $\alpha:=c_{X'}\circ\psi\circ e_X$ and $c_{X'}$ is the decoding of Lemma 3.1 (by Proposition 3.3, $\alpha$ is defined on all of $D$).

The definition is symmetric: $(X',X,\psi^{-1})$ relates the pairs in the other direction. With $X=X'=\varnothing$ it is Definition 1.2 (local gluing). Conditions (N1), (N2), (a) and (b) are finite conditions on groups and realizations. (c) refers to $D$ in the same way as condition (c) of Definition 1.2 and of (B′).

## 3. The move preserves the diagram

**Lemma 3.1 (decoding).** Let $X$ be admissible, $f\in D$, and $w$ a value. Then $\kappa_w(e_X(f))=\kappa_w(f)+\#\lbrace h\in f\cap X:\ \text{apex}(h)=w\rbrace$, and at most one member of $f$ in $X$ has apex $w$. The following are equivalent: (i) $f$ has a member $h\in X$ with apex $w$; (ii) $\kappa_w(e_X(f))=\mu(w)+1$. In this case the members of $e_X(f)$ that contain $w$ are exactly the two members of $\varepsilon(h)$, and $h$ is their sum minus one copy of $w$. Consequently $e_X$ is injective on $D$. Its inverse $c_X$ on $e_X(D)$ is: for every value $w$ with $\kappa_w(k)=\mu(w)+1$, replace the two members of $k$ that contain $w$ by their sum minus one copy of $w$.

*Proof.* The members of $\varepsilon(g)$ add up to $g$ plus one copy of the apex of $g$, which gives the formula. A member of $X$ with apex $w$ uses $\mu(w)$ copies of $w$ by (N1) (two for T2, three for T3), and the members of $f$ are disjoint, so there is at most one. If there is one, all copies of $w$ in $f$ lie in it, and $\kappa_w(e_X(f))=\mu(w)+1$. If there is none, $\kappa_w(e_X(f))=\kappa_w(f)\le\mu(w)$. In the first case the members of $f$ other than $h$ contain no $w$. The members of $e_X(f)$ that come from them are subgroups of them, so they contain no $w$ either, and the members that contain $w$ are those of $\varepsilon(h)$. The three expansions are recovered by "sum minus one $u$". For two different values $w,w'$ that both satisfy (ii), the two sets of members are disjoint. A member containing both would put $w'$ into $\varepsilon(h)$ with $h$ of apex $w$, so $h$ would contain a copy of $w'$. Together with the member of apex $w'$, which uses $\mu(w')$ copies, this gives more than $\mu(w')$ copies of $w'$ in $f$. So $c_X$ is well defined on $e_X(D)$, and $c_X(e_X(f))=f$. $\square$

**Lemma 3.2 (one branch).** Let $X$ be admissible and $R$ a realization.

1. If $f\preceq R$ and $h\in f\cap X$, then $h$ is a class of $R$, or $h=uuu$ and the class of $R$ that contains it is $uuuv\in X$. No member of $X$ is contained in a class of $R$ outside $X$.
2. Every group of $M({\downarrow}e_X(R))$, that is, every subgroup of a member of $e_X(R)$, lies in $M\setminus X$, and for such a group $h$ we have $\lbrace h\rbrace\preceq R$.
3. $e_X$ maps ${\downarrow}R$ bijectively onto ${\downarrow}e_X(R)$, and this is an order isomorphism.

*Proof.* 1 is (N2). 2: the members of $e_X(R)$ are the classes of $R$ outside $X$ and the members of $\varepsilon(g)$, $g\in R\cap X$. Each of these is contained in a class of $R$, so its subgroups are in $M$ and satisfy $\lbrace h\rbrace\preceq R$. A subgroup of a class outside $X$ is not in $X$ by 1. The subgroups of members of $\varepsilon(g)$ are pairs, or $uuv$ with $\mu(u)=3$, which violates (N1) for shape T2. 3: let $g\in R\cap X$ have apex $u$. All copies of $u$ lie in $g$ by (N1), so $g$ shares at most one element with every other class, and $g$ is a component of $R$ in the sense of [P5] (adjacent to no other member). In $e_X(R)$ the members of $\varepsilon(g)$ share with the other members at most the element $v$, so they form one component ($\lbrace uu,uu\rbrace$, $\lbrace uu,uuv\rbrace$) or two ($\lbrace uu\rbrace,\lbrace uv\rbrace$). By [P5, Theorem 2.2] (Lean), ${\downarrow}R=\prod_K{\downarrow}K$ over the components, with $z\mapsto(z_K)_K$, where $z_K$ consists of the members of $z$ that divide members of $K$. The same holds for $e_X(R)$, with the same components outside $X$. The map $e_X$ acts member by member. By 1 it is the identity on the factors outside $X$, and on the factor of $g$ it is $\varepsilon$ on the member $g$ (and on $uuu$ inside $uuuv$). So it suffices to check the three single factors:

- T2: ${\downarrow}\langle uuv\rangle=\lbrace\varnothing,\langle uu\rangle,\langle uv\rangle,\langle uuv\rangle\rbrace\to{\downarrow}\langle uu,uv\rangle$, the square $2\times2$ on both sides ([P5, Lemma 5.3]).
- T3a: the chain $\varnothing<\langle uu\rangle<\langle uuu\rangle$ goes to the chain $\varnothing<\langle uu\rangle<\langle uu,uu\rangle$.
- T3b: ${\downarrow}\langle uuuv\rangle$ has the 7 elements $\varnothing$; $\langle uu\rangle,\langle uv\rangle$; $\langle uuu\rangle,\langle uuv\rangle,\langle uu,uv\rangle$; $\langle uuuv\rangle$. Its covers are $\langle uuu\rangle\succ\langle uu\rangle$; $\langle uuv\rangle,\langle uu,uv\rangle\succ\langle uu\rangle,\langle uv\rangle$; and the top covers the three elements of rank 2. ${\downarrow}\langle uu,uuv\rangle$ has $\varnothing$; $\langle uu\rangle,\langle uv\rangle$; $\langle uu,uu\rangle,\langle uuv\rangle,\langle uu,uv\rangle$; $\langle uu,uuv\rangle$, with the same covers after $\langle uuu\rangle\mapsto\langle uu,uu\rangle$ and $\langle uuuv\rangle\mapsto\langle uu,uuv\rangle$. This is the $uv$-equivariant isomorphism of [P5, Theorem 5.2]; since $\mu(u)=3$, no other class contains $u$.

These are order isomorphisms, so their product is one. $\square$

**Proposition 3.3.** Let $(X,X',\psi)$ satisfy (N1)–(N3) on both sides, (a) and (b). Then $\alpha=c_{X'}\circ\psi\circ e_X$ is defined on all of $D$, it is an order isomorphism $D\to D'$, and $\alpha(R)=R'$ for every realization $R$.

*Proof.* Let $k,l$ be families with members in $M\setminus X$. Then $k\preceq l$ if and only if $\psi(k)\preceq\psi(l)$: a distribution of the members of $k$ over those of $l$ with contained sums is carried by (a), applied to each member $T$ of $l$, and back by (a) read from right to left. Fix $R$. By Lemma 3.2 (2), applied to both sides, the elements of ${\downarrow}e_X(R)$ and of ${\downarrow}e_{X'}(R')$ are the families with members in $M\setminus X$ (resp. $M'\setminus X'$) that pack into $e_X(R)$ (resp. $e_{X'}(R')$). By (b) and the remark just made, $\psi$ is an order isomorphism ${\downarrow}e_X(R)\to{\downarrow}e_{X'}(R')$. With Lemma 3.2 (3) on both sides, $\alpha_R:=(e_{X'}|_{{\downarrow}R'})^{-1}\circ\psi\circ e_X|_{{\downarrow}R}$ is an order isomorphism ${\downarrow}R\to{\downarrow}R'$. By Lemma 3.1, $(e_{X'}|_{{\downarrow}R'})^{-1}=c_{X'}$ on its domain, so $\alpha_R=\alpha$ on ${\downarrow}R$, and these maps agree on intersections of branches. Every family of $D$ lies in some branch, so $\alpha$ is defined on $D$, and it maps $D$ onto $D'$ because every branch of $D'$ is some ${\downarrow}R'$. It is injective, since $e_X$, $\psi$ and $c_{X'}$ (on $e_{X'}(D')$, with inverse $e_{X'}$) are injective. If $f\preceq g$, choose $R$ with $g\preceq R$; then $f,g\in{\downarrow}R$ and $\alpha(f)\preceq\alpha(g)$. The hypotheses are symmetric, and the inverse is $c_X\circ\psi^{-1}\circ e_{X'}$, so $\alpha^{-1}$ preserves $\preceq$ as well. Finally $\alpha(R)=c_{X'}(e_{X'}(R'))=R'$. $\square$

**Theorem 3.4 (move (N) preserves the diagram).** If $(W,y)$ and $(W',y')$ are related by (N), then $\alpha:D\to D'$ is an order isomorphism with $f\approx g\iff\alpha(f)\approx\alpha(g)$. Hence the diagrams are isomorphic, and the intervals are isomorphic by an isomorphism that preserves all marks.

*Proof.* By Proposition 3.3, $\alpha$ is an order isomorphism, and realizations correspond to realizations. A family $f\in D$ with $[f]=y$ is a realization. So if one of two equivalent families is a realization, both are, and they correspond to realizations. For non-realizations, use (c). The isomorphism of intervals induced by $\alpha$ lifts to the diagrams, so it preserves the marks (Theorem 9.49). $\square$

**Remark 3.5 (what the move does on a branch).** On ${\downarrow}R$ the map is $e_{X'}^{-1}\circ\psi\circ e_X$. Here $e_X(R)$ is obtained from $R$ by the rewritings of [P5, Definition 1.0′] applied to the classes of $R$ in $X$: step (2) for $uuv$, rule R2 for $uuu$ and $uuuv$. The map $\psi$ on ${\downarrow}e_X(R)$ is induced by monomials and is an isomorphism, so it is a gluing ([P5, Theorem I]). So the move is "rewrite the classes of $X$ towards the normal form, glue, rewrite back", and the rewritten groups are the same in all branches. The difference from (B′) is that the pairs $uu,uv$ of an expanded class may lie in other branches as well, where they are subgroups of other classes. (U1) of (B′) forbids exactly this; (N) allows it, because $\psi$ is defined on these pairs everywhere.

## 4. A converse

**Lemma 4.1 (isomorphisms that keep simple elements simple).** Let $x,y\in\mathcal U$, let $\Theta:{\downarrow}x\to{\downarrow}y$ be an isomorphism, and let $\psi:M(x)\to M(y)$ be a bijection with $\Theta\langle D\rangle=\langle\psi(D)\rangle$ for all $D\in M(x)$. Then $\Theta(z)=\psi(z)$ (member by member) for all $z$.

*Proof.* Induction on the rank of $z$. The case of rank $0$ and the simple elements are given. $\Theta^{-1}$ maps simple elements to simple elements (by $\psi^{-1}$), so $\Theta$ maps non-simple elements to non-simple ones. By [P5, Lemma 3.1] the lower covers of $w$ in $\mathcal U$ are the families $w-E+s$ with $E$ a member of $w$ and $s\in\mathrm{Spl}(E)$. A down-set contains all of them. First, for a member $E$ of $z$ we have $\Theta(\mathrm{LC}\langle E\rangle)=\mathrm{LC}\langle\psi E\rangle$. The elements of $\mathrm{LC}\langle E\rangle$ have smaller rank than $z$, so by induction $\Theta(s)=\psi(s)$ for them. Hence $\psi$ maps $\mathrm{Spl}(E)$ onto $\mathrm{Spl}(\psi E)$. Now let $z$ be non-simple. By induction, $\mathrm{LC}(\Theta z)=\Theta(\mathrm{LC}\,z)=\lbrace\psi(z)-\psi(E)+\psi(s)\rbrace=\mathrm{LC}_{\mathcal U}(\psi z)$. Both $\Theta(z)$ and $\psi(z)$ are non-simple, so [P5, Lemma 3.2] (Lean: two different non-simple elements of $\mathcal U$ have different sets of lower covers) gives $\Theta(z)=\psi(z)$. $\square$

**Theorem 4.2 (characterization).** Let $\alpha:D\to D'$ be an isomorphism of diagrams (an order isomorphism with $f\approx g\iff\alpha f\approx\alpha g$). Let $X$ be the set of $g\in M$ such that $\alpha(\lbrace g\rbrace)$ is not a family with one member, and let $X'$ be the same set for $\alpha^{-1}$. If $X$ and $X'$ are admissible, then, with $\psi(g):=$ the member of $\alpha(\lbrace g\rbrace)$, the triple $(X,X',\psi)$ is a move (N), and its map is $\alpha$.

*Proof.* If $g\notin X$ and $\alpha(\lbrace g\rbrace)=\lbrace h\rbrace$, then $\alpha^{-1}(\lbrace h\rbrace)$ has one member, so $h\notin X'$. So $\psi:M\setminus X\to M'\setminus X'$ is a bijection, with inverse defined in the same way from $\alpha^{-1}$. Realizations are the maximal elements of $D$, so $R':=\alpha(R)$ is a realization, and $\alpha$ maps ${\downarrow}R$ onto ${\downarrow}R'$. Put $\Theta:=e_{X'}\circ\alpha\circ(e_X|_{{\downarrow}R})^{-1}:{\downarrow}e_X(R)\to{\downarrow}e_{X'}(R')$. By Lemma 3.2 (3) on both sides, $\Theta$ is an isomorphism. For a simple element $\langle h\rangle$ of ${\downarrow}e_X(R)$, Lemma 3.2 (2) gives $h\in M\setminus X$ and $\lbrace h\rbrace\preceq R$, so $e_X(\lbrace h\rbrace)=\lbrace h\rbrace$ and $\Theta\langle h\rangle=e_{X'}(\lbrace\psi h\rbrace)=\langle\psi h\rangle$. By Lemma 4.1, $\Theta=\psi$ member by member. So $\alpha=c_{X'}\circ\psi\circ e_X$ on ${\downarrow}R$, for every $R$.

(b): $\psi(e_X(R))=\Theta(e_X(R))=e_{X'}(R')$.

(a): let $T\in M\setminus X$, with $T$ contained in a class $C$ of a realization $R$. If $C\notin X$, $T$ divides the member $C$ of $e_X(R)$. If $C\in X$, then $T\ne C$ is a proper subgroup of $C$ outside $X$. These are $uu,uv$ for $uuv$; $uu$ for $uuu$; $uu,uv,uuv$ for $uuuv$ (by (N3), $uuu\in X$). Each divides a member of $\varepsilon(C)$. So $\langle T\rangle\in{\downarrow}e_X(R)$. A family $k$ in $M\setminus X$ with $\sum k\subseteq T$ is an element $k\preceq\langle T\rangle$ of ${\downarrow}e_X(R)$, and $\Theta=\psi$ is an order isomorphism, so $\psi(k)\preceq\langle\psi T\rangle$. The converse follows in the same way from $\Theta^{-1}=\psi^{-1}$.

(c) holds because $\alpha$ preserves $\approx$. $\square$

**Corollary 4.3.** An isomorphism of diagrams that maps every group to a group, and whose inverse does the same, is induced by a local gluing (Definition 1.2). ($X=X'=\varnothing$ in Theorem 4.2.)

**Lemma 4.4 (canonical sets; ANS-352).** Let a move (N) be given by $(Y,Y',\varphi)$ and let $\alpha$ be its map. Let $X_0$ be the set of $g\in M$ such that $\alpha(\lbrace g\rbrace)$ is not a family with one member, and $X_0'$ the same set for $\alpha^{-1}$. Then $X_0$ and $X_0'$ are admissible.

*Proof.* By symmetry it suffices to treat $X_0$. We first show $X_0\subseteq Y$. If $g\notin Y$, then $\varphi(e_Y(\lbrace g\rbrace))=\lbrace\varphi(g)\rbrace$ has one member, and decoding never increases the number of members, so $g\notin X_0$. Hence (N1) is inherited.

(N2): let $g\in X_0$ be contained in a class $C$ of a realization. By (N2) for $Y$, $C\in Y$ and $C=g$, or $g=u^3$ and $C=u^3v$. Only $C\in X_0$ in the second case has to be shown. Suppose $\alpha\langle C\rangle=\langle H\rangle$. Then $e_{Y'}\langle H\rangle=\varphi(e_Y\langle C\rangle)$ has two members, so $H\in Y'$. The rank of $\langle H\rangle$ is $3$, so $H=t^3w$ has shape T3b. The lower intervals of $\langle C\rangle$ and $\langle H\rangle$ have 7 elements, and each has exactly one element of rank two with only one atom below it, namely $\langle u^3\rangle$ and $\langle t^3\rangle$ (see the list in Lemma 3.2). So $\alpha\langle g\rangle=\langle t^3\rangle$, against $g\in X_0$.

(N3) holds for the set $X_0$ of *every* isomorphism of diagrams. Let $u^3v\in X_0$ and suppose $\alpha\langle u^3\rangle=\langle H\rangle$. The lower interval of $\langle H\rangle$ is a chain with three elements, so $H=t^3$. The image $z$ of $\langle u^3v\rangle$ covers $\langle t^3\rangle$ and has at least two members, so $z=\langle t^3,P\rangle$ with $\lvert P\rvert=2$. Its lower interval has 5 elements if $P=t^2$ and $3\cdot2=6$ elements otherwise, but it should have 7. $\square$

**Corollary 4.5 (decision).** An isomorphism $\alpha$ of diagrams is the map of a move (N) if and only if its canonical sets $X_0,X_0'$ are admissible. (Theorem 4.2 and Lemma 4.4.) So, for given presentations, whether they are related by a single move (N) is decided by the isomorphisms of their diagrams, and for each of them only (N1)–(N3) for the canonical sets have to be tested. The canonical data $(X_0,X_0',\psi)$ are determined by $\alpha$. Arbitrary data are not: for $W=\lbrace1,1,10\rbrace$, $y=\lbrace12\rbrace$ the identity is given by $X=X'=\varnothing$ and by $X=X'=\lbrace1{\cdot}1{\cdot}10\rbrace$.

## 5. Rank six [computed; the revised form is not refereed]

Programs in [`v26/moves/`](../scripts/general-intervals/v26/moves/). Intermediate files of the first version (`moves25/` below) are not included there. `lib.py` computes realizations, $D$, fibres and all isomorphisms of diagrams (complete search, with covers and fibres as a coloured graph). `moveN.py` checks Definitions 2.1–2.3.

### 5.0 Correction of the representatives

In the first version, 13 of the 120 presentations of the 18 intervals, among them 7 of the 36 selected ones, were not faithful: $y$ had a value in common with $W$ (8 presentations), or a group of $M$ had its sum in $W$ (5 presentations). ANS-352 found this. *Cause:* `find18.py` turned each type into integers by choosing random values, and accepted them if the numbers of realizations, of families and of interval elements were right. It never tested $y\cap W=\varnothing$ or sum-freeness, and its list of realizations contained only classes with at least two members, so an additional realization with a class of one member was not seen.

Now the constructor `Diag` refuses pairs that are not reduced and sum-free. The 7 selected presentations were replaced by those of ANS-352, the other 6 by new ones (`fix18.py`). For all 120, the 128-bit hash of the type, computed by the published `tdiag.cpp`, agrees with the hash of the listed type. Step 5.1 was repeated for all 471 groups (`recls.py`): 163 of 1,675 integer forms were not faithful and were replaced, and the same 18 groups split, with the same class sizes. The replaced representatives in Table 5.2 are those for 214 (first row with that number, $R'$), 230 (first row, $R'$), 232 ($R'$), 239 ($R'$), 252 ($R'$) and 255 (both sides).

### 5.1 The 18 intervals

`find18.py` takes from the complete list of types in rank six (output of the enumeration of Theorem 9.54, not included) the types with the numbers of elements and realizations of the table in moves.md Section 21, grouped by the invariant of the interval, and keeps the groups with the right number of types. It converts each type to integers (`states`) and discards the groups where some realization class is common to all realizations (502 groups, 471 kept). `cls18.py` splits each group by isomorphisms of diagrams that map groups to groups, which by Corollary 4.3 means by local gluings. Exactly 18 groups split, each into two classes. Their numbers of elements, realizations and types, and the products of the class sizes, agree with every column of the table of moves.md Section 21 (171, 3, 1, 6, 4, 8, 24, 14, 4, 5, 45, 2, 6, 4, 4, 9, 1, 2; 313 in total). The classes are in [`L18.pkl`](../scripts/general-intervals/v26/moves/L18.pkl). The referee confirmed the class sizes and the 313 cross pairs with an independent program.

### 5.2 Every isomorphism between the classes, and the branch-local form

`runpairs.py 18`: for each of the 18 intervals, all isomorphisms of diagrams between the two representatives. For each one, $X,X'$ are read off as in Theorem 4.2, (N1)–(N3) are tested, and if they hold, (a), (b), (c) are checked directly. No isomorphism maps groups to groups in both directions. It is also checked that $c_{X'}\psi e_X$ equals the enumerated isomorphism on all of $D$, that it preserves all lower covers, and that it maps realizations to realizations.

| elements | isomorphisms | of them moves (N) | sizes $(\lvert X\rvert,\lvert X'\rvert)$ |
|---|---|---|---|
| 117 | 1,440 | 144 | (0,3) |
| 213, 214, 230, 230 | 16, 96, 192, 192 | all | (2,2), (3,3) |
| 214, 219, 219 | 96, 1,152, 1,152 | all | (2,2), (3,3), (4,4) |
| 219, 227, 229, 232, 236, 239, 250, 252, 255, 272 | 4, 4, 12, 96, 16, 24, 192, 96, 96, 96 | all | (2,2) |

In the 17 cases with three realizations there are 3,532 isomorphisms, and all of them are moves (N). With case 117 there are 4,972 isomorphisms, of which 3,676 are moves (N). The referee found the same totals. All checks pass for every isomorphism that has the form. In case 117 the other 1,296 isomorphisms violate (N1): for 576 of them $X$ consists of one group $uuv$ with $\mu(u)=3$ (the group $233$ in the representatives of moves.md), and for 720 both (N1) and (N2) fail. The counts 144, 576 and 720 are those of moves.md Section 22.

**Table 5.2 (one isomorphism of smallest $\lvert X\rvert+\lvert X'\rvert$; `table18.txt`, not included).** In all 17 cases with three realizations it has $\lvert X\rvert=\lvert X'\rvert=2$. Both groups of $X$ are classes of one realization $R$, and both groups of $X'$ are classes of $R'=\alpha(R)$. The other two branches have no class in $X$ or $X'$. In each case $R$ consists of two classes $uuv$ and two pairs, and $e_X(R)$ consists of six distinct pairs; the same holds for $R'$ (`sixpairs.py`: this is so for every realization with exactly two classes in $X$ or $X'$, in all 3,532 isomorphisms). So the branch is the Boolean lattice $2^6$ on both sides, and $\psi$ restricted to it is a bijection between the six pairs (a gluing of [P5] on blocks of degree two). The table lists how many of the four pairs of $\varepsilon(g_1)\cup\varepsilon(g_2)$ go to pairs of $\varepsilon(d_1)\cup\varepsilon(d_2)$; the rest go to the pair classes of $R'$.

| elements | $R$ (classes in $X$ first) | $R'$ | $\psi$ on the expanded pairs | into $\varepsilon(X')$ |
|---|---|---|---|---|
| 213 | 17·17·53, 18·18·32, 13·54, 15·51 | 17·63·63, 65·68·68, 60·90, 75·78 | 17·17→68·68, 17·53→75·78, 18·18→63·63, 18·32→65·68 | 3 |
| 214 | 5·5·170, 24·71·71, 38·156, 123·123 | 1857·1857·12898, 2313·2313·9217, 945·11986, 8761·15667 | 5·5→1857·1857, 5·170→2313·9217, 71·71→2313·2313, 24·71→945·11986 | 3 |
| 214 | 27·27·29, 35·40·40, 32·35, 48·51 | 7·7·34, 10·25·25, 10·22, 16·38 | 27·27→7·34, 27·29→10·22, 40·40→7·7, 35·40→10·25 | 3 |
| 219 | 20·47·47, 25·25·32, 35·35, 38·54 | 2·99·99, 26·74·74, 51·51, 75·75 | 47·47→99·99, 20·47→26·74, 25·25→74·74, 25·32→2·99 | 4 |
| 219 | 11·11·53, 12·25·25, 9·51, 10·24 | 8·8·22, 13·13·19, 18·23, 19·25 | 11·11→8·8, 11·53→13·19, 25·25→13·13, 12·25→19·25 | 3 |
| 219 | 2·22·22, 10·10·30, 6·21, 7·25 | 19·19·31, 21·21·35, 27·45, 32·34 | 22·22→19·19, 2·22→21·35, 10·10→21·21, 10·30→19·31 | 4 |
| 227 | 46·46·110, 66·104·104, 98·98, 130·130 | 75·75·91, 84·127·127, 114·120, 143·143 | 46·46→75·75, 46·110→84·127, 104·104→114·120, 66·104→127·127 | 3 |
| 229 | 57·66·66, 81·81·96, 84·120, 108·108 | 4·4·48, 6·14·14, 12·46, 30·30 | 66·66→14·14, 57·66→4·48, 81·81→4·4, 81·96→6·14 | 4 |
| 230 | 4·27·27, 37·44·44, 14·78, 21·84 | 1207·1207·1916, 2646·2646·5777, 1684·4338, 3376·4815 | 27·27→3376·4815, 4·27→1207·1916, 44·44→1207·1207, 37·44→2646·5777 | 3 |
| 230 | 6·23·23, 16·16·17, 11·20, 15·25 | 29·29·36, 37·37·41, 33·57, 53·53 | 23·23→53·53, 6·23→29·36, 16·16→29·29, 16·17→37·41 | 3 |
| 232 | 1·22·22, 8·8·11, 6·24, 15·21 | 3350·3791·3791, 4201·4201·8410, 2112·5880, 5052·8820 | 22·22→4201·4201, 1·22→2112·5880, 8·8→3791·3791, 8·11→4201·8410 | 3 |
| 236 | 32·32·200, 108·108·110, 154·156, 170·170 | 43·43·135, 54·54·78, 70·143, 116·116 | 32·32→54·54, 32·200→43·135, 108·108→43·43, 108·110→54·78 | 4 |
| 239 | 3·64·64, 74·74·84, 30·111, 57·57 | 846·846·2399, 1831·1831·3945, 2260·4223, 2538·4084 | 64·64→846·846, 3·64→1831·3945, 74·74→1831·1831, 74·84→2538·4084 | 3 |
| 250 | 5·35·35, 18·24·24, 15·44, 22·46 | 8·47·47, 19·19·22, 12·54, 33·48 | 35·35→47·47, 5·35→19·19, 24·24→33·48, 18·24→12·54 | 2 |
| 252 | 26·55·55, 33·47·47, 42·60, 72·76 | 8089·8089·47004, 11324·11324·24264, 17794·51858, 38823·45388 | 55·55→17794·51858, 26·55→8089·8089, 47·47→11324·11324, 33·47→8089·47004 | 3 |
| 255 | 2010·2010·12812, 5997·5997·11244, 1601·6406, 10426·15231 | 3613·3613·11208, 5201·5201·10426, 3210·5604, 9620·15224 | 2010·2010→3613·11208, 2010·12812→5201·5201, 5997·5997→3613·3613, 5997·11244→5201·10426 | 4 |
| 272 | 2·20·20, 8·8·36, 9·19, 32·33 | 26·26·61, 42·62·62, 34·54, 45·51 | 20·20→45·51, 2·20→26·26, 8·8→34·54, 8·36→26·61 | 2 |

The pairs $W,y$ of both representatives are in `table18.txt` (not included; they are also in [`L18.pkl`](../scripts/general-intervals/v26/moves/L18.pkl)). The exchange $u^2\leftrightarrow uv$ occurs (for example 27·27→7·34 above), as [P5, Proposition 3.7] allows on blocks of degree two. Case 117 (representatives $W=\lbrace2,5^2,8^3,11,14^2,17,19\rbrace$, $y=\lbrace10,21,22,28,30\rbrace$ and $W'=\lbrace16^3,33^2,36,37^2,45,54\rbrace$, $y'=\lbrace70,81,82,90\rbrace$) has $X=\varnothing$ and $X'=\lbrace16{\cdot}16{\cdot}16,\ 16{\cdot}16{\cdot}16{\cdot}33,\ 16{\cdot}37{\cdot}37\rbrace$. This touches both branches: the class $16{\cdot}16{\cdot}16{\cdot}33$ of one realization is rewritten by R2 to $\lbrace16{\cdot}16,16{\cdot}16{\cdot}33\rbrace$, and the class $16{\cdot}37{\cdot}37$ of the other by step (2). This explains why (B′) cannot join the two classes, and why the invariant of Proposition 9.58 (moves.md Proposition 20.4) is not preserved by (N). That proof uses that a class $C$ with $\lvert C\rvert=4$ lies in $M^K$; under (N) the class $C=16{\cdot}16{\cdot}16{\cdot}33$ lies in $X'$.

**Consequence (computer-assisted, conditional).** If the list of types in rank six is complete (Theorem 9.54) and the computations of moves.md Section 20.5 are correct, then any two presentations of an interval of rank at most six are connected by the moves (i)–(iv), (B′) and (N). Within each of the 36 classes the presentations are connected by local gluings (step 5.1). The two classes of each of the 18 intervals are joined by the move (N) of Table 5.2.

## 6. Move (N\*): a weaker condition than (N1) [proved; not refereed]

### 6.1 Definition

**Definition 6.1.** A set $X\subseteq M$ of expandable groups is *admissible\** if it satisfies (N2) and (N3) of Definition 2.2 and, for every $g\in X$ with apex $u$:

- (A) if $g$ is a class of a realization $R$, then every other class of $R$ (every other member of the multiset $R$) contains $u$ at most once and, if $g$ has shape T2, has at most one element in common with $g$ (the multiset intersection has at most one element);
- (B) $\varepsilon(g)\notin D$.

A *move (N\*)* is given by Definition 2.3 with "admissible" replaced by "admissible\*" and with the decoding $c_X$ of Lemma 6.3.

For T3a the first part of (A) says that every other class has at most one element in common with $g$. For T3b, $g=uuuv$, another class may contain $uv$. (The earlier note `moves25/r7.md` required "at most one common element" for T3b as well. That was stronger than necessary, see Section 6.4.) (A) is a condition on the classes of single realizations, and (B) asks whether two given groups pack together into a realization.

**Remark 6.2 ((N1) implies (A) and (B)).** Under (N1) all copies of $u$ lie in $g$. So the other classes of $R$ do not contain $u$, and for T2 they have at most the element $v$ in common with $g$. The two members of $\varepsilon(g)$ contain $\mu(u)+1$ copies of $u$ together, so they are not disjoint parts of $W$. Hence admissible sets are admissible\*, and every move (N) is a move (N\*) (the two decodings agree, since both are the inverse of $e_X$ on $e_X(D)$).

### 6.2 The move preserves the diagram

**Lemma 6.3 (decoding).** Let $X$ satisfy (B) and let $f\in D$. If $g\in X$ and $\varepsilon(g)$ is a sub-multiset of $e_X(f)$, then its two members come from one member of $f$, and this member is $g$. Hence the map $c_X$ that replaces every sub-multiset $\varepsilon(g)$, $g\in X$, by $g$ is well defined on $e_X(D)$, and $c_X(e_X(f))=f$. In particular $e_X$ is injective on $D$.

*Proof.* Every member of $e_X(f)$ comes from a member of $f$, which we call its source: the member itself, or the member of $f\cap X$ that was expanded. It is a subgroup of its source. Let $\varepsilon(g)=\lbrace p,q\rbrace$ be a sub-multiset of $e_X(f)$. If $p$ and $q$ have different sources $s_1,s_2$ (different members of the multiset $f$), then $\lbrace p,q\rbrace\preceq\lbrace s_1,s_2\rbrace\preceq f$, so $\varepsilon(g)\in D$, against (B). So they have one source $s$. Then $s\in X$, since a member outside $X$ contributes only itself, and $\varepsilon(s)=\varepsilon(g)$. An expandable group is determined by its expansion: $\lbrace uu,uv\rbrace$ with $u\ne v$, $\lbrace uu,uu\rbrace$ and $\lbrace uu,uuv\rbrace$ are different types of families, and each determines $u$ and $v$. So $s=g$. Hence the sub-multisets of the form $\varepsilon(g)$ are exactly the expansions of the members of $f\cap X$. They are disjoint, because two of them with a common member would give a sub-multiset $\varepsilon(g)$ with different sources. Replacing them gives $f$. $\square$

**Lemma 6.4 (one branch).** Lemma 3.2 holds for admissible\* sets $X$.

*Proof.* *Part 1* is (N2).

*Part 2.* The members of $e_X(R)$ are subgroups of classes of $R$, so their subgroups $h$ satisfy $\lbrace h\rbrace\preceq R$. A subgroup of a class outside $X$ is not in $X$ by part 1. The subgroups of the members of $\varepsilon(g)$, $g\in R\cap X$, are pairs, which are not expandable, and for $g=uuuv$ also $uuv$. If $uuv\in X$, then $\varepsilon(uuv)=\lbrace uu,uv\rbrace$ would pack into $uuuv$, against (B).

*Part 3.* Let $g_1,\ldots,g_s$ be the members of $R$ in $X$, with apexes $u_1,\ldots,u_s$. By (A), $g_i$ contains $u_j$ at most once for $i\ne j$. Let $R_0=R$, and let $R_j$ be $R_{j-1}$ with $g_j$ replaced by the two members of $\varepsilon(g_j)$, so $R_s=e_X(R)$. Every member of $R_{j-1}$ other than $g_j$ is a subgroup of a class of $R$ other than $g_j$. So (A) holds for $g_j$ in $R_{j-1}$: the other members contain $u_j$ at most once and, for T2, have at most one element in common with $g_j$. Let $E_j$ replace, in a family, every member $g_j$ by $\varepsilon(g_j)$ and, if $g_j=u_j^3v_j$, also every member $u_j^3$ by $\lbrace u_ju_j,u_ju_j\rbrace$. We claim that $E_j$ is an order isomorphism ${\downarrow}R_{j-1}\to{\downarrow}R_j$.

- *T2.* $g_j$ is adjacent to no other member of $R_{j-1}$, and the same holds for the members of $\varepsilon(g_j)$ and the other members of $R_j$. By [P5, Theorem 2.2] both intervals are products, with equal factors for the other components, and on the factor of $g_j$ the map is the isomorphism of squares ${\downarrow}\langle uuv\rangle\to{\downarrow}\langle uu,uv\rangle$ of Lemma 3.2.
- *T3a and T3b.* This is rule R2 with $k=3$: the other members contain $u_j$ at most once, which is the hypothesis of [P5, Theorem 5.2]. By the proof given there (Lemma 5.1 of [P5] with $s=u_jv_j$, or separate components for T3a), the isomorphism is $\Phi_0$ on the members that divide $g_j$ and do not divide another member, and the identity on all other members and on copies of $u_jv_j$. Here $\Phi_0:{\downarrow}\langle g_j\rangle\to{\downarrow}\varepsilon(g_j)$ is the isomorphism listed in Lemma 3.2. It replaces the members $u_j^3$ and $u_j^3v_j$ and fixes everything else, so it is compatible with adding $\langle u_jv_j\rangle$: this concerns only $\varnothing\mapsto\langle u_jv_j\rangle$ and $\langle u_ju_j\rangle\mapsto\langle u_ju_j,u_jv_j\rangle$. A member $u_j^3$ or $u_j^3v_j$ of an element of ${\downarrow}R_{j-1}$ divides no other member. So the isomorphism is $E_j$.

It remains to show $E_s\circ\cdots\circ E_1=e_X$ on ${\downarrow}R$. Let $f\preceq R$. By part 1 every member of $f$ in $X$ is some $g_i$ or $u_i^3$ with $g_i=u_i^3v_i$. It is expanded by $E_i$. For $j\ne i$, $E_j$ changes neither it nor the members of its expansion: $E_j$ changes only members that contain $u_j$ at least twice, and all these groups are subgroups of $g_i$. Members of $f$ outside $X$ are not changed by any $E_j$, because $g_j\in X$ and, by (N3), $u_j^3\in X$ if $g_j=u_j^3v_j$. $\square$

**Theorem 6.5.** Proposition 3.3, Theorem 3.4 and Theorem 4.2 hold with "admissible\*" and "(N\*)" instead of "admissible" and "(N)". So a move (N\*) induces an isomorphism of the diagrams, hence of the intervals, which preserves all marks. Conversely, an isomorphism of diagrams for which the sets $X,X'$ of Theorem 4.2 are admissible\* is the map of a move (N\*).

*Proof.* The proofs use (N1) only through Lemmas 3.1 and 3.2. Of Lemma 3.1 they use that $e_X$ is injective on $D$ with inverse $c_X$, which is Lemma 6.3. Lemma 3.2 is replaced by Lemma 6.4. In part (a) of the proof of Theorem 4.2, the proper subgroups of $C=uuuv\in X$ outside $X$ are $uu,uv,uuv$: $uuu\in X$ by (N3), and $uuv\notin X$ by part 2 of Lemma 6.4. $\square$

### 6.3 Decision

**Proposition 6.6 (canonical sets).** Lemma 4.4 and Corollary 4.5 hold for (N\*): an isomorphism $\alpha$ of diagrams is the map of a move (N\*) if and only if its canonical sets $X_0,X_0'$ are admissible\*.

*Proof.* Let the move be given by $(Y,Y',\varphi)$. As in Lemma 4.4, $X_0\subseteq Y$. (A) and (B) are conditions on single groups $g$ and do not mention the rest of the set, so they are inherited by subsets. The proof of (N2) in Lemma 4.4 uses only (N2) for $Y$, the equation $e_{Y'}\alpha=\varphi e_Y$ and the lower intervals of $\langle u^3v\rangle$ and $\langle t^3w\rangle$. (N3) holds for every isomorphism of diagrams. The converse is Theorem 6.5. $\square$

**Remark 6.7 (an invariant).** ANS-352 (its Section 5.2) shows that the following property is invariant under (i)–(iv), (B′) and (N), acting on lists of presentations: some presentation in the list has realizations $R,S$ and classes $C\in R$, $E\in S$ with $\lvert C\rvert,\lvert E\rvert\ge5$, $C\notin S$, $E\notin R$ and $\lvert C\cap E\rvert\ge2$. It is invariant under (N\*) too. Groups of size at least 5 are not in $X$ and are mapped by $\psi$ to groups of the same size (their lower intervals have the same rank). $e_X$ and $c_{X'}$ do not create or remove such groups, so by (b) the realizations that contain them correspond. A pair contained in $C$ and $E$ is not expandable, so by (a) its image is contained in $\psi(C)$ and $\psi(E)$. So a pair of presentations with isomorphic diagrams, only one of which has the property, would show that (i)–(iv), (B′) and (N\*) are not sufficient. We have no such pair.

### 6.4 Tests of Sections 3, 4 and 6

The random tests of the first version did not require the random pairs to be sum-free. (The lemmas on $D$ do not use this.) They were repeated with reduced sum-free pairs only (`randtest.py`, output `randtest.log`; the counts depend on the time limit).

*Lemmas 3.1, 3.2, 6.3, 6.4.* For random pairs and the largest set $X$ with the stated properties: $e_X$ is injective, $c_Xe_X=\mathrm{id}$ with the decoding of Lemma 6.3, $e_X({\downarrow}R)={\downarrow}e_X(R)$ and $f\preceq g\iff e_Xf\preceq e_Xg$ for every $R$.

| $X$ | tests | failures |
|---|---|---|
| admissible | 2,986 | 0 |
| admissible\* | 3,693 (of them 1,138 violate (N1)) | 0 |
| control: (N2), (N3) hold, (A) or (B) fails | 2,683 | 2,683 |
| control: (A), (B), (N3) hold, (N2) fails | 996 | 996 |

*Theorems 4.2 and 6.5.* All automorphisms of random diagrams and isomorphisms between random pairs with equal invariants (at most 500 for each pair), sorted by their canonical sets. "Expansion form" means that $\psi$ satisfies (a), (b), (c) and $c_{X'}\psi e_X=\alpha$ on all of $D$.

| canonical sets | number | expansion form |
|---|---|---|
| both empty | 52,456 | all |
| admissible, not both empty | 55,284 | all |
| admissible\*, (N1) fails | 44,767 | all |
| (N2) holds, (A) or (B) fails | 4,332 | none |
| (N2) fails | 8,357 | none |
| contain a group that is not expandable (for example $u^4$) | 2,954 | not applicable |

(N3) never failed, as Lemma 4.4 predicts. The rows with "none" in this table and the two controls above suggest that (A), (B) and (N2) are also necessary for the expansion form. This is an observation; we did not prove it. With the stronger condition (A) of `r7.md`, a run of the same test found 298 isomorphisms of expansion form that violated (A). Example: $W=\lbrace10^4,12^2\rbrace$, $y=\lbrace22,42\rbrace$, with the realization $\lbrace10{\cdot}10{\cdot}10{\cdot}12,\ 10{\cdot}12\rbrace$ and $X=X'=\lbrace10{\cdot}10{\cdot}10,\ 10{\cdot}10{\cdot}10{\cdot}12\rbrace$. This led to the present form of (A), which is the hypothesis of [P5, Theorem 5.2].

*Case 117.* Of the 1,440 isomorphisms, 144 are moves (N) and 720 are moves (N\*). The other 720 violate (N2) and are not of expansion form.

## 7. Rank seven [computed; not refereed]

### 7.1 The 20 pairs of moves.md Section 19

The pairs were supplied as integer presentations ([`r7pairs.txt`](../scripts/general-intervals/v26/moves/r7pairs.txt)). Numbers 18–20 are the three pairs formed from three classes with one interval, so they are not independent. `runpairs.py 20` checked for each pair that both sides are reduced and sum-free of rank seven, enumerated all isomorphisms of the diagrams, and tested them. **For none of the 20 pairs does an isomorphism map groups to groups in both directions.** So by Corollary 4.3 none is joined by a local gluing. (This was a result of an earlier search; it is confirmed here independently.) No pair has a class common to all realizations.

| pair | elements | $\lvert D\rvert$ | realizations | isomorphisms | (N) | (N\*) | expanded groups, one isomorphism (left ; right) |
|---|---|---|---|---|---|---|---|
| 1 | 213 | 233 | 3 | 12 | all | all | – ; 7·10·10, 9·9·9 |
| 2 | 330 | 348 | 3 | 1,152 | all | all | – ; 4·20·20, 11·11·20 |
| 3 | 309 | 331 | 3 | 1,152 | 0 | all | – ; 11·11·16, 11·12·12 |
| 4 | 301 | 333 | 4 | 192 | all | all | – ; 8·8·11, 11·11·11 |
| 5 | 332 | 350 | 3 | 6,912 | all | all | – ; 8·18·18, 12·12·18 |
| 6 | 244 | 262 | 3 | 1,440 | all | all | – ; 3·3·22, 12·22·22 |
| 7 | 254 | 268 | 3 | 240 | all | all | – ; 8·8·11, 11·11·11 |
| 8 | 345 | 381 | 4 | 4,608 | all | all | – ; 2·22·22, 13·13·20 |
| 9 | 298 | 318 | 3 | 2,880 | all | all | – ; 13·22·22, 15·21·21 |
| 10 | 288 | 302 | 3 | 576 | all | all | – ; 4·16·16, 12·12·12 |
| 11 | 284 | 302 | 3 | 1,152 | all | all | 15·15·18, 15·21·21 ; – |
| 12 | 300 | 333 | 4 | 12 | 0 | all | – ; 8·19·19, 13·13·20 |
| 13 | 356 | 395 | 4 | 12 | 0 | all | – ; 5·5·6, 6·6·9 |
| 14 | 233 | 253 | 3 | 144 | all | all | – ; 8·8·9, 9·9·11 |
| 15 | 254 | 274 | 3 | 12 | all | all | – ; 6·6·9, 6·11·11 |
| 16 (Example 18.1) | 266 | 284 | 3 | 144 | all | all | – ; 1·9·9, 1·13·13 |
| 17 | 249 | 269 | 3 | 1,152 | all | all | – ; 3·3·11, 9·11·11 |
| 18 | 220 | 238 | 3 | 72 | all | all | – ; 8·11·11, 10·10·10 |
| 19 | 220 | 238 | 3 | 72 | all | all | 1·1·14 ; 3·3·3 |
| 20 | 220 | 238 | 3 | 72 | all | all | 6·6·11, 8·11·11 ; – |

So (N) joins 17 of the 20 pairs and (N\*) joins all 20. In every pair at least one isomorphism is also a move (B′) whose units are the expanded classes and their images (`units.py`, output `units.log`), which confirms the statement of moves.md that (B′) joins all 20.

### 7.2 A sample of the list of types with an unprotected element of type $\Delta$

This list (output of the enumeration of Theorem 9.61, not included) has 821,612 sets of types with equal interval invariant. Three random samples of about 1% each were split into classes up to local gluing by [`tdiag_lg.cpp`](../scripts/general-intervals/v26/moves/tdiag_lg.cpp), a copy of the published `tdiag.cpp` that also marks the families with one member. The 24,381 sampled sets are about 2.9% of the list. One of the three runs was stopped by a time limit, so the number of sets actually compared is somewhat smaller. 13 sets split, each into two classes. This step works with types and does not depend on integer forms.

In `r7.md`, 3 of the 26 integer forms used in the next step were not faithful, for the reason given in Section 5.0 (659106, 418648: $y$ meets $W$; 351847: not sum-free). All 26 were made again, with the hash of the type checked (`fix13.py`). The results did not change.

| set (lines of `reps.txt`) | $\lvert D\rvert$ | realizations | common classes | isomorphisms | (N) | (N\*) | (B′) |
|---|---|---|---|---|---|---|---|
| 1931716/1931718 | 558 | 4 | 0, 0 | 48 | all | all | **none** |
| 415894/415947 | 414 | 4 | 0, 0 | 1,440 | all | all | yes |
| 1312528/1312531 | 273 | 4 | 1, 1 | 1 | all | all | yes |
| 314641/314654 | 384 | 4 | 2, 1 | 4 | all | all | yes |
| 474536/474537 | 240 | 3 | 1, 2 | 2 | all | all | yes |
| 659106/659113 | 264 | 4 | 1, 1 | 2 | all | all | yes |
| 385164/385175 | 416 | 4 | 2, 1 | 48 | 16 | all | yes |
| 391279/391280 | 460 | 5 | 2, 1 | 2 | 0 | all | yes |
| 380650/380653 | 240 | 3 | 3, 2 | 4 | 0 | all | yes |
| 351847/351872 | 412 | 5 | 2, 1 | 4 | 0 | all | yes |
| 418648/418658 | 432 | 4 | 2, 1 | 8 | 0 | all | yes |
| 700488/700494 | 240 | 4 | 1, 1 | 1 | 0 | all | yes |
| 1088640/1088642 | 174 | 2 | 2, 2 | 2 | 0 | all | yes |

"Common classes" is the number of classes common to all realizations on each side; "yes" means that at least one isomorphism is a move (B′).

**The set 1931716/1931718 is of the same kind as the 18 intervals of rank six.** Representatives: $W=\lbrace32,35^2,73^2,76,152^3,190,266,272\rbrace$, $y=\lbrace108,298,304,342,456\rbrace$ and $W'=\lbrace20,26^2,35^2,40,41^3,42,51,72\rbrace$, $y'=\lbrace61,82,92,112,123\rbrace$, with 528 elements. No isomorphism is a move (B′). Proof by finite computation (`nob.py`): in a move (B′) every group that is not mapped to a group is contained in a class of a unit, on both sides. All units (Definition 19.1 of moves.md) were listed, 7 and 11, and for each of the 48 isomorphisms some group that is not mapped to a group is contained in no class of any unit. One isomorphism is the move (N) with $X=\lbrace35{\cdot}35{\cdot}272,\ 73{\cdot}73{\cdot}152\rbrace$ and $X'=\lbrace26{\cdot}26{\cdot}40,\ 35{\cdot}35{\cdot}42\rbrace$. The same computation for the 18 intervals of rank six finds no move (B′) between the representatives.

**What this shows.** In rank seven every pair tested is joined by a single move (N\*), and also by a single move (N) or (B′). So no pair tested needs (N\*) if (N) and (B′) are both allowed; (N\*) replaces the two by one move there. This is a sample of one list; nothing is claimed for the other sets of rank seven.

### 7.3 Random pairs with isomorphic diagrams

`pairtest2.py` generates random reduced sum-free pairs with at least two realizations and at most 10 elements in $W$, and collects pairs with isomorphic diagrams that are not joined by a local gluing. Two runs gave 130 such pairs: 55 are joined by a move (N), 69 more by a move (N\*), and 6 by neither. In these 6 the canonical sets of the smallest isomorphism consist of one group $u^4$, which is not expandable. Each of the 6 is joined by a move (B′) (`u4.py`). So rule R2 with $k=4$ occurs in small examples and is not covered by (N\*); in the examples found, the class $u^4$ belongs to a unit, and (B′) covers it.

## 8. What is open

1. **Sufficiency in every rank.** Not shown. By Theorem 9.84 an isomorphism of intervals gives an isomorphism of diagrams, and by moves.md Section 23 (3) this is a compatible family of isomorphisms of branches. By [P5, Theorem 1.2] each of these is, after passing to normal forms, a gluing composed with automorphisms of nine kinds of small components. It is not known how to choose the normal forms consistently in all branches. A class that is rewritten in one branch may be a proper subgroup of a class of another branch; there (N2) fails.
2. **Isomorphisms that are not moves (N\*).** (i) (N2) fails, as for 720 isomorphisms in case 117. In all examples found there was another isomorphism between the same presentations that is a move (N\*) or (B′). (ii) Rule R2 with $k=4$. For $u^4v$ the isomorphism of [P5, Theorem 5.2] is not member by member: it maps $\langle u^2,u^2v\rangle$ to $\langle u^3v\rangle$. For $u^4$ the group $u^4$ is replaced by $\lbrace u^2,u^3\rbrace$. If the class lies in a unit, (B′) applies. A common generalization of (N\*) and (B′), in which such a class need not lie in a unit, is not formulated. (iii) The exceptional components of [P5, Theorem 1.2], for example the exchange of $\langle u^4\rangle$ and $\langle u^3,u^2\rangle$.
3. **The strategy of ANS-352, Section 5.4 (conjectural).** Fix an isomorphism of the diagrams of $P$ and $Q$ and let $\delta$ be the number of elements of $D$ that are represented by a family with one member in exactly one of $P$, $Q$. With the notation of Theorem 4.2, $\delta=\lvert X\rvert+\lvert X'\rvert$, and $\delta=0$ means a local gluing. The strategy asks for a move that decreases $\delta$ whenever $\delta>0$. Three remarks.
   - If $X$ and $X'$ are admissible\*, one move (N\*) leads from $\delta$ to $0$ (Theorem 6.5). So only isomorphisms outside this case matter.
   - The elements cannot be corrected one at a time. In the 17 intervals of Table 5.2 the smallest $\delta$ over all isomorphisms between the two classes is 4, and in case 117 it is 3 (computed). Local gluings do not change $\delta$. If the list in rank six is complete, these intervals have no presentation outside the two classes. So any chain of presentations of the same interval that joins the two classes contains a step that changes at least 4 (or 3) elements at once. The reason is that an intermediate choice of simple elements need not come from a pair $(W,y)$. A proof has to find a set of groups that can be changed together, not a single group.
   - The strategy fixes an isomorphism, but the choice matters: in case 117, 720 isomorphisms are not of expansion form and 720 are. A weaker statement would be sufficient: among the isomorphisms between two given presentations, one with smallest $\delta$ is a move (N\*), or some move decreases the smallest $\delta$. For the 18 intervals, the 20 pairs and the 13 sets, an isomorphism with smallest $\delta$ is a move (N\*). We have no proof of a general statement.
4. **Rank seven.** About 97% of the list of Section 7.2 was not compared.
5. **Necessity of (A), (B), (N2)** for the expansion form (Section 6.4): observed, not proved.
6. **The list of rank six.** The consequence in Section 5.2 depends on Theorem 9.54 and on moves.md Section 20.5. Neither was repeated here.

## 9. Files

The working folder contained the following files; those published are in [`v26/moves/`](../scripts/general-intervals/v26/moves/). `lib.py` (diagrams; refuses pairs that are not reduced and sum-free), `moveN.py` (Definitions 2.1–2.3 and 6.1, decoding of Lemma 6.3, `canon` = canonical sets), `strict.py` (faithful integer forms, hash of the type), `fix18.py`, `fix13.py`, `L18.pkl`, `L13.pkl` (representatives), `recls.py` (step 5.1 repeated), `runpairs.py` (all isomorphisms, for the 18 intervals, the 20 pairs and the 13 sets; outputs `p18.log`, `p20.log`, `p13.log`), `sixpairs.py`, `table18.txt` (Table 5.2; made by `moves25/table18.py`), `randtest.py`, `randtest.log`, `formex.py` (Section 6.4), `units.py`, `units.log`, `nob.py` ((B′)), `pairtest2.py`, `u4.py` (Section 7.3), `build.py`, `tail.md` (assembly of this file). From the first version: `moves25/find18.py`, `cls18.py`, `keep.pkl`, `cand2.txt`, `r7pairs.txt`, and `moves25/r7/` (samples of rank seven).
