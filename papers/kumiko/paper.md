Rendering note: GitHub-flavoured Markdown with MathJax; inline mathematics uses single dollar signs.

# Incense games and partitions of multisets: counting the answers of kumikō

2026-12-19 (version 1)

> **Status and provenance.** This draft was produced by AI systems: Anthropic Claude as author and as research agent; OpenAI Codex as referee of the first draft (report ANS-284), whose corrections are applied here. **No human has verified any proof, computation, or description.** Novelty is claimed only in the form "not found in what we could access" (Section 10). The descriptions of incense-game rules are taken from publicly accessible sources cited row by row. They are not an official statement of any school of kōdō, and practice differs between schools, books, and periods. Each mathematical statement is labelled **[proved]** (a proof is given here), **[computed]** (checked by exhaustive computation only), or **[known]** (stated in the literature or a standard method; the source is named). References marked "not opened by us" were suggested by the referee and have not been checked by the author.

## Abstract

In a *kumikō* (組香), an incense game of the Japanese art of kōdō, a host burns a sequence of incense packets and the guests judge which burnings were the same incense, or name them. The best-known case, *Genji-kō*, has 52 answers, the Bell number $B_5$. Edo-period mathematicians computed Bell numbers in this setting, as Dou, Hwang and Li have examined in detail.

Many kumikō differ from Genji-kō. In the games studied here, kinds come in fixed numbers of packets, some packets may be removed unseen, and only some kinds are made known in advance by trial burnings (*kokoromi*, 試香). We tabulate the rules of eleven game descriptions or variants from public sources, chiefly a modern transcription of *Kōsei jitchūkō no ki* (1739). We then fit them into one model: a play is a word, and an answer is a word modulo renaming of the kinds without trial.

Most of the tools are standard, and we say so:
- labelled-product generating functions for counting answers;
- the identification of multiset partitions with the orbit poset $\Pi_n/S_\lambda$ (Babson–Hersh);
- intersection matrices of pairs of set partitions (Duchamp et al.);
- inclusion–exclusion for hit polynomials.

What we add:
- the application of these tools to kumikō, with the resulting tables (2800 and 16800 answers for the two forms of jitchū-kō, the hit distributions, the 91 relative positions in Genji-kō);
- a theorem on the most probable diagram when $n$ packets are drawn from $k$ kinds of $c$ packets each, with an exact uniqueness criterion. In Genji-kō the unique most probable diagram is the all-different one, *Hahakigi*, with probability $625/10626$ rather than $1/52$;
- observations on the order-convexity of the set of possible answers in the partition lattice;
- a finite generating function, due to the referee, for the Möbius numbers in the equal-capacity case.

## 1. Introduction

Kōdō (香道) is the Japanese art of appreciating aromatic wood, in which one "listens to" (聞く) incense. Its games, *kumikō* (組香), set a literary or seasonal theme. Guests listen to a sequence of burnings and record which burnings they judged to be the same, or name them. This general description follows the Japanese Wikipedia article "香道" and the pages of the site *Kōen gayū* (香筵雅遊) cited in Section 2.

In **Genji-kō** (源氏香), five packets are drawn from 25 (five kinds, five packets each) and burned. The guest draws five vertical bars and joins the bars judged to be the same incense. The 52 diagrams are named after 52 of the 54 chapters of *The Tale of Genji*. They are the set partitions of a 5-set, so $52=B_5$.

Dou, Hwang and Li [DHL] examine how Matsunaga Yoshisuke (松永良弼, *Danren sōjutsu*, 1726) computed Bell numbers by a method involving Stirling numbers of the first kind. They also examine Arima Yoriyuki (有馬頼徸, *Danren henkyoku hō*, 1763), who according to [DHL] gives the recurrence and counts set partitions with a prescribed multiset of block sizes. OEIS A000110 links to pages on Genji-kō diagrams.

Several of the games we tabulate differ from Genji-kō in three ways:
1. **Fixed packet numbers.** In jitchū-kō (十炷香) three kinds are burned three times each and a fourth, the "guest" incense (客香), once.
2. **Removal.** In kurabe-uma-kō (競馬香), twelve packets remain for the main round, and two of them are removed unseen before ten are burned.
3. **Trial burnings.** Kinds burned first under their names can later be named. The others can only be compared.

The answer space then sits between set partitions and words, and the true play restricts which answers are possible.

**What this paper does.** Section 2 tabulates the rules with sources. Section 3 gives a model covering these features.

Sections 4–6 and 8 apply standard tools, credited where they are used. Their content here is the application to the games and the resulting numbers:
- §4: labelled products of exponential generating functions;
- §5: the orbit-poset description of multiset partitions;
- §6: intersection matrices;
- §8: hit polynomials.

Section 7 contains the one extremal theorem we have not found stated elsewhere, the most probable diagram. Section 9 records order-convexity observations and the referee's Möbius generating function.

The companion papers in the same repository study the refinement poset $V_\lambda$ of partitions of a multiset, equivalently the poset of unordered factorizations of an integer. Section 5 explains where that poset appears in kumikō.

## 2. Rules of the games

### 2.1 Sources

All URLs were accessed on 2026-12-19 (JST).

- **[K]** *Kōsei jitchūkō no ki* (校正十炷香之記), ed. Ōeda Ryūhō (大枝流芳), Genbun 4 (1739). We use the transcription published on *Kōen gayū*: https://kazz921.sakura.ne.jp/kosyo/koudou_taikan/08%20kosei10konoki.pdf .
  - It describes ten games and states that they are "the order of the games of the Oie house; the Shino house follows it as well" (右の十組の香は御家の組香の次第なり 志野家もこれに随う). We attribute this statement to the text and do not generalize it to other periods or to present-day schools.
  - Our reading was made by an AI research agent. The author checked the passages on jitchū-kō, kotori-kō and kagetsu-kō against the transcription. The transcription interleaves pages, so some passages are hard to attribute.
- **[WP]** Japanese Wikipedia, "香道" (https://ja.wikipedia.org/wiki/香道) and "香の図" (https://ja.wikipedia.org/wiki/香の図).
- **[NKD]** *Seisenban Nihon kokugo daijiten* (精選版 日本国語大辞典), via Kotobank: 系図香 (https://kotobank.jp/word/系図香-1309075), 小鳥香 (https://kotobank.jp/word/小鳥香-2039568).
- **[CK]** Blog *Chakō shōyō* (茶香逍遥):
  - keizu-kō, giving the Shino- and Oie-school names after Honma Yōko, *Kōdō no bunkashi*: https://watayax.com/2020/05/01/keizu-kou/
  - sanshu-kō: https://watayax.com/2024/07/03/sannshukou-2/
  - jisshu-kō: https://watayax.com/2017/12/07/jusshukou/
  - games with at most three burnings: https://watayax.com/2020/11/10/shukkousuu3/
  - kurabe-uma-kō as explained by a Shino-school teacher: https://watayax.com/2023/05/04/keiba-kou/
- **[KG]** *Kōen gayū*:
  - on kumikō and the structural formula: https://kazz921.sakura.ne.jp/kumiko/kumiko.html
  - Genji-kō: https://kazz921.sakura.ne.jp/kumiko/genjiko/genjikou.html
  - hana-awase-kō, which inherits the structure of kotori-kō: https://kazz921.sakura.ne.jp/monthly/15monthly3/monthly3.html
- **[AS]** Asano, column 組香について (2), (3): https://www.kigusuri.com/kampo/asano/asano_23.html , https://www.kigusuri.com/kampo/asano/asano_24.html .
- **[AT]** glossary entry 宇治山香: https://www.aroma-taku.com/page/1775 .
- **[KS]** page on Genji-kō: https://kirara-sha.com/cafe_info/schole/genjiko/ .

### 2.2 Table of rules

Notation: $a\times b$ means $a$ kinds of $b$ packets each. "Trial" lists the kinds burned first under their names. A dash means "not confirmed in our sources".

| Game | Prepared | Trial | Main round (本香) | Answer | Scoring | Sources |
|---|---|---|---|---|---|---|
| Genji-kō 源氏香 | 5×5 = 25 | none | 5 packets taken from the shuffled 25 | diagram joining equal burnings; 52 diagrams named by chapters | full answer recorded as 玉; one article gives 1 point per item (not confirmed in a primary source) | [WP], [KG], [KS] |
| Keizu-kō 系図香 | 4×4 = 16 | none | 4 packets from 16 | 4-bar diagram, 15 diagrams; names differ between Shino and Oie schools | strong and weak hits, 正 / 傍 ([K]); criteria not confirmed | [NKD], [CK], [K] |
| Sanshu-kō 三種香 | 3×3 = 9 | none | 3 packets from 9 | 3-bar diagram, 5 diagrams; names differ between *Kōdō ran no sono* (1737), *Kōdō shizuga no ume* (1748) and a Shino-school list | — | [CK] |
| Jitchū-kō, no trial 十炷香 | 一, 二, 三: 3 each; 客: 1 | none | all 10 | cards with relative labels (see below) | a guest-incense hit is scored "一客は点四つ 二からは点二" (plausibly 4 points if one guest alone hits, 2 each otherwise; reading not settled); a hit is judged by the joining of earlier and later burnings | [K] |
| Jitchū-kō with trials (Jisshu-kō 十種香 in the Shino school, Hōrai jitchū-kō 蓬莱十炷香 in the Oie school, per [AS]) | 一, 二, 三: 4 each; 客: 1 (13 packets) | 一, 二, 三 | the remaining 3+3+3+1 = 10 | names 一, 二, 三, 客 by cards or on paper | — | [CK], [AS] |
| Kurabe-uma-kō 競馬香, version A | 一, 二, 三: 4 each; 客: 3 | 一, 二, 三 | 12 remain; 2 removed; 10 burned | names, by cards | team totals move horses on a board; details in source | [CK] (keiba-kou) |
| Kurabe-uma-kō, version B | 4×4 = 16 | all four kinds | 12 remain; 2 removed; 10 burned | which trial each burning matches | team totals; one point mounts the rider, then 4 squares per point; rules for falling | [WP] |
| Kiku-awase-kō 菊合香 | 秋風 4 (1 for trial), 白菊 3 | 秋風 | 3+3 shuffled; 2 removed; 4 burned | 秋風 or 白菊 for each burning | the record is annotated 菊, 花 or 波 according as the guest's answer has more 白菊, equal numbers, or more 秋風 | [WP] |
| Uji-yama-kō 宇治山香 | 5×2, kinds named by the five lines of a poem | all five | 1 of the remaining 5 | the line | point for a hit | [AT], [CK], [K] |
| Kotori-kō 小鳥香 | 5×2, arranged as two groups 一二三四五 | none | one packet exchanged between the groups, then one group of 5 burned | one of 11 bird names; equal kana mark equal burnings, e.g. 一二三三四 = いしたたき | point for a hit | [NKD], [K], [KG] |
| Kagetsu-kō 花月香 | 6×2 (花一–三, 月一–三) | all six | packets taken from the remaining six; number of burnings not confirmed; a supplementary guest incense may be added | names, or 客 | points and stars; details in [K] | [K] |

**Remarks on the table.**
1. *Trials in jitchū-kō.* [AS] says in its text that trials cover "the four kinds" but its own table gives no trial for 客, and [CK] agrees with the table. With one 客 packet, a trial of 客 would leave nine packets for the main round, contradicting the ten burnings. **Our model follows the three-trial version.**
2. *Relative labels in the no-trial jitchū-kō.* In [K] the first burning receives card 一. A later burning judged equal to an earlier one receives that card, and a burning judged new receives the next label in the order 二, 三, 客.
   - If the incense of the first burning never recurs, [K] calls it the "first guest" (初客), and two 一 cards are left over.
   - The labels are therefore not the physical kinds. The label 客 need not mark the single-packet incense.
   - What a *correct* card sequence conveys is the partition $\ker w$ of the ten positions. In it the physical guest incense is the unique singleton block.
3. Further games in [K] (kakkō-kō 郭公香, ko-gusa-kō 小草香, takiawase jitchū-kō 十炷香焼合) and in [WP] (ayame-kō 菖蒲香) are not used below.

**Not confirmed:**
- the present-day scoring of jitchū-kō and the use of the terms 皆 and 叶;
- the number of burnings in kagetsu-kō, which leaves its answer count undetermined;
- the criteria for 正 and 傍 in keizu-kō;
- the rules of nanori-kō, takitsugi-kō, yakazu-kō and kuretake-kō, for which we found no public description.

That *Hahakigi* is the all-different Genji diagram is stated in [KS] and in a blog citing *Digital Daijisen* (https://bitterharvest.hatenablog.com/entry/2025/06/17/202448). We did not check the other 51 chapter assignments, so the only chapter named below is *Hahakigi*.

## 3. Model

### 3.1 Plays and answers

- Let $K=\{1,\dots,k\}$ be the kinds and $m=(m_1,\dots,m_k)$ the **capacities**: the numbers of packets available for the main round, after trial packets have been set aside.
- The host burns $n\le|m|$ packets. A **play** is the word $w\in K^n$ of kinds burned. Its **content** $a$, with $a_i=|w^{-1}(i)|$, satisfies $a\le m$ and $|a|=n$, and $a=m$ when all packets are burned.
- Let $L\subseteq K$ be the kinds with a trial and $U=K\setminus L$ the others.

The **answer class** of a word $v\in K^n$ is
$$[v]=\{\sigma\circ v:\ \sigma\in\mathrm{Sym}(K),\ \sigma|_L=\mathrm{id}\}.$$
This is an orbit in all of $K^n$. When capacities in $U$ are unequal, renamings need not preserve feasibility, so we do not restrict the action to feasible words. A class is a **possible answer** if it contains a play of positive probability.

- If $U=\emptyset$, classes are words.
- If $L=\emptyset$, $[v]$ is determined by $\ker v$, a set partition of $[n]$.
- If $|U|=1$, the unlabelled kind is identified by elimination, and $[v]=\{v\}$.

### 3.2 The games in the model

| Game | $m$ | $n$ | $L$ |
|---|---|---|---|
| Genji-kō / keizu-kō / sanshu-kō | $(5^5)$ / $(4^4)$ / $(3^3)$ | 5 / 4 / 3 | $\emptyset$ |
| Jitchū-kō, no trial | $(3,3,3,1)$ | 10 | $\emptyset$ |
| Jitchū-kō with trials | $(3,3,3,1)$ | 10 | $\{1,2,3\}$ |
| Kurabe-uma-kō A / B | $(3,3,3,3)$ | 10 | $\{1,2,3\}$ / $K$ |
| Kiku-awase-kō | $(3,3)$ | 4 | $\{1\}$ |
| Uji-yama-kō | $(1^5)$ | 1 | $K$ |

Versions A and B of kurabe-uma-kō have the same answers, since $|U|\le1$. Kotori-kō uses an exchange rather than removal and is treated directly in Section 7.

### 3.3 The structural formula

[KG] describes a notation for kumikō attributed there to Sanjōnishi Gyōzan (三条西尭山) of the Oie school, devised in the early Shōwa period.
- Kinds are written with their numbers of packets.
- A mark T indicates trial packets.
- A minus sign indicates packets removed unseen.
- An integral-like sign indicates an exchange.
- A game may have several rounds (段).

The data $(m,n,L)$ retain the main-round information of a one-round formula that this model uses. They do not record every detail, such as the order of trials. We describe the notation only as reported by [KG].

### 3.4 Random model

We assume that the main-round packets are shuffled and that the $n$ burned packets form a uniformly random ordered selection of distinct packets. The sources' wording (removal "任意に", shuffling "打ち交ぜ", "切り交ぜ") suggests this, but it is a modelling assumption. A word of content $a$ then has probability
$$P(w)=\frac{\prod_i m_i^{\underline{a_i}}}{|m|^{\underline n}},$$
where $x^{\underline j}=x(x-1)\cdots(x-j+1)$ is the falling factorial. The content $a$ is multivariate hypergeometric.

## 4. Counting possible answers

Let $e_d(x)=\sum_{j=0}^{d}x^j/j!$ for $d\ge0$, and put $e_d=0$ for $d<0$. For decreasing capacities $\gamma=(\gamma_1\ge\dots\ge\gamma_u)$, a partition $\lambda$ (written decreasingly) **fits** $\gamma$ if $\ell(\lambda)\le u$ and $\lambda_i\le\gamma_i$ for all $i\le\ell(\lambda)$.

**Lemma 4.1 [proved; an instance of Hall's theorem].** The blocks of a set partition of type $\lambda$ can be assigned injectively to the kinds of $U$, each block no larger than its kind's capacity, if and only if $\lambda$ fits the sorted capacities $\gamma$.

*Proof.* If $\lambda$ fits, send the $i$-th largest block to the $i$-th largest capacity. Conversely, the $i$ largest blocks go to $i$ distinct kinds of capacity $\ge\lambda_i$, so $\gamma_i\ge\lambda_i$. $\square$

Let $d_j(\lambda)$ be the number of parts of $\lambda$ equal to $j$, and
$$F_\gamma(x)=\sum_{\lambda\ \mathrm{fits}\ \gamma}\frac{x^{|\lambda|}}{\prod_i\lambda_i!\,\prod_j d_j(\lambda)!},$$
the exponential generating function of set partitions whose type fits $\gamma$ (the empty partition contributes 1). For equal capacities $\gamma=(c^k)$, $F_\gamma(x)=e_k(e_c(x)-1)$.

**Theorem T1 [proved; standard labelled-product method].** With $\gamma$ the sorted list $(m_i)_{i\in U}$, the number of possible answers is
$$A(m,n,L)=n!\,[x^n]\;F_\gamma(x)\prod_{i\in L}e_{m_i}(x).$$

*Proof.* An answer class is determined by three things:
- the set $S$ of positions carrying labelled kinds;
- the word on $S$;
- the partition of $[n]\setminus S$ into blocks of equal unlabelled kinds.

It is possible exactly when each $i\in L$ is used at most $m_i$ times and the partition's type fits $\gamma$ (Lemma 4.1). Every content $a\le m$ with $|a|=n$ has positive probability. The two conditions concern disjoint sets of kinds and positions. The labelled product of exponential generating functions gives the formula. $\square$

The method is the standard one for labelled structures; the referee points to Flajolet–Sedgewick, *Analytic Combinatorics*, Chapter II (not opened by us). What is specific here is only the choice of factors for trials and capacities.

**Corollary 4.2 [proved].**
1. If $n=|m|$ and all $m_i\ge1$, then $A=n!/\big(\prod_i m_i!\,\prod_j r_j!\big)$, where $r_j$ is the number of kinds in $U$ with $m_i=j$. On words that use every kind, the renamings of $U$ that preserve content permute kinds of equal multiplicity, and they act freely.
2. If $L=\emptyset$ and all capacities equal $c$, then $A=n![x^n]e_k(e_c(x)-1)$, which is the number of partitions of $[n]$ into at most $k$ blocks of size at most $c$. This equals $B_n$ when $k,c\ge n$, as in Genji-kō, keizu-kō and sanshu-kō.
3. If $U=\emptyset$, $A=n![x^n]\prod_i e_{m_i}(x)$, the number of words with content $\le m$.

**Table 4.3 [computed; formula and exhaustive enumeration agree].** `kumiko_table.py`. The comparison of T1 with enumeration on 24 further instances is in `check_formula.py`; the referee independently checked 2973 further instances.

| Game | Possible answers |
|---|---|
| Sanshu-kō, keizu-kō, Genji-kō | 5, 15, 52 |
| Jitchū-kō, no trial | 2800 $=10!/(3!^3\,1!\,3!)$ |
| Jitchū-kō with trials | 16800 $=10!/3!^3$ |
| Kurabe-uma-kō (A or B) | 218400 |
| Kiku-awase-kō | 14 |
| Uji-yama-kō | 5 |
| Kotori-kō | 11 (Section 7) |
| Kagetsu-kō | not determined by the confirmed rules |

The ratio $16800/2800=3!$ is the effect of trials. Without them, the three kinds with three packets can be renamed among themselves.

In jitchū-kō with trials, a guest has twelve cards: 一, 二, 三 and 客, three each ([WP], section on 香札). The words a guest *can submit*, those with each letter used at most three times, number 218400 by Corollary 4.2(3). This is distinct from the 16800 *possible* answers.

**[known]** The number of set partitions of a given type is classical and, according to [DHL], appears in Arima. According to OEIS A102356, the maximum over types of this number is the subject of Knuth, TAOCP 4A, 7.2.1.5, problem 66. We did not consult Knuth directly. Our values for $n\le20$ agree with A102356.

## 5. Reading an answer through the true play

### 5.1 The quotient

In this section the play $w$ is fixed, with content $a$ (all $a_i\ge1$, after deleting unused kinds) and $n=|a|$. Fix distinct primes $p_i$ and put $N=\prod p_i^{a_i}$.
- Let $V_a$ be the set of multisets of nonzero vectors in $\mathbb N^k$ summing to $a$. These are the partitions of the multiset $\{1^{a_1},\dots,k^{a_k}\}$, or, via $v\mapsto\prod p_i^{v_i}$, the unordered factorizations of $N$ into factors $>1$.
- Order $V_a$ by refinement: $u\le v$ if the blocks of $u$ can be grouped so that the group sums are the blocks of $v$.
- For $\tau\in\Pi_n$ put $\Phi_w(\tau)=\{\!\{c_w(B):B\in\tau\}\!\}$, with $c_w(B)=(|B\cap w^{-1}(i)|)_i$. In words, for each group of burnings a guest declared equal, it records which kinds were actually burned.
- Let $S_w=\{g\in S_n:w\circ g=w\}\cong\prod_i S_{a_i}$, a Young subgroup acting on $\Pi_n$.

**Theorem T2 [known: Babson–Hersh; proof written out for completeness].**
1. $\Phi_w:\Pi_n\to V_a$ is surjective and order-preserving.
2. $\Phi_w(\tau)=\Phi_w(\tau')$ if and only if $\tau'\in S_w\tau$.
3. With the orbit order ($O\le O'$ iff some $\tau\in O$, $\tau'\in O'$ have $\tau\le\tau'$), $\Phi_w$ induces an isomorphism $\Pi_n/S_w\cong V_a$. Moreover, if $\Phi_w(\tau)\le\Phi_w(\tau')$, then every element of the fibre of $\Phi_w(\tau')$ lies above some element of the fibre of $\Phi_w(\tau)$, and every element of the fibre of $\Phi_w(\tau)$ lies below some element of the fibre of $\Phi_w(\tau')$.
4. $\Phi_w(\tau)=\{a_1e_1,\dots,a_ke_k\}$ (the factorization $\{p_i^{a_i}\}$) if and only if $\tau=\ker w$.
5. $\tau\le\ker w$ if and only if every block of $\Phi_w(\tau)$ is a prime power. The image of $\{\tau\le\ker w\}$ is the lower interval below $\{p_i^{a_i}\}$, which is isomorphic to $\prod_i\mathrm{Par}(a_i)$ ($\mathrm{Par}(j)$: integer partitions of $j$ under refinement).

*Proof.*
1. Given $v=\{\!\{v_1,\dots,v_s\}\!\}$, split each colour class $w^{-1}(i)$ into sets of sizes $v_1(i),\dots,v_s(i)$, and let $B_j$ be the union of the $j$-th sets. Since $v_j\ne0$, each $B_j$ is nonempty, and $\Phi_w(\{B_j\})=v$. If $\tau\le\tau'$, grouping the blocks of $\tau$ by the block of $\tau'$ containing them shows $\Phi_w(\tau)\le\Phi_w(\tau')$, because $c_w$ is additive.
2. Elements of $S_w$ preserve colour classes, hence content vectors. Conversely, match the blocks of $\tau$ and $\tau'$ by equal content vectors, and within each matched pair match the positions of each colour. The union of these bijections lies in $S_w$ and carries $\tau$ to $\tau'$.
3. By 1 and 2, $\Phi_w$ induces a bijection on orbits that is monotone. For the converse, let $u\le v$ via groups $G_1,\dots,G_t$ with sums $v_1,\dots,v_t$. Take *any* $\tau'$ over $v$, with blocks $B'_j$ satisfying $c_w(B'_j)=v_j$. Inside $B'_j$, split the $v_j(i)=\sum_{x\in G_j}x(i)$ positions of colour $i$ into sets of sizes $x(i)$ for $x\in G_j$, and form one block per $x$. This gives $\tau\le\tau'$ over $u$, which proves the first lifting statement. For the second: if $\tau_0\le\tau'_0$ lie over $u\le v$ and $\tau=g\tau_0$ with $g\in S_w$ (by 2), then $\tau\le g\tau'_0$. Hence the orbit relation coincides with the refinement order of $V_a$, and in particular it is a partial order.
4. The vectors $a_ie_i$ say that every block is monochromatic and contains a whole colour class.
5. $\tau\le\ker w$ means every block is monochromatic, i.e. each content vector has one nonzero coordinate. Splitting each colour class independently gives the product of integer-partition posets. $\square$

For $k=1$ this gives $\mathrm{Par}(n)=\Pi_n/S_n$. For $a=(1^n)$, $\Phi_w$ is an isomorphism. `quotient.py` checks items 1–5 for 17 contents with $|a|\le6$ **[computed]**; the referee independently checked all 29 positive contents of total at most 6.

**Status.** Babson and Hersh [BH, §5] define the order-preserving action of the Young subgroup $S_\lambda$ on set partitions and "the quotient poset $\Pi_n/S_\lambda$, i.e. the poset of partitions of a set with repetition $\{1^{\lambda_1},\dots,k^{\lambda_k}\}$". Ziegler [Z] studied the case $\mathrm{Par}(n)$. The translation to factorizations is unique factorization. The only thing added here is the reading in the game:
- a guest's diagram, read through the true play, is a factorization of $N$;
- an exactly correct answer is the factorization into the prime powers $p_i^{a_i}$;
- "never joining different incenses" is the lower interval of prime-power factorizations.

The diagram itself is an element of $\Pi_n$. Its image in $V_a$ generally forgets information, so the quotient is not an encoding of guest diagrams.

## 6. Relative position of an answer, and scoring

For no-trial games, a scoring rule compares the guest's partition $\tau$ with the true partition $\sigma$. **We assume** that the rule is invariant under simultaneous relabelling of positions, $(\sigma,\tau)\mapsto(g\sigma,g\tau)$. Being fully correct, the number of exactly guessed blocks, and the number of correctly judged pairs of burnings are invariant. Historical rules that depend on particular positions or on temporal order need not be.

For $\sigma=\{S_i\}$ and $\tau=\{T_j\}$ the **intersection matrix** has entries $M_{ij}=|S_i\cap T_j|$. It is a nonnegative integer matrix of total $n$ with no zero row or column, defined up to row and column permutations.

**Theorem T3 [known construction, Duchamp et al.; proof included].** The $S_n$-orbits on $\Pi_n\times\Pi_n$ correspond bijectively to such matrices up to independent row and column permutations. Equivalently, after padding with zeros, $n\times n$ nonnegative matrices of total $n$ up to row and column permutations; equivalently, non-isomorphic multiset partitions of weight $n$. Every invariant scoring rule factors through these classes. Truth and answer are distinguished: transposition is not an additional equivalence.

*Proof.* Position permutations preserve the matrix, and reordering blocks permutes rows and columns. If two pairs have matrices that agree after reindexing, cellwise bijections $S_i\cap T_j\to S'_i\cap T'_j$ combine into a permutation carrying one pair to the other. Every such matrix is realized by disjoint cells of the prescribed sizes. Each column is the content vector of a block of $\tau$ relative to $\sigma$. So the matrix up to column permutations is $\Phi_w(\tau)$ for any $w$ with $\ker w=\sigma$, and the row permutations forget the kind names. This relates T3 to T2. $\square$

Duchamp, Blasiak, Horzela, Penson and Solomon [DBHPS, §2.4] associate to a pair of set partitions this intersection matrix, note that every packed matrix arises, and pass to classes of matrices for unordered partitions. Our use is the reading as relative position of answer and truth.

**Counts [computed].** `relpos.py` finds 1, 4, 10, 33, 91, 298 orbits for $n=1,\dots,6$. These are terms 1–6 of OEIS A007716, which the OEIS describes both by the matrices above and as non-isomorphic multiset partitions of weight $n$. The referee reproduced these counts. In Genji-kō there are thus 91 essentially different (truth, answer) situations.

## 7. Probabilities of diagrams and the most probable diagram

Take $k$ kinds of $c$ packets each, no trials, and $n\le kc$ burned (Section 3.4). A *specified* set partition $\pi$ of $[n]$ with $r$ blocks of sizes $\lambda_1,\dots,\lambda_r$ arises from $k^{\underline r}\prod_i c^{\underline{\lambda_i}}$ ordered draws: distinct kinds for the (distinguishable) blocks, then ordered packets. Hence
$$P(\pi)=\frac{k^{\underline r}\prod_i c^{\underline{\lambda_i}}}{(kc)^{\underline n}}.\tag{7.1}$$
This depends only on the type $\lambda$, and is $0$ unless $r\le k$ and $\lambda_1\le c$.

(7.1) is the probability of **one diagram**. The probability of the **type** is $\frac{n!}{\prod_i\lambda_i!\prod_jd_j(\lambda)!}P(\pi)$. In Genji-kō the most probable diagram is all-different, while the most probable type is $(2,1,1,1)$ (Table 7.3).

**Theorem T4 [proved].** Let $1\le n\le kc$ and $r^*=\min(n,k)$. Among types $\lambda\vdash n$, (7.1) is maximized by exactly one type, the balanced type $\lambda^*$ with $r^*$ parts each equal to $\lfloor n/r^*\rfloor$ or $\lceil n/r^*\rceil$. The most probable diagrams are exactly the set partitions of type $\lambda^*$. There is a unique most probable diagram if and only if $n\le k$ or $k=1$.

*Proof.* Write $f(\lambda)=k^{\underline r}\prod_ic^{\underline{\lambda_i}}$, and call $\lambda$ *possible* if $f(\lambda)>0$.

First, $\lambda^*$ is possible. Either $r^*=n$ and all parts are $1\le c$, or $r^*=k<n$ and $\lceil n/k\rceil\le c$ because $n\le kc$.

Two moves on a possible $\lambda$ with $r$ parts strictly increase $f$:
- *Split* a part $a\ge2$ into $a-1,1$ when $r<k$. The ratio is $(k-r)c/(c-a+1)>1$, because $k-r\ge1$ and $2\le a\le c$.
- *Balance* two parts $a\ge b+2$ into $a-1,b+1$. The result is possible since $b+1\le a-1\le c$, and the ratio is $(c-b)/(c-a+1)>1$.

Now let $\lambda\neq\lambda^*$ be possible. If $r<r^*$, then $r<k$ and $r<n$, so some part is $\ge2$ and a split applies. Otherwise $r=r^*$ (since $r\le k$ and $r\le n$), and $\lambda$ is unbalanced, so a balance applies. Hence the finite maximum is attained only at $\lambda^*$.

All partitions of one type are equally probable. A type contains exactly one set partition iff it is $(1^n)$ or $(n)$: otherwise, exchanging an element of a nonsingleton block with an element outside it changes the partition but not the type.
- $\lambda^*=(1^n)$ iff $r^*=n$, i.e. $n\le k$.
- $\lambda^*=(n)$ iff $r^*=1$, i.e. $n=1$ or $k=1$; the case $n=1$ is already contained in $n\le k$. $\square$

**Edge cases.**
- $c=1$ forces $n\le k$, and only the all-different diagram is possible.
- $k=1$ forces $n\le c$, and only the all-equal diagram is possible.
- $n>k\ge2$: the maximizing type is unique but the maximizing diagrams are not. For example, $(k,c,n)=(2,3,4)$ has three diagrams of type $(2,2)$ tied.
- $n=kc$: every possible diagram has type $(c^k)$ and probability $k!\,(c!)^k/(kc)!$, consistent with T4.
- The theorem concerns the sampling model of Section 3.4 only.

`ml_pattern.py` confirms the unique maximizing type for $k,c\le10$, $n\le\min(14,kc)$ (1184 cases) **[computed]**; the referee independently checked 83 cases.

**Related work.** (7.1) has product form: $P(\pi)=V_{n,r}\prod_iW_{\lambda_i}$ with $W_s=c^{\underline s}/c^s$ and $V_{n,r}=c^nk^{\underline r}/(kc)^{\underline n}$, a finite Gibbs-type exchangeable partition. Lee and Sang [LS, Theorem 3.2] show that a Gibbs partition is balance-seeking if and only if its weight sequence $W$ is log-concave. Here $W_{s+1}/W_s=(c-s)/c$ is decreasing, so the balancing step of T4 at fixed $r$ is an instance of that phenomenon. The referee also points to Pitman's *Combinatorial Stochastic Processes*, §2.1, for partitions generated by sampling without replacement (not opened by us). We did not find the statement of T4 itself, i.e. the joint maximization over $r$ and the uniqueness criterion, in these sources. That is not evidence of novelty.

**Corollary 7.2 [proved].** In sanshu-kō, keizu-kō and Genji-kō ($n=k=c$), the unique most probable diagram is the all-different one, with probability $n!\,n^n/(n^2)^{\underline n}$: $9/28$, $64/455$ and $625/10626$. In Genji-kō it is *Hahakigi*.

**Table 7.3 (Genji-kō) [computed from (7.1) and by enumeration, `genji.py`; the referee reproduced all values by traversing the 6,375,600 ordered draws].**

| Type | Diagrams | Probability of each diagram | Probability of the type |
|---|---|---|---|
| $(1^5)$ (Hahakigi) | 1 | $625/10626\approx0.0588$ | $625/10626$ |
| $(2,1,1,1)$ | 10 | $250/5313\approx0.0471$ | $2500/5313\approx0.4705$ |
| $(2,2,1)$ | 15 | $100/5313\approx0.0188$ | $500/1771\approx0.2823$ |
| $(3,1,1)$ | 10 | $25/1771\approx0.0141$ | $250/1771\approx0.1412$ |
| $(3,2)$ | 10 | $20/5313\approx0.0038$ | $200/5313\approx0.0376$ |
| $(4,1)$ | 5 | $10/5313\approx0.0019$ | $50/5313\approx0.0094$ |
| $(5)$ | 1 | $1/10626\approx0.00009$ | $1/10626$ |

Other quantities for Genji-kō:
- The entropy of the true diagram is about 5.191 bits, against $\log_2 52\approx5.700$.
- Always answering *Hahakigi* is fully correct with probability $\approx5.9\%$. A uniformly random diagram is correct with probability exactly $1/52$.
- Two independent sessions give the same diagram with probability $622271/18818646$.

Per-diagram probabilities in the smaller games:
- keizu-kō: $64/455$ for $(1^4)$, $48/455$ for $(2,1,1)$, $18/455$ for $(2,2)$, $12/455$ for $(3,1)$, $1/455$ for $(4)$;
- sanshu-kō: $9/28$, $3/14$, $1/28$.

**Other games [computed, `kumiko_table.py`; reproduced by the referee].**
- *Kotori-kō.* We model the exchange by independent uniformly random packets from the two groups and the burned group by a uniformly random order; these are assumptions. The burned five then contain all kinds with probability $1/5$, when the exchanged packets are of the same kind. Each of the ten one-pair patterns has probability $2/25$.
- *Kiku-awase-kō.* The annotation of the **true** draw is 菊, 花, 波 with probabilities $1/5,3/5,1/5$. (Among the 14 answer words, a guest choosing uniformly would produce these annotations in $4,6,4$ cases.)
- *Kurabe-uma-kō.* The two removed packets are of the same kind with probability $2/11$.
- *Jitchū-kō with trials.* All 16800 plays are equally likely.

## 8. Number of correct positions

Consider games in which every kind can be named. Fix the true word $w$ of content $m$ (here $n=|m|$, all packets burned), and let $b$ be a nonnegative integer vector with $|b|\ge n$. We consider two answer sets:
- $\mathcal A_m$, the words of content exactly $m$;
- $\mathcal A^{\le b}$, the words of content $\le b$ (a guest limited by cards).

The random answer is **uniform on the answer set**. This differs from shuffling physical cards (below).

**Theorem T5 [proved; a specialization of classical hit-polynomial inclusion–exclusion].** Let $h(\tau)$ be the number of positions where $\tau$ agrees with $w$. Then
$$\sum_{\tau\in\mathcal A_m}y^{h(\tau)}=\sum_{0\le s\le m}\prod_i\binom{m_i}{s_i}(y-1)^{|s|}\binom{n-|s|}{m-s},$$
$$\sum_{\tau\in\mathcal A^{\le b}}y^{h(\tau)}=\sum_{0\le s\le\min(m,b)}\prod_i\binom{m_i}{s_i}(y-1)^{|s|}\,(n-|s|)!\,[x^{n-|s|}]\prod_ie_{b_i-s_i}(x).$$
Equivalently, the second sum may run over all $s\le m$ with the convention $e_d=0$ for $d<0$.

*Proof.* Write $y^{h(\tau)}=\sum_{S\subseteq H(\tau)}(y-1)^{|S|}$, where $H(\tau)$ is the set of agreeing positions, and exchange the finite sums. For a fixed $S$ with $s_i=|S\cap w^{-1}(i)|$, the answers agreeing with $w$ **at least** on $S$ are counted by the last factor: a multinomial coefficient for fixed content, and the words on the other $n-|s|$ positions using letter $i$ at most $b_i-s_i$ times for bounded content. That count is zero if some $s_i>b_i$. There are $\prod_i\binom{m_i}{s_i}$ sets $S$ with a given $s$. $\square$

Dividing by $|\mathcal A|$ gives probabilities. For $\mathcal A_m$ and $n>0$ the expected number of hits is $\sum_im_i^2/n$. For additive weights $\omega_i$ per kind (e.g. a heavier weight for the guest incense), replace $(y-1)^{|s|}$ by $\prod_i(y_i-1)^{s_i}$ and set $y_i=y^{\omega_i}$.

The identity $\sum_\tau y^{h(\tau)}=\sum_j r_j(n-j)!(y-1)^j$ for permutations and boards is classical rook theory. The referee points to Haglund–Ono–Wagner (not opened by us). T5 is the multiset version obtained by distinguishing equal letters and dividing out.

**Table 8.1 (jitchū-kō with trials, $m=(3,3,3,1)$) [computed; T5 and enumeration agree, `hits.py`; reproduced by the referee].** The entry in column $j$ is the number of answers with exactly $j$ hits.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\mathcal A_m$ (16800) | 720 | 2540 | 4167 | 4284 | 3000 | 1404 | 540 | 108 | 36 | 0 | 1 |
| $\mathcal A^{\le(3,3,3,3)}$ (218400) | 13428 | 41609 | 60129 | 53214 | 31746 | 13266 | 4026 | 846 | 126 | 9 | 1 |

The expectations are $14/5$ and $5/2$. Nine hits are impossible with the correct content, since the tenth position is then forced. With the cards they are possible.

If instead the twelve distinguishable cards are shuffled and the first ten used, a full hit has probability $648/239500800=1/369600$. Here 648 $=3!^3\cdot3$ counts the orders of the 一, 二, 三 cards and the choice of the 客 card, and $239500800=12!/2!$. This is not $1/218400$, so the random-answer model must be stated.

Whether the guest incense carries extra weight in actual scoring is not settled by our sources.

## 9. The shape of the set of possible answers

For $L=\emptyset$ with sorted capacities $\gamma$, let $F(\gamma)\subseteq\Pi_n$ be the possible answers, i.e. the partitions whose type fits $\gamma$.

**Proposition 9.1 [proved].** For equal capacities ($k$ kinds, $c$ packets), $F=\{|\pi|\le k\}\cap\{\text{blocks}\le c\}$. The first set is an upper set and the second a lower set, so $F$ is order-convex. For $n\ge1$, $F=\Pi_n$ iff $k\ge n$ and $c\ge n$.

**Unequal capacities.** $F(\gamma)$ need not be convex. For $n=4$ and $\gamma=(4,1,1)$, both $\{12\}\{3\}\{4\}$ and $\{1234\}$ are possible but $\{12\}\{34\}$ between them is not **[proved by inspection]**.

Convexity is a property of types. $F(\gamma)$ fails to be convex iff some type $\beta$ that does not fit has a refinement and a coarsening that both fit: comparable representatives can always be chosen by permuting positions.

For $n\le3$ every $F(\gamma)$ is convex **[proved]**. For $n\le2$ there is no chain of three partitions. For $n=3$ such a chain has the two extreme partitions as ends. Their feasibility needs three positive capacities, one of them at least 3, and these also accommodate the middle type $(2,1)$.

`convexity.py` counts the capacity lists (at most $n$ positive entries, each at most $n$, total at least $n$) with non-convex $F$ **[computed; reproduced by the referee]**:

| $n$ | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|
| capacity lists | 63 | 240 | 905 | 3402 | 12825 | 48553 |
| not convex | 2 | 5 | 56 | 115 | 581 | 1525 |

We have no characterization of the convex cases.

**Möbius numbers.** For equal capacities let $P_{n;k,c}=F\cup\{\hat0,\hat1\}$, where $\hat0,\hat1$ are the bottom and top of $\Pi_n$, each included once. The following formula was proposed by the referee of this paper; we re-derive it in our own words and check it.

**Theorem 9.2 [proved; due to the referee (OpenAI Codex, report ANS-284)].** For $n\ge2$ and $k,c\ge1$, let $h=\min(k,n-1)$,
$$B_t^{(a)}=S(a,t)\,(-1)^{t-1}(t-1)!,\qquad G_c(x,z)=\sum_{a=1}^{c}\frac{x^a}{a!}\sum_{t=1}^{a}B_t^{(a)}z^t,$$
where $S(a,t)$ are Stirling numbers of the second kind. Then
$$\mu_{P_{n;k,c}}(\hat0,\hat1)=-1+n!\sum_{s=2}^{h}[x^nz^s]\Big(e^{G_c(x,z)}-1-G_c(x,z)\Big).$$
Equivalently, $G_c$ is the part of $\log\big(1+z(e^x-1)\big)$ of $x$-degree at most $c$.

*Proof.* Let $X=F\setminus\{\hat0,\hat1\}$.

By Philip Hall's theorem, $\mu_P(\hat0,\hat1)$ is the signed number of chains from $\hat0$ to $\hat1$. The chain with no interior element contributes $-1$. Every other chain has a first interior element $\alpha$ and a last one $\beta$, with $\alpha\le\beta$ in $X$. Grouping chains by $(\alpha,\beta)$, the signed count of the interior part is $\mu_X(\alpha,\beta)$ (equal to $1$ when $\alpha=\beta$), and the two outer steps cancel in sign. Hence
$$\mu_P(\hat0,\hat1)=-1+\sum_{\alpha\le\beta\in X}\mu_X(\alpha,\beta).$$

$F$ is convex in $\Pi_n$ (Proposition 9.1), and removing the extreme elements keeps $X$ convex. So $[\alpha,\beta]_X=[\alpha,\beta]_{\Pi_n}$ and $\mu_X=\mu_{\Pi_n}$ there. The interval $[\alpha,\beta]$ of $\Pi_n$ is $\prod_{B\in\beta}\Pi_{t_B}$, where $t_B$ is the number of blocks of $\alpha$ inside $B$. So $\mu=\prod_B(-1)^{t_B-1}(t_B-1)!$.

Now sum over pairs. Choose $\beta$ block by block. A block of size $a$, refined into $t$ blocks of $\alpha$ in $S(a,t)$ ways, contributes $B^{(a)}_t z^t$, with $z$ marking the blocks of $\alpha$. The conditions on the pair are:
- $\beta\in F$ requires every block of $\beta$ to have size $\le c$ and $|\beta|\le k$;
- $\alpha\in F$ then only requires $|\alpha|\le k$, since its blocks lie inside blocks of $\beta$;
- $\beta\ne\hat1$ means $|\beta|\ge2$, and $\alpha\ne\hat0$ means $|\alpha|\le n-1$;
- $\alpha\ne\hat1$ and $\beta\ne\hat0$ then hold automatically, and $|\beta|\le|\alpha|\le k$.

By the exponential formula, $n![x^n]$ of $e^{G_c}-1-G_c$ (removing $|\beta|\le1$), restricted to $z$-degree $|\alpha|=s\in[2,h]$, is exactly $\sum_{\alpha\le\beta\in X}\mu(\alpha,\beta)$. The logarithmic form follows from $(e^x-1)^t/t!=\sum_aS(a,t)x^a/a!$. If $F\subseteq\{\hat0,\hat1\}$ the sum is empty and $\mu=-1$, as it should be for a two-element poset. $\square$

**Check [computed].** `moebius_formula.py` evaluates the formula and compares it with the defining recurrence computed in `moebius_table.py`. All 60 triples with $3\le n\le6$ and $kc\ge n$ agree. Three further triples at $n=7$, $(k,c)=(3,3),(4,2),(2,5)$, agree with brute force (174, 104, 55). The referee reports 90 agreeing triples for $2\le n\le6$. For $n=5$:

| $(k,c)$ | (2,3) | (2,4) | (3,2) | (3,3) | (3,4) | (4,2) | (4,3) | (4,4) | (5,2) | (5,3) | (5,5) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $\lvert F\rvert$ | 10 | 15 | 15 | 35 | 40 | 25 | 45 | 50 | 26 | 46 | 52 |
| $\mu_P(\hat0,\hat1)$ | 9 | 14 | 14 | $-6$ | $-36$ | $-6$ | $-6$ | 24 | $-6$ | $-6$ | 24 |

The last column is $\mu_{\Pi_5}(\hat0,\hat1)=4!$. The argument uses convexity, so it does not extend directly to unequal capacities.

## 10. Prior work and open questions

**Known, with sources consulted by the author.**
- Genji-kō diagrams are the set partitions of a 5-set.
- The work of Matsunaga and Arima on Bell numbers, examined in [DHL].
- OEIS A000110's links to Genji-kō pages.
- The orbit poset $\Pi_n/S_\lambda$ as the poset of multiset partitions [BH, §5].
- Intersection matrices of pairs of set partitions and their classes [DBHPS, §2.4].
- The OEIS descriptions of A007716 and A102356.
- Balance of Gibbs partitions via log-concavity [LS, Thm 3.2].

**Standard methods, sources suggested by the referee but not opened by us.**
- Labelled products and restricted set partitions (Flajolet–Sedgewick, Ch. II).
- Hall's theorem (any text on matchings).
- Sampling without replacement as an exchangeable partition (Pitman, *Combinatorial Stochastic Processes*, §2.1).
- Hit polynomials (Haglund–Ono–Wagner).

**Not found in what we could access.**
- The rules table as assembled here.
- The answer counts for jitchū-kō with and without trials, kurabe-uma-kō, kiku-awase-kō and kotori-kō.
- The non-uniform probabilities of Genji diagrams, and the extremal statement T4 with its uniqueness criterion.
- The hit tables for jitchū-kō.
- The convexity observations of Section 9.

Searches (2026-12-19 JST) covered:
- the OEIS (including "incense");
- CiNii, J-STAGE and RIMS Kōkyūroku;
- the bibliography of [DHL];
- Japanese and English web searches combining 十種香/十炷香, 場合の数, 和算, 確率, 源氏香, 分割束 and "kumiko multiset".

The probability computations are elementary and may exist in sources we did not reach, for example in the kōdō literature or recreational mathematics. We did not consult MathOverflow or other Stack Exchange sites.

**Open questions.**
1. Characterize the capacity lists $\gamma$ with convex $F(\gamma)$.
2. Find Möbius formulas for unequal capacities, where convexity fails.
3. Model multi-round games, exchanges and simultaneous burnings (焚合) in the same framework, and relate them to the structural formulae of [KG].
4. Determine from primary sources the actual scoring rules (guest-incense weights, 正/傍, 皆 and 叶), and study score distributions under random and optimal play.
5. Investigate maximum entropy of the true answer as a mathematical design criterion. By itself, entropy does not establish perceptual difficulty.

## References

- **[BH]** E. Babson, P. Hersh, *Discrete Morse functions from lexicographic orders*, Trans. Amer. Math. Soc. 357 (2005), 509–534; arXiv:math/0311265. Section 5 consulted via the arXiv HTML; journal data from the author's publication list.
- **[DBHPS]** G. H. E. Duchamp, P. Blasiak, A. Horzela, K. A. Penson, A. I. Solomon, *Feynman graphs and related Hopf algebras*, arXiv:cs/0510041, §2.4 (consulted via ar5iv).
- **[DHL]** X. Dou, H.-K. Hwang, C.-Y. Li, *Bell numbers in Matsunaga's and Arima's Genjikō combinatorics: modern perspectives and local limit theorems*, Electron. J. Combin. 29(2) (2022) P2.2; arXiv:2110.01156.
- **[LS]** C. J. Lee, H. Sang, *Why the Rich Get Richer? On the Balancedness of Random Partition Models*, Proceedings of ICML 2022 (PMLR 162); Definition 3.1 and Theorem 3.2 consulted.
- **[Z]** G. M. Ziegler, *On the poset of partitions of an integer*, J. Combin. Theory Ser. A 42 (1986). Full text not read.
- D. E. Knuth, *The Art of Computer Programming*, Vol. 4A, 7.2.1.5 (cited only via OEIS A102356).
- OEIS A000110, A007716, A102356.
- Rule sources [K], [WP], [NKD], [CK], [KG], [AS], [AT], [KS]: Section 2.1.

## Appendix: reproduction

Python 3, standard library only, exact rational arithmetic. The scripts and their outputs are in `scripts/kumiko/` of the repository, and the referee report is `reviews/ANS-284-codex-kumiko.md`. Each script is run from its folder; outputs are regenerated by `python3 <script> [arg] > <output>`.

| Script | Output | Content | Section |
|---|---|---|---|
| `kumiko_core.py` | — | library: plays, answer classes, T1 | all |
| `check_formula.py` | `check_formula_output.txt` | T1 vs enumeration (24 instances) | §4 |
| `kumiko_table.py` | `kumiko_table_output.txt` | Table 4.3; most probable answers; kotori, kiku, kurabe-uma probabilities; Table 8.1 summary | §4, §7, §8 |
| `quotient.py` | `quotient_output.txt` | T2 checks (17 contents) | §5 |
| `relpos.py 6` | `relpos_output.txt` | orbit counts 1, 4, 10, 33, 91, 298 | §6 |
| `genji.py` | `genji_output.txt` | Table 7.3 | §7 |
| `ml_pattern.py` | `ml_pattern_output.txt` | T4 checks (1184 cases) | §7 |
| `hits.py` | `hits_output.txt` | T5 vs enumeration | §8 |
| `convexity.py 9` | `convexity_output.txt` | convexity counts | §9 |
| `moebius_table.py 6` | `moebius_table_output.txt` | Möbius values from the recurrence | §9 |
| `moebius_formula.py` | `moebius_formula_output.txt` | Theorem 9.2 vs the recurrence; values for $n=7,8$ | §9 |
| `oeis_lookup.py` | — | read-only OEIS search (A007716, A102356) | §4, §6 |
