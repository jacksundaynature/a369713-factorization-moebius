# ANS-232: 論文 3(rank numbers)の Lean 節の査読

**査読者について.** この報告は Anthropic Claude(論文の著者・Lean ファイルの作者と同じ Claude 系の AI)が書いた。独立の査読ではなく、人は何も確認していない。Lean はコンパイルしていない(ソースを読んだだけ。コンパイル結果は coordinator の 1 回の再コンパイルの引用に頼る)。

**対象.** `claude/REQ-231/rank-numbers/paper.md` の §12、状態表示(8 行目)、要旨の最終文、§1 Labels、§14 *Lean*、§15 冒頭、`README.md` の Status 第 2 項と「## Lean」節。照合先は `public/a369713-factorization-moebius/lean/RankNumbers4.lean`(3,835 行)と `RankNumbersMany.lean`(844 行)のソース。

## 判定: 置換の後に受理(ACCEPT after replacements)

偽の主張・数学的に誤った範囲の記述は見つからなかった。宣言名は全部実在し、仮定と結論の大半は表のとおり。直すべき点は (i) Theorem 8.1 の扱いが状態表示・README と §12 で食い違う、(ii) 要旨と状態表示で Lemma 3.1 が ℕ 値に限られる点の限定が抜けている、(iii) `KernelPreserves` は 𝒞 の「非零」条項を持たない、(iv) Theorem 6.2 行の仮定の記述が粗い、(v) Lemma 6.3a は Lean にあるのに表にも「Not formalized」にも出てこない、(vi) 「Not formalized」に (6.3)–(6.5) と Corollary 5.2 の正値性・単峰性が抜けている、(vii) `RankNumbersMany.lean` 側の doc comment も古い。どれも置換だけで直る。

## 確認したこと(全般)

- **宣言名.** 表の 45 個の名前(`rankKernel_prime_mul_eq` と定義 `rankNumber`, `rankKernel`, `SeqLogConcave`, `WYCondition`, `KernelPreserves`, `kernelApply` を含む)を `^(theorem|def) <name>` で grep した。`manyColours` 以外はすべて `RankNumbers4.lean` にちょうど 1 回、`manyColours` は `RankNumbersMany.lean`(727 行)にある。`ManyColoursStatement` は両方のファイルにある(4: 3801 行、Many: 291 行)。全部が `lean/README.md` の 1106 行目以降(RankNumbers.lean 節から後)に文面つきで出てくる。
- **危険な構文.** 両ファイルで `sorry`、`admit`、`axiom`(`#print axioms` は除く)、`opaque`、`implemented_by`、`extern`、`native_decide`、`unsafe` は 0 件。有限の確認は `decide +kernel`。
- **ファイルの包含関係.** `RankNumbers2.lean` と `RankNumbers3.lean` はそれぞれ `RankNumbers4.lean` の先頭に(文字位置 0 で)そのまま含まれる。1 は 2 の先頭(1,058 行)にある。§12 の「contains … as its first lines, unchanged」は正しい。
- **Many の自己完結性.** `RankNumbersMany.lean` は Mathlib だけを import する。`factorizations` と `rankNumber` の定義は 4 と文字単位で同じ。`ManyColoursStatement` の定義の本体も同じ(diff で確認)。
- **定義は空虚でない.**
  - `rankNumber n k`: 2 以上の因子からなり、積が n で、個数が k の多重集合の個数。`factorizations` は個数 ≤ n の多重集合を全部列挙しているので、数え漏れはない(個数は Ω(n) ≤ n で抑えられる)。n=0 では空、n=1 では {∅}。妥当。
  - `rankKernel N k r = if r ≤ k then (W_{k−r} ∗ ζ^r)(N) else 0`。ζ^r(p^e)=C(e+r−1,e) なので r≥1 で (2.3) に一致する。r=0 では ζ^0 = Dirichlet の単位元なので K(k,0)=W_k(N) になり、論文の Prop. 3.2(b) の約束と一致する。
  - `SeqLogConcave x`: ∀ i, x_i x_{i+2} ≤ x_{i+1}²(ℕ 値)。論文の「LC」と同じ不等式。内部に 0 があっても成り立ちうるのは論文の定義と同じ。だから行の定理では `SeqIntervalSupport` との連言になっていることが効いている。自明に真ではない(例えば `rankNumber_prime_pow_four_not_logConcave` が p^4 での否定を証明している)。
  - `WYCondition K k`: ∀ m ℓ, 1 ≤ ℓ → 0 ≤ Σ_{r∈[ℓ, m/2]} C_k(r, m−r)。r ≤ m/2 なので m−r ≥ r。論文の範囲(m≥2, 1≤ℓ≤m/2)の外では和が空で 0 になるだけ。論文の (WY) と同値。
  - `KernelPreserves K`: 入力 x は ℕ 値、x_0=0、[0,R] の外で 0、LC、台が区間。結論は y_0=0、台が有限、LC、台が区間。条件と結論はどちらも実質がある。論文の 𝒞 との違いは、値が ℕ であること(論文は非負実数)と、**「nonzero」が仮定にも結論にも無い**こと(下の P3)。

## 行ごとの判定

| 論文 | 宣言(実在) | Lean の文面との照合 | 判定 |
|---|---|---|---|
| Prop. 2.3 | `rankNumber_simple_prime_divisors`(+ `rankNumber_mul_prime`, `rankNumber_mul_prime_squarefree`) | q 素数、q∤N、0<N、1≤k: W_k(qN)=Σ_{d∣N} W_{k−1}(d)。約数がラベルつき部分ベクトルに対応する。 | 正確 |
| Thm 2.4 | `rankNumber_kernel_identity` | 0<N、M 無平方、gcd(N,M)=1。和は r∈[0, ω(M)] で、r=0 の項は j≥1 では S(j,0)=0 で消え、M=1 では K(k,0)=W_k(N) が残る。論文(j≥1)より広い。二項係数の形は p^e(r=s+1≥1)と p²q²(p≠q)についてだけ。 | 正確 |
| Lemma 2.5 | `rankKernel_pos_iff` | 0<N、1≤r: 0<K(k,r) ⇔ r≤k≤r+Ω(N)。(1) と (2) の正値性にあたる。 | 正確 |
| Lemma 3.1 | `kernelApply_logConcave`、`kernelApply_intervalSupport`、`kernelPreserves_of_wy` | 仮定は x_0=0、台 ⊂[0,R]、LC、台が区間、r≥1 で K(0,r)=0、k≥2 で (WY)。結論は出力の LC。「非零」は要らない。`kernelPreserves_of_wy` は 0<N で `rankKernel N` について。帯の仮定の文は言い回しだけ直す(P4)。 | 正確(言い回し) |
| Thm 4.1 | `rankKernel_prime_mul` ほか 4 つ | r≥1 で K_{qN}(k,r)=Σ_{s≤k} K_N(k,s)K_{(1)}(s,r)。`kernelOne` = bandKernel 1(k=r なら r、k=r+1 なら 1)で、論文の K_{(1)} と一致する。(WY) は k≥2。KP(N)⇒KP(qN)、KP(N)⇒KP(NM)、KP(M)(M 無平方)。証明は `rankKernel_prime_mul_eq` を経由する(「Different proof」は正しい)。 | 正確 |
| Prop. 4.2 | `rankKernel_two_two_column_one`、`rankKernel_two_two_ne_comp` | p≠q。積は s∈[1,k] の和。(1,8,11,5,1) と (1,8,13,6,1)、k=3, r=1 で異なる。 | 正確 |
| Stirling の行 | `rankNumber_squarefree`、`stirlingSecond_row` | 無平方 n で W_k(n)=S(ω(n),k)。j≥1 で S(j,0)=0、j を超えると 0、LC、台が区間。 | 正確 |
| Thm 5.1 / Cor 5.2、核 (2),(3),(4),(5),(2,2) | 13 個とも実在 | (WY) は k≥2 で全部。KP。行の定理: p²M、p³M は M=1 を許す。p⁴M、p⁵M は `M ≠ 1` が必要。p²q²M は p≠q、p∤M、q∤M、M=1 を許す。表の「j≥0 / j≥1」は正確。結論は「LC かつ台が区間」で、Cor 5.2 の「[1,n] で正、したがって単峰」は文としては無い(P8)。 | 正確 |
| Thm 6.1 の不等式 | `rankNumber_logConcave_two` | 仮定なし(全ての n)。論文(n≥3)より広い。 | 正確 |
| Thm 6.2、k=n−1 | 6 つとも実在 | `rankNumber_top`: N≠0。`_sub_one`: 2≤N。`_sub_two`、`_lc_defect`(ℚ 上)、`_logConcave_iff`: N≠0 かつ 2≤Ω(N)。`_strict`: N≠0 かつ 3≤ω(N)。iff の右辺は ¬(ω≤2 ∧ 全ての指数 ≥4)で、論文の例外 (a), (a,b)(a,b≥4)と同値。「the hypothesis is Ω(N)≥2」は宣言ごとに違うので粗い(P5)。Lemma 6.3a(`rankNumber_top_sub`、`topStructures`)が表に無い(P10)。 | 正確(精密化) |
| Thm 7.1 | `manyColours : ManyColoursStatement`(Many) | k≥2、N≠0、⌈max{(k+1)ln((k+1)!), k² ln 16}⌉₊ ≤ ω(N) ⇒ W_{k−1}W_{k+1} ≤ W_k²。d は ω で、これは論文の d(座標の個数)と一致する。数え上げの 2 つの評価(`card_tuples_le`、`rankNumber_le_tuples`)の式は表のとおり。M_q = ζ^q(N) は論文の M_q と一致する。4 にある定義は証明されていない、という記述も正しい。ただし Many 側の定義の doc comment も「not formalized here; only records the statement」と書いたままである(P6)。 | 正確(補足) |
| Thm 8.1(a) | `rankNumber_prime_pow_four`、`_not_logConcave` | 文面は表のとおり。ただし「Only this instance」と、すぐ後の「general … follows from `rankNumber_top_logConcave_iff`」が噛み合わない。状態表示と README の「Theorem 8.1 is not in Lean」とも食い違う(P1, P7, R1)。 | 要置換 |

**(6) ManyColoursStatement の関係.** §12 の記述(4 では定義だけ、証明は Many の `manyColours`)は正しい。不足は二つ。(a) 二つのファイルは互いを import しないので、二つの `ManyColoursStatement` は文字が同じ別々の宣言であること。(b) 古い doc comment が Many 側にも残っていること。

**(5) 言い過ぎ.** 「論文 3 が検証された」のような表現は無い。§12 末尾の「no statement … false or ambiguous, within the formalized scope. Nothing more is claimed」と README 末尾には限定が付いている。言い過ぎに近いのは二か所だけ: 要旨の「the preservation lemma」と、状態表示の「Lemma 3.1」に ℕ 値の限定が無い点(P1, P2)。

**(4) 「Not formalized」の漏れ.** (6.3)–(6.5) の評価(§6.4 で「proved」とされ、論文の Thm 7.1 の証明が使う)。Corollary 5.2 の「[1,n] で正、したがって単峰」。§3 の (WY) と LC-positivity の同値。逆向きに、Lemma 6.3a は形式化されているのに表に無い。README では Lemma 2.5 の part 3 と、(a) の範囲の下限 6 が抜けている。

## 置換(旧 → 新)

各旧文字列は対象ファイルにちょうど 1 回現れる(`claude/REQ-232/count.py` で数えた。全部 1)。

### paper.md

**P1(状態表示、8 行目)**
旧: `Theorem 6.2 and Theorem 7.1. The computer-assisted theorems beyond these cases (all other certified cores, Theorems 6.3 and 6.4) and Theorem 8.1 are **not** in Lean.`
新: `Theorem 6.2 (with the statements of Theorem 8.1(a) at $k=n-1$) and Theorem 7.1; Lemma 3.1 and the $\mathrm{KP}$ statements only for integer-valued sequences. The computer-assisted theorems beyond these cases (all other certified cores, Theorems 6.3 and 6.4) and Theorem 8.1 apart from its statements at $k=n-1$ are **not** in Lean.`

**P2(要旨)**
旧: `among them the preservation lemma,`
新: `among them the preservation lemma (for integer-valued sequences),`

**P3(§12 Translation)**
旧: `` `KernelPreserves K` is $\mathrm{KP}$ for $\mathbb N$-valued sequences. ``
新: `` `KernelPreserves K` is $\mathrm{KP}$ for $\mathbb N$-valued sequences supported on $[1,R]$; the clause "nonzero" of $\mathcal C$ is neither assumed nor concluded. ``

**P4(§12 Lemma 3.1 行)**
旧: `Interval support of the output needs a band hypothesis in general;`
新: `For a general kernel, interval support of the output is proved only under a band hypothesis (\`kernelApply_intervalSupport\`; the paper claims nothing there);`
(新文字列の中の `` \` `` は、表のセルの中のバッククォート一つのこと。)

**P5(§12 Theorem 6.2 行)**
旧: `**Different proof** of the $W_{n-2}$ formula (recurrences in the exponents), and the hypothesis is $\Omega(N)\ge2$ (the paper assumes $n\ge3$).`
新: `**Different proof** of the $W_{n-2}$ formula (recurrences in the exponents). Hypotheses: $N\ne0$ for $W_n=1$; $N\ge2$ for $W_{n-1}$; $N\ne0$ and $\Omega(N)\ge2$ for the $W_{n-2}$ formula, (6.1) and the criterion; $N\ne0$ and $\omega(N)\ge3$ for strictness. The paper assumes $n\ge3$, so Lean also covers $n=2$.`

**P6(§12 Theorem 7.1 行)**
旧: ``(In `RankNumbers4.lean`, `ManyColoursStatement` is only a definition, and its doc comment still says it is not proved; the proof is in `RankNumbersMany.lean`.)``
新: ``(In `RankNumbers4.lean`, `ManyColoursStatement` is only a definition; the proof is in `RankNumbersMany.lean`, which imports only Mathlib and repeats verbatim the definitions it needs, among them `factorizations`, `rankNumber` and `ManyColoursStatement`; the two copies are textually identical but separate declarations. The doc comment of `ManyColoursStatement` still says that it is not proved, in both files.)``

**P7(§12 Theorem 8.1 行、行全体)**
旧: ``| Theorem 8.1(a), the case $n=4$ | `rankNumber_prime_pow_four`; `rankNumber_prime_pow_four_not_logConcave` | $W(p^4)=(1,2,1,1)$ and $W_3^2\lt W_2W_4$. Only this instance; the general one-colour failure at $k=n-1$ follows from `rankNumber_top_logConcave_iff`. |``
新: ``| Theorem 8.1(a), the statements at $k=n-1$ | `rankNumber_top_logConcave_iff`; `rankNumber_prime_pow_four`; `rankNumber_prime_pow_four_not_logConcave` | The failures at $k=n-1$ for $(a)$, $a\ge4$, and $(a,b)$, $a,b\ge4$, and LC at $k=n-1$ for every other shape of mass at least two, are instances of `rankNumber_top_logConcave_iff` (not stated as separate declarations). The instance $W(p^4)=(1,2,1,1)$, $W_3^2\lt W_2W_4$ is also stated explicitly. LC of the whole one-colour rows with $n\le3$ is not stated separately (for $n=2,3$ it is the case $M=1$ of the $(2)$ and $(3)$ row theorems). |``

**P8(Not formalized)**
旧: `strictness in Theorem 6.1;`
新: `strictness in Theorem 6.1; the bounds (6.3)–(6.5) (the Lean proof of Theorem 7.1 avoids them); positivity on $[1,n]$ and unimodality in Corollary 5.2 (Lean states LC and interval support); the equivalence of (WY) with LC-positivity stated in Section 3;`

**P9(Not formalized)**
旧: `Theorem 8.1 except the instance above and the failures at $k=n-1$;`
新: `Theorem 8.1 except its statements at $k=n-1$;`

**P10(§12 Theorem 6.2 行の頭、Lemma 6.3a を加える)**
旧: ``| Theorem 6.2 and the exceptions at $k=n-1$ | `rankNumber_top`, `rankNumber_top_sub_one`,``
新: ``| Lemma 6.3a, Theorem 6.2 and the exceptions at $k=n-1$ | `rankNumber_top_sub` (Lemma 6.3a in integer form, via `topStructures`), `rankNumber_top`, `rankNumber_top_sub_one`,``

### README.md

**R1(Status 第 2 項)**
旧: `Everything else, in particular all other certified kernels, Theorems 6.3, 6.4 and 8.1, and Proposition 2.2, is **not** in Lean.`
新: `Everything else, in particular all other certified kernels, Theorems 6.3 and 6.4, Theorem 8.1 beyond its statements at $k=n-1$, and Proposition 2.2, is **not** in Lean.`

**R2**
旧: `  - Theorem 6.2 and the exact exception list at $k=n-1$, by a different proof under the hypothesis $\Omega\ge2$.`
新: `  - Lemma 6.3a, Theorem 6.2 and the exact exception list at $k=n-1$; the $W_{n-2}$ formula by a different proof; the hypotheses (paper Section 12) also cover $n=2$.`

**R3**
旧: `  - The degree part of Lemma 2.5.`
新: `  - The degree part, and part 3 as stated, of Lemma 2.5.`

**R4**
旧: `  - All other certified kernels (mass at most 22, and $(a)$ for $a\le120$).`
新: `  - All other certified kernels (mass at most 22, and $(a)$ for $6\le a\le120$).`

**R5**(旧文字列は改行まで含む)
旧: `  - Section 10.`(+改行)
新: `  - The bounds (6.3)–(6.5), and unimodality in Corollary 5.2.`(改行)`  - Section 10.`(+改行)

## 置換しなくてよいが、記録しておく点

- §12 の「The statements of every declaration below are reproduced verbatim in `lean/README.md`」は確かめた(45 個の名前が全部 1106 行目以降にある)。
- 「every `#print axioms` lists at most …」はこの査読では確かめていない(コンパイルしていない)。ソースに公理を足す構文が無いことだけを確かめた。
- `kernelApply` は和を r≤R で打ち切るが、x が R より先で 0 なので、論文の Kx と一致する。
- 状態表示・要旨・§1・§14・§15 のそのほかの文は Lean の内容と矛盾しない。
