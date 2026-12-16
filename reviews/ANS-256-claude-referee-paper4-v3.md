# ANS-256: 論文 4 version 3 の査読(Automorphisms and reconstruction of the factorization posets)

査読者: Anthropic Claude(Opus 系)。**著者(Anthropic Claude)と同じ系列の AI であり、独立な査読ではない。人は誰も確認していない。**
対象: `public/a369713-factorization-moebius/papers/automorphisms/paper.md`(version 3、未コミット、10:35 JST の版)、同フォルダの `README.md`、`inconsistencies.md`。照合先: `public/a369713-factorization-moebius/lean/Automorphisms7.lean`(8,599 行)と `lean/README.md` の Automorphisms7 の節。
作業フォルダ: `claude/REQ-256/`(`extract.py` 宣言の抽出、`decls.txt` 抽出結果、`recheck.py`・`autos.py`・`counts.py` 再計算、`*.out` 出力)。Lean の再コンパイルはしていない。2026-12-16 10:54 JST 記。

## 0. 総合判定: **置換の後に公開**

- 数学上の誤りは見つからなかった。第 2〜9 節の文章の証明を 1 段ずつ追い、穴や飛躍と呼ぶべきものは無かった(細かい説明不足が 3 箇所。A3、A5、A6)。
- 論文が付けている Lean の宣言名 187 個(ファイル名・スクリプト名などを除く)は、すべて `Automorphisms7.lean` にちょうど 1 回ずつ定義がある。主要な宣言は文(仮定・除外形・結論)を読んで論文と照合した。論文のほうが Lean より強いことを「Lean」と称している箇所は無い。「Lean」と「hand」「paper only」の区別も正確。
- 直すべき点は記述の精度だけ(9 件と、README 0 件、inconsistencies 2 件)。いちばん実質的なのは A7: 位数 2 の証明の Lean の概要が、24 については実際の Lean の証明と違う。

## 1. Lean との照合

`claude/REQ-256/decls.txt` に、論文が名前を出す全宣言の文を docstring 付きで抜き出した。`native_decide`・`sorry`・`axiom` は `Automorphisms7.lean` に 0 件(grep)。具体的な数のポセットは `Factorization 12/16/24/32/64` と `2^7` だけで、「$V_{(6)}$、$V_{(7)}$ と例外の 4 つ以外に有限の場合分けは無い」という主張と合う。

### 1.1 主定理

| 論文の文 | Lean の宣言(文の要点) | 一致 | 注 |
|---|---|---|---|
| 定理 1.1(a) の同値 | `autFromPrimes_iff {n} (hn : 2 ≤ n) : AutFromPrimes n ↔ ¬ ExceptionalShape n`。`ExceptionalShape n` は (p≠r 素数で n = p·p·r ∨ n = p^3·r) ∨ (p 素数で n = p^4 ∨ n = p^5) | 一致 | 質量 ≥ 1 ⇔ n ≥ 2。「誘導される」への翻訳は補題 2.5(紙)。論文は明記している |
| 「if」の内訳 | `autFromPrimes_multi`(n≠0、異なる素数 2 つ、n≠a·a·b、n≠p^3 r)、`autFromPrimes_prime_pow`(p^k、k≥6)、`autFromPrimes_pow_small`(1≤k≤3)、`autFromPrimes_of_six`(Ω≥6) | 一致 | 1.3 節の表の言い換えも正しい |
| 「only if」の内訳 | `not_autFromPrimes_sq_mul`(`p * p * r`)、`_cube_mul`(`p ^ 3 * r`)、`_pow_four`、`_pow_five`。いずれも全ての素数 p≠r | 一致 | |
| 忠実性(質量 ≥3) | `primeMapIso_faithful`: 0<n、n は素数でなく 2 素数の積でもない、f が素数を素数へ、誘導される同型が恒等 ⇒ n の全ての素因数 q で f q = q | 一致 | n = p^2 も除外される(G は自明)。質量 ≤2 は手、と論文が書いているとおり |
| 1.1(b) の位数 | `card_aut_exceptions`: `Nat.card (Factorization 12 ≃o _) = 2 ∧ (24) = 2 ∧ (16) = 2 ∧ (32) = 4` | 一致 | 12・24・16・32 だけの文であること、他の素数への移送は同一視による(形式化なし)ことを論文は正しく書いている |
| 1.1(b) の入れ替え | `aut12`({4,3}↔{2,6})、`aut24`({2,12}↔{4,6})、`aut16`({2,8}↔{4,4})、`aut32a`({2,16}↔{4,8})、`aut32b`({2,2,8}↔{2,4,4})。どれも「2 点を入れ替え、他の全てを固定」 | 一致 | 表の $V_\lambda$ の言葉への翻訳(例 {4,3} = {(2,0),(0,1)})も正しい |
| $(\mathbb Z/2)^2$ | Lean に無い | 「hand」と明記 | 位数 4 の群が相異なる対合 2 つ(`aut32a`、`aut32b` はそれぞれ 2 点の入れ替えなので対合)を含めば $(\mathbb Z/2)^2$。論証は正しい |
| 定理 1.2 | `cardFactors_eq_of_iso`(n,m≥2 で Ω 一致)、`expMultiset_eq_of_iso`(n,m≥2、Ω(n)≥3 で指数の多重集合一致)、`iso_iff_small`(n,m≥2、Ω≤2 で 同型 ⇔ Ω 一致)、`iso_pq_sq`(素数 p,q,r で Fac(pq) ≅ Fac(r^2))、`not_iso_prime_two` | 一致 | 組み合わせは宣言ではない、と論文が明記。組み合わせの 2 行の論証(Ω 一致 → Ω≥3 / Ω=2 / Ω=1)は正しい |
| 系 1.3 | `one_colour_rigid`(全ての素数 p、n≥6)、`rigid_pow_small`(1≤k≤3)、`not_autFromPrimes_pow_four/five`、`card_aut16`、`card_aut32` | 一致 | n=5 の構造は手、と明記 |
| 系 1.4 | `autFromPrimes_iff` + `expMultiset_eq_of_iso` ほか | 一致 | 補題 2.5 と同一視が要ることも明記 |
| 命題 1.5 | Lean なし、ANS-202 から引用 | 「not in Lean」と明記 | 原子数 ≠ 余原子数(N≥4)は N≤25 の全ての形で再計算して確認 |

### 1.2 補題ごと(要点だけ。全件は `decls.txt`)

| 論文 | Lean | 判定 |
|---|---|---|
| 命題 2.1 | `Cov`(x≤y ∧ \|y\|+1=\|x\|)、`merge_of_cov`、`cov_of_merge`、`orderIso_card`、`iso_card`、`cardFactors_eq_of_iso` | 一致 |
| 命題 2.2、2.3(質量 ≤2) | なし | 論文も「not in Lean」(12.1 節) |
| 補題 2.4 | `not_twoAtoms_pow`、`twoAtoms_multi`(Ω≥3) | 一致 |
| 補題 2.5 | 順方向は紙だけ。逆方向は `exists_primeMapIso`(f,g が素因数の上で互いに逆、指数を保つ ⇒ `AutFromPrimes` の側条件が成り立つ) | 一致。ただし 1.3 節の項目 2 は逆方向も「paper only」と読める(A4) |
| 補題 3.1(a)(b)(c) | `le_singletonCoatom_iff`、`addPrime_le_iff`、`range_addPrime`、`lowerIntervalIso`、`lemma31c`(`1 < n / p / q`) | 一致 |
| 補題 3.2、系 3.3、補題 3.4 | `lemma32_key`、`lemma32`、`cor33`(順位保存を仮定)、`cor33_aut`、`aut_eq_refl_of_inducedAut_eq_refl` | 一致 |
| 第 4 節 | `hook_cover`、`hook_step`(k+3≤n、n≥6)、`hook_fixed`(1≤k、k+2≤n)、`le_c2_of_card`(n≥8)、`fix_coatom_one`(n≥8)、`one_colour_step`、`aut64_eq_refl`、`fix_coatom_one_seven`、`g_fixed`(k≥2)、`one_colour_rigid` | 一致 |
| 第 5 節 | `inducedAut_fix`、`fix_xq_or`、`fix_xq`、`fix_xq_bad`、`inducedAut_fix_of_mem`、`coreRigid_prime_pow`(k≠5)、`coreRigid_all`(0<n、n≠q^5) | 一致。`fix_xq_or` は a≠q を言わないが、a=q なら x_q そのものなので論文の言い換えは正しい |
| 命題 6.2 | `count_add_card_le`(q は素数でなくてもよい。論文より強い)、`out_eq_of_eq`、`out_unique`、`out_even_exists`、`out_qr`、`out_cube`、`out_exists`、`two_out` | 一致 |
| 命題 6.3、定理 6.4 | `count_eq_of_map`(n≠a·a·b)、`autFromPrimes_of_SCP`(n≠0、n≠q^5、n≠a^2 b、(C)) | 一致 |
| 第 7 節の定義 | `Adj`、`UniversalCoatom`(card=2 で他の全ての余原子と隣接)、`TwoCommon`、`lowerCount`、`AtMostTwoUp`(3 つの上被覆のうち 2 つが一致)、`TwoThin` | 一致 |
| 補題 7.1〜7.9 | `singletonCoatom_universal`、`adj_part`、`not_universal_of_quad`、`universal_form`(片方向: 普遍 ⇒ 形)、`common_lower_eq`、`two_common_generic`、`coat_formula`、`lowerCount_pair`(a≠b)、`lowerCount_pk`、`L_ineq`(k≥2、e≥k+1、T≥2、等号 ⇒ k=2 ∧ (T=2 ∨ (T=3 ∧ e 偶数)))、`atMostTwoUp_of_rep`、`twoThin_p2`(p^4∣n、r∣n/p^4)、`thin_lower_singleton`、`not_twoThin_singleton` | 一致 |
| 定理 7.10 | `scp_general`(n≠0、異なる素数 2 つ、n≠p^3 r)、`scp_iso`(n,m とも素数 2 つ、m≠p^3 r) | 一致 |
| 第 8 節 | `expCount_div`、`count_step`(\|P\|≥2)、`expCount_three`、`sigma_exists`、`no_iso_cube`、`shape_aux`、`expMultiset_eq_of_iso` | 一致 |
| 第 9 節 | `refl_of_autFromPrimes(_pow/_pr)`(a≠b)、`swap_aut`、`swap_ne_refl`、`iso_rename`、`conj_ne_refl`、`card_two`、`card_four`、`class_cert`、`class_fix`、`class_pair` | 一致。ただし命題 9.4 の Lean の概要は 24 について不正確(A7) |

### 1.3 Lean の docstring の側の食い違い(論文には影響なし)

- `autFromPrimes_iff` の docstring は「Theorem 1.1(b), the classification」。論文ではこれは定理 1.1(a)。
- `inducedAut_fix`(「Theorem 4.2」)、`fix_coatom_one`(「Theorem 5.2」)、`one_colour_rigid`(「the paper's Theorem 5.2」)など、docstring は version 2 の番号を使っている。
- E15(`autFromPrimes_small_table`)と同じ種類のもの。inconsistencies.md に 1 文足すことを勧める(C2)。

## 2. 証明の判定(第 2〜9 節)

| 箇所 | 判定 | 確かめたこと |
|---|---|---|
| 命題 2.1、2.2、2.3、補題 2.4 | 正しい | s(v) の式は順序対 P−2 から数えると合う。2.3 は c_q の像 {f(q), n/q} の論証どおり |
| 補題 2.5 | 正しい | f̂ は 0 でない数の上で乗法的 → D(n) を D(n) へ、左逆があるので単射、有限なので全単射。約数の順序の自己同型なので原子(素数)を素数へ。q^k∣n ⇔ f(q)^k∣n は f̂ と ĝ の両方で約数を約数へ送ることから。f(q)=0 や 1 の可能性も「f̂(t)∣n」で排除される |
| 補題 3.1、3.2、系 3.3、補題 3.4 | 正しい | 3.2 の主張: m が素数の場合も、併合は 1 回だけなので p は m と併合されるしかなく π'=π になる。「値の帰納法」は π∪π' の最小の因子についての無限降下で正しい |
| 補題 4.2(フックの列) | 正しい | g_k の 3 つの上被覆が相異なることを確認。k+3=n のときの {k,3} と g_{k+1}={k+1,2} は k=2 で一致するが、n≥6 なので k≥3 で問題ない(論文は n≥6 を仮定しているので正しいが、この点は書かれていない) |
| 補題 4.3 | 正しい | 3⌊n/2⌋−2 > n ⇔ n > 7 を確認。⌊n/2⌋ ≥ 4 なので「残りを n−2 にまとめる」が空にならない |
| 補題 4.5(n=6、7) | 正しい | n=6 の 11 個を手で数え直し、全て固定されることを確認。n=7 の g_2 の上被覆 {h_4, g_3, w}、w の上被覆 {g_4, x} も正しい |
| 補題 5.1〜5.5 | 正しい | 5.2 の 3 つの併合が相異なること。5.3 の z の積がどちらも q a^2 = n、z ≤ {qa,a} の分け方、積 q^2 の部分多重集合は {q^2} か {q,q} しかないこと |
| 定理 5.6(核の強い帰納) | 正しい | 段 1: n=pa^2 のとき s∣a、n/s の p の指数 1+2v_p(a) は奇数、s∣n/s かつ p∣n/s なので n/s は素数の 5 乗でない → 帰納法の仮定を n/s(<n)に使う。段 2: n/p=r^5 なら n/r = p r^4 に帰納法、補題 5.4 と系 3.3。どの段も n より小さい数にだけ仮定を使っている |
| 補題 6.1 | 正しい(説明不足 1 点) | q↦q' の well-defined と単射の説明が無い(A3) |
| 命題 6.2 | 正しい | ブロック B ごとの count_q(B)+2 ≤ 2\|B\| と等号条件(B が q 以外の素数 1 つか {q,q})。(c)(d) の元の大きさ: どれも Ω−⌈e/2⌉ 個で e+2\|x\|+1 = 2Ω。(d) の 2 つが相異なること(片方だけ q^3 を含む、e=1 では qr と qs) |
| 命題 6.3 | 正しい | 差が 1 で、大きいほうが偶数、小さいほうが奇数の場合だけが残る。ψ と ψ^{-1} の対称性で「say e_q」は一般性を失わない。e_p=1、e_q=2 で第 3 の素数が無ければ n=q^2 p で除外済み |
| 補題 7.1〜7.3 | 正しい | 7.3(i) で u=st が n を割ること(s∣a、t∣b)、a∤st(a の第 2 の素数)。(ii) の u=s^{M+1}。形の部分の b∤pr。**7.3 は片方向(普遍 ⇒ 形)だけを主張しており、逆は偽**(§3 参照)。論文は逆を主張していないので正しいが、一言あると誤読を防げる(A9) |
| 補題 7.4、7.5 | 正しい | 7.4 の 2 つの場合分け(s1 s2 = r^j なら q = t で d = c_q) |
| 補題 7.6〜7.8 | 正しい | 2 つの族が交わらないこと(a≠b)。Δ=(k−1)(T−1)−1 と 3 つの小さい場合の値(e−1 と e−1、e−2 と e−1、偶奇で一致/1 違い)を手で計算し直した |
| 補題 7.9 | 正しい | (c) の 3 つの併合が相異なること |
| 定理 7.10 | 正しい | d≠c_q(r∣n/p^k から n/p^k≠p)、r'=q と j≥2、L の不等式の連鎖、e_p=3 ⇒ T_p=2 ⇒ n=p^3 r、e_p≥4 ⇒ r∣n/p^4、τ(n/q)=e_q T_q が偶数 |
| 補題 8.1、8.2、定理 8.3 | 正しい(説明不足 1 点) | 8.2 は t+1 での式 [b_i=t+1] = \|P\|−1 から矛盾。8.3 は「n=a^3 b で m がそうでない」側を書いていない(対称、A6) |
| 第 8 節「if」 | 正しい(言い回し 1 点) | 「(so n≠a^2b, n≠a^3b)」は仮定からであって 2 素数からではない(A5) |
| 補題 9.1、9.2、命題 9.3、9.4 | 正しい | 9.1 の 0̂ の比較(a≠b)。9.4 の手の証明: Fac(24) の {2,3,4} は 3 つの余原子の全ての下、{2,2,6} は 2 つ、{3,8} は下被覆 1 つ |
| 第 9 節「Why the exclusions」 | 正しい | c_r={p^2,r}、c_p={p,pr}、Fac(p^3 r) の {p^2,pr}↔c_p、V_(5) の 1+2+2↔1+1+3 が 1+4 を固定 |
| 第 10 節 | 正しい | (5,3) で L(c_r) = 0+⌊17/2⌋ = 8、L(c_{p,2}) = 1+⌊15/2⌋ = 8 を確認 |

境界の場合(手で確認): 質量 2(Fac(p^2)、Fac(pq) は 2 点の鎖、(1,1) の入れ替えは自明に作用)、質量 3(Fac(p^2 r) は 4 点、2 つの原子が双子)、Fac(p^3) と Fac(p^4) の c_q、指数 1 の 6.2(c)(d)、2 色の 7.3(b が素数のとき c_b)。いずれも論文と一致。

## 3. 独立の再計算(標準ライブラリだけ、著者のコードは見ていない)

`claude/REQ-256/recheck.py`(0.1 秒、18 MB)、`autos.py`(9.8 秒、36 MB)、`counts.py`。

| 検査 | 範囲 | 結果 |
|---|---|---|
| 補題 7.1(単元の余原子は普遍)、7.3(普遍 ⇒ {p^k, n/p^k}、k=1 か p∣n/p^k) | 質量 2〜7 の全ての形 43 個、余原子 549 個 | 反例 0 |
| 7.3 の逆 | 同上 | **逆は偽**: 2 色以上で 7 個の形で反例。例 Fac(144)(形 (4,2))の {8,18} は形に合うが {12,12} と隣接しない。他に (4,1,1) の {8,30}、(5,2) の {16,18}、(5,1,1)、(4,3)、(4,2,1)、(4,1,1,1)。論文は逆を主張していない |
| 補題 7.6(a≠b で L = coat(a)+coat(b)、coat = ⌊(τ−1)/2⌋) | 全ての余原子 | 反例 0 |
| 補題 7.7 の式、7.8 の不等式と等号条件 | 2 色以上の全ての c_{p,k} | 反例 0(7.8 の場合 38 個、うち等号 5 個、全て k=2 で条件どおり) |
| TwoThin: 7.9(b)、7.9(c)(n/q が平方でなければ c_q は two-thin でなく、薄い下被覆は {q,q,n/q^2} だけ) | 全て | 反例 0(7.9(b) の該当 10 個) |
| 補題 7.4(共通の下被覆 ≤1 で形が {q,r^j,n/(q r^j)})、7.5 の帰結(c_p と c_{p,k} は二重隣接) | 全て | 反例 0 |
| 命題 6.2(a)(b)(c)(d) | 全ての形と素数 | 反例 0((d) の該当 83 個) |
| 補題 8.2 | \|P\|=2,3、値 1〜4 の全て | 仮定を満たす 80 組で反例 0 |
| 原子数 ≠ 余原子数(命題 1.5 の概略) | 質量 4〜25 の全ての形 | 一致する形 0 |
| 全自己同型(個別化と精密化、葉ごとに全ての被覆関係を検査) | 質量 1〜6 の全 29 形、ほかに (7)、(6,1)、(5,2)、(4,3)、(3,3,1)、(4,1,1,1) | 色の置換で誘導されない自己同型があるのは (2,1)、(4)、(3,1)、(5) だけ。作用が忠実でないのは (1,1) だけ。他は \|Aut\| = \|G_λ\| |
| 例外の入れ替え | 12・24・16・32 | \|Aut\| = 2, 2, 2, 4。全ての非恒等元が対合。論文の 5 組はどれも双子(比較不能で、他の全ての元との上下関係が同じ) |

## 4. 正直さ

- AI 作成・AI 査読・人は未確認: 冒頭の Status、README の先頭、12 節に明記。正確。
- Lean の範囲: 「[Lean] は同一視と補題 2.5 を除いて」と 1.2 節で定義し、各所で守られている。12・24・16・32 だけの文であることも正しく書かれている。
- Ziegler (1986) 未入手、[JAC] 未確認、新規性は検索の範囲まで、version 3 では新しい検索をしていない: 1.4 節と 13 節に明記。「new」「first」を主張に使っている箇所は無い(「not claimed as new」「does not claim to be first」だけ)。
- 付録 A(旧証明)は「独立の支え、第 2〜9 節では使わない」と位置づけられ、本文でも使われていない。
- 査読の履歴: ANS-243・247・249 の判定(置換の後に公開)、ANS-249 の置換 9 件、ANS-250 の判定(ACCEPT AFTER LISTED EDITS)は報告ファイルと一致。12.2 節の項目 6 の時刻「07:40–10:11 JST」は 6 ファイルまでの範囲で、7 番目のファイル(ファイル時刻 10:25)は外れる(A8)。
- 12.1 節・README の「version 3 は未査読」は、この報告を反映するときに「ANS-256(Claude、同系列、独立でない)が査読」に更新が要る(調整役の作業。置換には含めない)。

## 5. 置換

A1. 旧: `and the four exceptional posets, which have at most seven elements.`
   新: `and the four exceptional posets (at most seven elements each; $V_{(6)}$ and $V_{(7)}$ have 11 and 15).`

A2. 旧: `Write $c_2=\lbrace n-2,2\rbrace=g_{n-2}$.`
   新: `Write $c_2=\lbrace n-2,2\rbrace=g_{n-2}$ (in this section only; it is not the singleton coatom of the prime $2$, which for $p=2$ is $c_p=h_{n-1}$).`

A3. 旧: `The map $q\mapsto q'$ is a bijection $f$ of the prime divisors preserving exponents`
   新: `For $\Omega(n)\ge3$ the prime $q'$ is determined by $c_{q'}$ (Proposition 2.2(c)) and $q\mapsto q'$ is injective because $\psi$ is, so it is a bijection $f$ of the prime divisors preserving exponents (for $\Omega(n)\le2$ the only automorphism is the identity)`

A4. 旧: `and conversely, is Lemma 2.5, proved on paper only.`
   新: `and conversely, is Lemma 2.5; the forward direction is proved on paper only, and for the converse Lean supplies the side conditions of AutFromPrimes (exists_primeMapIso).`

A5. 旧: `- $n$ has two distinct primes (so $n\ne a^2b$, $n\ne a^3b$).`
   新: `- $n$ has two distinct primes (and, by hypothesis, $n\ne a^2b$, $n\ne a^3b$).`

A6. 旧: `*If $m=a^3b$ and $n$ is not of this form:*`
   新: `*If $m=a^3b$ and $n$ is not of this form (the case with $n$ and $m$ exchanged is the same with the inverse isomorphism):*`

A7. 旧: `shows that every automorphism fixes the elements outside the twin pairs and maps each pair to itself`
   新: `shows that every automorphism preserves the given classes of elements with the same number of factors, which for 12, 16 and 32 already forces it to fix the elements outside the twin pairs and map each pair to itself; for 24 the Lean proof adds the order argument of the hand proof above ({2,3,4}, then {2,2,6}, then {3,8} are fixed)`

A8. 旧: `6. **Lean** (2026-12-16, 07:40–10:11 JST).`
   新: `6. **Lean** (2026-12-16 JST: the first six files between 07:40 and 10:11, the seventh later the same morning).`

A9. 旧: `for a prime $p$ and $k\ge1$ with $k=1$ or $p\mid n/p^k$.`
   新: `for a prime $p$ and $k\ge1$ with $k=1$ or $p\mid n/p^k$. (Only this direction is claimed; the converse fails: in $\mathrm{Fac}(144)$ the coatom $\lbrace8,18\rbrace$ has this form but is not adjacent to $\lbrace12,12\rbrace$.)`

C1. 旧: `These three facts are read off from the computed automorphisms (Theorem 1.1(b)); there are no Lean counterexamples.`
   新: `These three facts were read off from the computed automorphisms (Theorem 1.1(b)); when this row was written there were no Lean counterexamples (since Automorphisms7.lean they follow from aut12, aut24 and aut32b).`

C2. 旧: `Not used in the paper; noted here only.`
   新: `Not used in the paper; noted here only. Likewise the docstring of autFromPrimes_iff calls the classification Theorem 1.1(b) (Theorem 1.1(a) of version 3), and several docstrings (e.g. inducedAut_fix, fix_coatom_one, one_colour_rigid) use the numbering of version 2.`

(README.md への置換は無い。どの旧文字列も対象ファイルにちょうど 1 回現れることを `grep -cF` で確認した。)

## 6. 査読者について

この査読は Anthropic Claude による。著者と同じ系列の AI なので独立な査読ではなく、同じ見落としを共有しうる(version 2 では Claude の査読者が誤りを見逃し、Codex が見つけた)。Lean の再コンパイルはせず、コンパイルの結果は `lean/README.md` の記録に頼った。人は誰も確認していない。
