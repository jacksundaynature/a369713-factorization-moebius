# ANS-268: 論文 5(papers/intervals/)の査読報告

- 対象: `public/a369713-factorization-moebius/papers/intervals/`(paper.md version 1、README.md、inconsistencies.md、verification_summary.txt、verify/)
- 査読者: Anthropic Claude(Opus 系。**著者と同じ Claude 系の AI**)。**人による確認はない。** 敵対的な査読(誤りがあると仮定して探す)として行った。
- 日時: 2026-12-16 15:30 JST 頃(`date` で読んだ値 15:24 JST の直後)
- 行ったこと: 第 2〜6 節の証明を論文だけで 1 段ずつ追跡。[Lean] の名前の全数 grep と主要な宣言の文面の照合(Lean は実行していない)。verify/ を 1 回実行し、コードを読んだ。小さな独立の確認 1 本(`claude/REQ-268/small_checks.py`)。

## 総合判定: 置換の後に公開

定理 1.1・1.2 の証明に誤りは見つからなかった。指示された全ての段(補題 3.3、命題 3.7、定理 4.1、命題 5.5、定理 6.5、命題 6.6〜6.9、補題 6.11、6.13、定理 1.1・1.2 の最終段)は、この論文だけを読んで追えた。ただし次の 3 点は直す必要がある(いずれも主張の文や証明ではなく、要約の文と印の誤り)。

1. **次数 2 の例外の抜け(5 回目)。** 定義 1.0 の後の「So a gluing is a family of colour bijections on the maximal blocks …」と、要旨の「gluings of colour bijections」は、直前の文(次数 2 のブロックでは任意の全単射、$u^2v$ では交換)と矛盾する。これは素材で ANS-262 が直した B3 と同じ誤りである。命題 3.7 の後の「families of local isomorphisms that agree on shared monomials」は、さらに**全単射性を落としている**。反例: $\psi(uv)=\psi(uw)=ab$ は $\langle uv,uw\rangle$ の両方のブロックで局所同型であり、$\langle ab,ab\rangle$ へ写すが、区間の元の数は 4 と 3 で同型でない(独立の計算で確認)。定義 1.0 そのものと定理 3.5・3.6 は正しい。
2. **Lean の印が強すぎる箇所。** 補題 5.1 は [Lean: `gluing_pack`] とされている。しかし `gluing_pack` はパッキングを分解する補題にすぎない。任意の $X,Y$ と $s$ 同変な $\Phi_0$ についての同型の主張は Lean にない(R2 の場合だけが `ruleR2` の中で使われる)。ほかに、定理 1.4 の印が命題 2.6(ii)(有限計算)を Lean に含めている。Claim の Evidence は (i) の全体を Lean としているが、成分分解の反復は手による。
3. **Claim と README の「two blocks」。** $\langle u^5\rangle$ は 1 ブロックである。

このほか、verify/ の実行で `verification_summary.txt` が上書きされた(下の §5)。

## 1. 主張ごとの判定

| 主張 | 判定 | 根拠・所見 |
|---|---|---|
| 補題 2.1(非単位模型) | 正しい。印は少し強い | Lean は $V_s$ の中の順序の埋め込み(`le_iff_pack`、`eq_of_nonunit_eq`)と、$\bar x$ だけで決まること(`iic_iso_of_nonunit_eq`)まで。$\mathcal U$ での全射性(「全ての $w\preceq\bar x$ が現れる」)は手による(A11) |
| 定理 2.2、系 2.3 | 正しい | 証明を追跡した。`splitIso` の仮定 $(A\cap B).card\le1$ と `lower_interval_tfae` の 3 条件は本文と一致する |
| 定理 2.4、系 2.5 | 正しい | (c)⇒(b) を 1 段ずつ確認した(共通の群を除く、$C=\emptyset$、残りの分割での再帰)。`upper_interval_tfae` の (a) は `MultisetPartition x.blocks ≃o Ici x` で、本文の $V_\mu$ と一致する |
| 命題 2.6 | 正しい。定理 1.4 の印が誤り | (i) は Lean、(ii) は有限計算(44 個と比較、検証器で PASS)。定理 1.4 の [Lean, except …] は (ii) を落としている(A6) |
| 補題 3.1 | 正しい。表の印が強い | Lean は $V_s$ の被覆、$\mathcal U$ の形は手(本文の見出しは正しい。表は "Lean" だけ。A10) |
| 補題 3.2(LC) | 正しい | 「$\mu-1$ が現れる」から $\mu=\mu'$ を導く段は最小値の比較として成り立つ($w=\langle E,E\rangle$ では $\mu$ 個の元が $S$ にないが、結論は変わらない) |
| 補題 3.3(双子) | 正しい | (iv) の場合分けを全て追跡した。次数 2 の $G$ のときの $\langle m\rangle$、$k\ge5$ で 3 つ組が出ること、どちらも正しい。独立の計算で、次数 $\le8$ の全ての下側集合の中の双子の対は 3 型だけだった(`small_checks.py`) |
| 命題 3.4、定理 3.5、3.6 | 正しい | Lean の文面と一致する(定理 I の (a) は空の族も含むが自明に同値。`IsMaxBlock` は「他のメンバーが真の倍数でない」で、等しいブロックの扱いは本文と一致する) |
| 命題 3.7 | 正しい | 自己同型の数 2,2,2,4 と、そのうち単項式で誘導されるもの 2,1,1,1 は検証器の出力と一致する |
| **定義 1.0 の後の要約文、命題 3.7 の後の要約文、要旨の 1 句** | **誤り(要約のみ)** | 上の 1。A1〜A3 |
| 系 3.8 | 正しい | I₃ の「preserving block multiplicities」は Lean の仮定(ブロックの多重集合を写す)より弱く読める(A13) |
| 補題 4.2、定理 4.1 | 正しい | 基底(質量 $\le8$ に全ての相手が入る: 次数 $\le2r$)、次数 6(11 の形のうち 7 は (A) が 2 色以上。(4,1,1) では 2 色が (B) になりうるが、論文の「(A) はちょうど 1 色」と矛盾しない)、帰納($q(n)<q(n-1)+q(n-2)$ の単射の議論、$2p(n-1)>p(n)$)を全て追跡した |
| 系 4.3 | 正しい | 表との照合で、$B+a$ が (3,1)・(4,1) の 2 つの向きを両方調べている |
| 補題 5.1 | 証明は正しい。**Lean の印が誤り** | 上の 2(A7〜A9) |
| 定理 5.2、補題 5.3 | 正しい | $u^4v$ の明示の同型を 12 元全てで確認した(順序と $uv$ 同変性) |
| 命題 5.5(正規形) | 正しい | 指示の 3 点を確認した。(a) 同時に割った後に、新たに割れるブロックは生じない。色 $c\ne u$ での指数は $\le T_c\le1$ のままで、色 $u$ では $u^2$ が阻止役を引き継ぐ。(b) 同じ $u$ で割れる候補が 2 つあると、互いに阻止し合う。(c) $u^4$ を割ってできた $u^3v^\varepsilon$ は $u^2$ に阻止される。第 2 の操作は阻止の状態も孤立の状態も変えない。R2 で生じた $u^2v$ は $u^2$ と隣接する。他のブロックとの隣接は $uv$ を通じたまま。「1 回の R2 または補題 5.3 で $N$ が等しい」も成り立つ |
| 補題 6.2〜6.4 | 正しい | 次数 2 と (5) の場合を確認した。6.4 の (3,1) から (4,1) への帰着は $\Phi^{-1}$ と $y$ の正規性を使っており、正しい |
| 定理 6.5 | 正しい | (3)・(2,1) は階数 2 なので補題 6.3 の最小性の仮定が成り立つ。(4) は直接扱っている(交差する場合としない場合の両方で $\Phi(\langle u^2\rangle)=\langle w^2\rangle$)。$q\in\downarrow x$ を正規性から出す 3 か所の場合分けも完全である |
| 命題 6.6、6.7 | 正しい | 上側被覆の表($|\mathrm{LC}|$ の値、$m=u^2$ で 2)を全て再計算した。6.7 の $a_x,e_x$ の両側の数え上げ、$C_1=u^2$ の先の処理(C1)、$C_1=u^2c$ の枝の $e\ne w$(C2)も正しい |
| 命題 6.8、6.9 | 正しい | (b) の次数 4 の約数 11 個の分類、(c) の 15+1 対、(d) の 2 つで、資料は合わせて 23 個になり、検証器の 23 と一致する |
| 定理 6.10 | 正しい | (4) の第 3 の場合を 6.9(a) で除く段は、$\langle u^2c,u^3\rangle\preceq x$ による |
| 補題 6.11、系 6.12 | 正しい | 次数 2 を別に扱っている。$M(x^*)=M(y)$ の段も正しい |
| 補題 6.13 | 正しい(有限計算) | 44 / 38 / 38 を再実行で確認した。`twin_eligible` は仮定の「交差した双子の対」を正しく実装している |
| 定理 1.2・1.1 の最終段 | 正しい | 双子の対が $\downarrow K$ に入ること(定理 2.2)、$\alpha$ を各成分で別々に取ること、$\Phi\circ\alpha^{-1}$ に悪い元が残らないこと、を確認した |
| 系 (1)〜(3) | 正しい | (2) は $y=x$ の定理 1.2。(3) は系 6.12 |
| 命題 7.1、例 7.2 | 正しい | `RuleStep` の定義は本文と一致する(両向き、成分の和への適用)。例 7.2 の 26 元(再実行されていない主張)を独立に確認した(3 つとも 26 元で、互いに同型) |
| Claim・要旨・README の言い方 | 要修正 | 上の 3(A4、A5、B1) |
| 数値 | 正しい | 1,011 / 365 / 121 / 6,131 / 646 / 314 / 260 / 274、表 7.2 の 3 行、11・29・38、12・20 元、8 元、136 元は、全て今回の実行の出力と一致する。ANS-266 の数(1,010 / 364 / 98,195)も素材と一致する |
| 来歴・新規性 | 妥当 | 新規性を主張していない。Ziegler 1986 を未入手と明記している |

## 2. [Lean] の確認

- 論文が挙げた 37 個の名前は全て実在する(`Intervals.lean` / `IntervalRigidity.lean` / `IntervalGluing.lean`)。さらに `IntervalGluing.lean` の中で、全てに `#print axioms` がある。`sorry`・`axiom`・`native_decide` は 0 件。[P4] の 3 つの名前は `Automorphisms8.lean` に実在する。
- 文面を読んで本文と照合したもの: `lower_interval_tfae`、`two_block_lower_interval_tfae`、`upper_interval_tfae`、`card_Ici_le`、`iccIsoOfFree`、`splitIso`、`upper_interval_iso_of_free_of_rename`、`upper_interval_not_iso_of_rename`、`icc221_not_iso_lower_interval`、`le_iff_pack`、`eq_of_nonunit_eq`、`iic_iso_of_nonunit_eq`、`covBy_iff_*`、`eq_of_lowerCovers_eq`、`iic_iso_nonunit_eq`、`iic_aut_eq_refl`、`iic_iso_ext_of_simple`、`theoremI`、`theoremI_converse`、`theoremI3`、`ruleR3`、`ruleR3G`、`family3_iso`、`coatomSplit_lower_interval`、`simple_lowerCover_form`、`simple_lowerCover_unique`、`theoremG`(+ `IsMaxBlock`、`LocalIso`)、`theoremC_step`、`gluing_pack`、`ruleR2`(+ `tb`、`phiR2`)、`r2Finite`、`cex_iso`、`cex_not_ruleEquiv`(+ `RuleStep`)。
- 本文が Lean より強いことを言っている箇所: 補題 5.1(上の 2)、補題 2.1 の全射性、表の補題 3.1、定理 1.4 の印、Claim の (i)。そのほかの印は正しい。`theoremC_step` は 2 色以上の段だけで、帰納法の仮定と形の再構成を仮定に含んでいる。本文の「the step for two colours」は正しい。
- Lean の主張は全て 1 つの $V_s$ の中の文である。$\mathcal U$ への移し替え(補題 2.1)は 1.3 節の「What remains to be trusted」に入れるのがよい。`IsMaxBlock` も同じ節の定義の一覧に加えるべきである(A12)。

## 3. 定義 1.0 と定理 G・I の一致(指示 (3))

- (a) は `theoremI` の (a) と一致する($r=1$ の整除性を含む。Lean は空の族も許すが自明)。(b) はブロックの多重集合(重複度を含む)の像で、`hb` と一致する。
- 極大ブロックは `IsMaxBlock`(等しいブロックはどちらも極大)と一致する。`theoremG` は $\psi$ の全単射性(`hφψ`、`hψφ`)と、$y$ 側の局所同型を仮定している。本文の定理 3.6 はこれを正しく述べている。
- ずれは要約の 2 文だけ(A1、A2)。なお、全単射性と (b) があれば $y$ 側の条件は $x$ 側から出る($y$ の極大ブロックは $x$ の極大ブロックの像になる)。しかし全単射性は落とせない(上の反例)。
- 系 (1)〜(3) は出る。

## 4. 直すべき点(置換)

A = paper.md、B = README.md、C = inconsistencies.md。旧文字列は全て `grep -cF` で各ファイルにちょうど 1 回現れることを確認した。

A1. 旧: `So a gluing is a family of colour bijections on the maximal blocks that agree on shared monomials.`
   新: `So a gluing is a bijection $M(x)\to M(y)$ that restricts to one of these local isomorphisms on every maximal block and maps $x$ onto $y$; it need not come from colour bijections (blocks of degree two, and the exchange on blocks $u^2v$).`

A2. 旧: `So the gluings are exactly the families of local isomorphisms that agree on shared monomials (and map blocks to blocks).`
   新: `So the gluings are exactly the bijections $M(x)\to M(y)$ that restrict to local isomorphisms on the maximal blocks of $x$ and of $y$ and map $x$ onto $y$. Bijectivity is not automatic: $\psi(uv)=\psi(uw)=ab$ is a local isomorphism on both blocks of $\langle uv,uw\rangle$ and maps it onto $\langle ab,ab\rangle$, but the two lower intervals have 4 and 3 elements.`

A3. 旧: `the isomorphisms of this kind are gluings of colour bijections`
   新: `the isomorphisms of this kind are the gluings (colour bijections on blocks of degree $\ge3$, up to the exchange $u^2\leftrightarrow uv$ on blocks $u^2v$; any bijection on blocks of degree two)`

A4. 旧: `automorphisms of at most nine kinds of small components (two blocks, degree at most six)`
   新: `automorphisms of small components of nine kinds (at most two blocks, degree at most six)`

A5. 旧: `> Evidence: (i) and the ingredients of (ii) that do not involve the classification`
   新: `> Evidence: (i) (except the iteration of the component splitting, by hand, and Proposition 2.6(ii), a finite computation) and the ingredients of (ii) that do not involve the classification`

A6. 旧: `\[Lean, except the full component decomposition (hand; one step in Lean)\]`
   新: `\[Lean, except the full component decomposition (hand; one step in Lean) and Proposition 2.6(ii) (finite computation)\]`

A7. 旧: <<<**Lemma 5.1 (gluing along one atom) [Lean: `gluing_pack`].**>>>
   新: <<<**Lemma 5.1 (gluing along one atom) [hand; the packing step is Lean `gluing_pack`, and the case used for R2 is proved inside Lean `ruleR2`].**>>>

A8. 旧: <<<| Lemma 5.1 (gluing along one atom) | Lean | `gluing_pack` |>>>
   新: <<<| Lemma 5.1 (gluing along one atom) | hand; packing step Lean (used inside `ruleR2`) | `gluing_pack` |>>>

A9. 旧: `R2 with Lemma 5.1, one step of Theorem C`
   新: `R2 with the packing form of Lemma 5.1, one step of Theorem C`

A10. 旧: `| Lemma 3.1 (covers) | Lean |`
   新: `| Lemma 3.1 (covers) | Lean in $V_s$; the form in $\mathcal U$ by hand |`

A11. 旧: <<<**Lemma 2.1 (non-unit model) [Lean: `le_iff_pack`, `eq_of_nonunit_eq`, `iic_iso_of_nonunit_eq`].**>>>
   新: <<<**Lemma 2.1 (non-unit model) [Lean: `le_iff_pack`, `eq_of_nonunit_eq`, `iic_iso_of_nonunit_eq`; that every $w\preceq\bar x$ arises: hand].**>>>

A12. 旧: <<<(`MultisetPartition`, `Pack`, `InM`, `nonunit`, `IsSimple`, `LocalIso`, `RuleStep`)>>>
   新: <<<(`MultisetPartition`, `Pack`, `InM`, `nonunit`, `IsSimple`, `IsMaxBlock`, `LocalIso`, `RuleStep`; all stated inside one $V_s$ and transferred to $\mathcal U$ by Lemma 2.1)>>>

A13. 旧: `every isomorphism of the divisibility posets $M(x)\cong M(y)$ preserving block multiplicities is a gluing`
   新: `every isomorphism of the divisibility posets $M(x)\cong M(y)$ that maps the multiset $x$ onto $y$ is a gluing`

A14. 旧: `$[a\mid b\mid ab\mid x,\hat1]$ in $V_{(2,2,1)}$ has 14 elements`
   新: `$[a\mid b\mid ab\mid c,\hat1]$ in $V_{(2,2,1)}$ ([P1] writes $x$ for the colour $c$) has 14 elements`

A15. 旧: `about 30 s, peak 152 MB`
   新: `about 30 s, peak about 150 MB`

A16(任意。査読を経た後の状態表示。12 行目の Status と README の Status も同じ趣旨で直すとよい). 旧: `**This text has not been refereed** by anyone, AI or human; it will be updated after refereeing.`
   新: `This text was refereed once by AI (ANS-268, Anthropic Claude, the same model family as the author); **no human has refereed it.**`

B1. 旧: `nine kinds of two-block components`
   新: `nine kinds of components with at most two blocks (one of them, $\langle u^5\rangle$, is a single block)`

B2. 旧: `about 30 s, peak 152 MB`
   新: `about 30 s, peak about 150 MB`

C1. 旧: `No error that changes a statement of the sources was found while writing.`
   新: `No error that changes a statement of the sources was found while writing. The AI referee of version 1 of the paper (ANS-268) found that two summary sentences of the paper repeated B3 ("a gluing is a family of colour bijections") and omitted bijectivity; corrected in the paper.`

## 5. verify/ の実行(指示 (5))

- `python3 verify/run_all.py` を 1 回実行した(15:13 JST 頃): **OVERALL PASS、6 of 6**、29.2 s。最大 RSS は 150,306,816 B(`/usr/bin/time -l` でも同じ値)。出力は `claude/REQ-268/run_all.out` に保存した。
- **注意: `run_all.py` は対象フォルダの `verification_summary.txt` を書き換える。** 今回の実行で上書きされた(更新時刻 15:13)。数え上げの値は論文の値と全て一致し、変わったのは時間とピークだけ(論文は 152 MB。現在のファイルは 150,306,816 B)。A15・B2 はこれに合わせた案である。書き換えを避けたい場合は、run_all.py に出力先を指定する引数を付けるのがよい。
- コードを読んだ範囲: `common.py`(下側被覆による構成、同型の全列挙: 下側被覆の集合を厳密に一致させる後戻り探索で、WL は候補を絞るだけ。原子グラフによる相手の列挙: 階数・原子の数・ループ・次数 $\le r+1$。正規形 `nf` は定義 1.0′ と一致。`findpsi` は (a) を全ての $V_D$ で両向きに確認し、(b) を重複度のラベルで確認する)、`check_mass8`、`check_C6`、`check_local`。表 6.1 の範囲どおりに調べている。`check_mass8` の定理 1.1 の再現は「同型 ⇒ 接着あり」の向きだけである(逆向きは Lean の定理 3.5 に任せている)。これは本文の書き方と一致する。
- 独立の小さな確認(`claude/REQ-268/small_checks.py`、数秒。構成には verify/common.py の `Poset` を使ったので、完全に独立ではない): (i) 質量 $\le8$ の全ての下側集合の中の双子の対は $(\langle u^3\rangle,\langle u^2,u^2\rangle)$、$(\langle u^2v\rangle,\langle u^2,uv\rangle)$、$(\langle u^4\rangle,\langle u^3,u^2\rangle)$ の 3 型だけ(補題 3.3(iv) と一致)。(ii) 例 7.2 の 3 つの区間はいずれも 26 元で、互いに同型。(iii) $\downarrow\langle uv,uw\rangle$ は 4 元、$\downarrow\langle ab,ab\rangle$ は 3 元(A2 の反例)。

## 6. 軽微な所見(置換は不要)

- 1.4 節で [P1] の粗化の半順序を $\mathcal U(u)$ と書いている。本論文の普遍半順序 $\mathcal U$ と記号が重なる。
- 補題 6.3 の $D=u^4$ の結論は、定理 6.5 (4) では使われていない(直接示し直している)。害はない。
- 命題 5.5 の証明の「more generally, no operation ever removes … a member of $u$-degree $\ge2$」は「他のメンバーのうち」を補うと正確になる(結論は正しい)。
- 定理 2.2 は「一歩は Lean」とある。`splitIso` を成分ごとに反復するだけなので、実質的な隙間はない。

## 7. 査読者についての注記

この報告は Anthropic Claude(著者と同じ Claude 系)が書いた。人は確認していない。Lean は実行していない(名前と文面の照合だけ)。MathOverflow・Stack Exchange は参照していない。書き込みはこのファイルと `claude/REQ-268/`(`small_checks.py`、`run_all.out`、`run_all.err`)だけである。ただし verify/ の実行により、対象の `verification_summary.txt` が上書きされた(§5)。
