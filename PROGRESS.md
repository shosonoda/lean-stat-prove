# PROGRESS

## 2026-11-18 / 19

- 計画を作成し承認を得た（`PLAN.md`）．底本は camera-ready 版（`03icml2026camera`）．
- **M1 完了**: 定義 3 モジュール（`Setting/{VerifierSystem,Learning,Truncation}`）と，論文の全主張の
  文のスケルトン（13 モジュール，`sorry` 42 個）．`lake build` は成功．
  - 設計: $\mathrm{Prov}_t$ を再帰で定義し $V_t^*$ はその指示関数．方策は残り地平で添字づけた決定的
    Markov 方策．回帰層は一般の距離空間 $Z$ と目標関数 $Q$ で述べ，主定理で $Z=\mathcal X\times\mathcal A$，
    $Q=Q_t^*$ に特殊化．
  - 文を書く過程で見つけた論点は `ToDraft.md`（証明の誤り 5 件，仮定の明確化 8 件，決定的設定に固有の
    退化 5 件）．特に「誤差 $1/2$ 未満なら厳密に最適」（`thm:exact`）を新しい定理として追加した．
- **M0**: RIKYU 用スクリプト（`script/rikyu.sh`，`script/rikyu/`）を作成．ssh 接続・API 疎通を確認．
  スモークジョブ（1 GPU × 30 分，上限 150 円）を投入．
- **M2–M4 進行中**: ローカルのサブエージェント 4 本が並行で証明中
  （`MDP/Bellman`，`Regret/*`，`Regression/Coverage`，`Regression/Uniform`）．
  `MDP/{Measurability,Length,DetMDP,Faithful,WellPosed}` と `Truncation` は RIKYU のワーカーに回す予定．

## 2026-11-19（続き）

- **M2–M5 完了**: 論文のラベル付き主張をすべて証明した．`sorry` なし，全定理の公理は
  `propext, Classical.choice, Quot.sound` のみ（RIKYU 計算ノード上の `lake build` と `#print axioms` で確認）．
  Lean 3,660 行・20 モジュール．現状は `SUMMARY.md`．
  - ローカルのサブエージェント: `MDP/Bellman`，`MDP/Faithful`，`Regret/*`，`Regression/*`，`Main`，`ToMathlib/*`．
  - RIKYU の生成 AI（ワーカー）: `MDP/{Measurability,DetMDP,Length,WellPosed}` と `Truncation` の 17 補題中 16 補題
    （`kimi-k3.1-pro` 15，`deepseek-v4.1-flash` 1）．残る `len_eq_sum` は親が証明．
  - 文の修正: マージン定理の非負仮定を深さ $1..B$ に限定，`len_eq_sum` の束縛変数の型（`ℕ∞` → `ℕ`），
    `label_concentration` の不要な仮定 $m\ge 1$ を削除．
- **Lean のビルドを RIKYU に移した**: ローカル環境が非力なため，`script/rikyu.sh session start` で計算ノード上に
  リポジトリを置いたまま待機するジョブを立て，`script/rikyu.sh build` / `lean` / `exec` / `blueprint` で
  作業ツリーを同期して実行する．ローカルでは `lake` を回さない．
- **M7（一部）**: Comparator の Challenge / Solution を `script/gen_comparator.py` でライブラリから生成し，
  18 定理が合格（sandbox なしの fake-landrun）．`comparator/README.md` と `home_page/comparator.html` を更新．
  blueprint の TeX 抽出は RIKYU で成功．
- 論文への指摘は `ToDraft.md`（証明の誤り・不備 9 件，仮定の明確化 9 件，決定的設定に固有の退化 5 件）．

### 見つかった問題・メモ

- ローカルの `leanblueprint` は `pygraphviz` の読み込みに失敗する（Homebrew の graphviz 更新で
  `libcgraph.8.dylib` が無くなった）．依存グラフつきの blueprint は
  `pip install --force-reinstall --no-cache-dir pygraphviz` などで直すまで生成できない．
- RIKYU の API は 16 並列で HTTP 429（レート制限）が出る．`kimi-k3.1-pro` 以外のモデルは
  「回答に lean コードブロックがない」失敗が多く，プロンプトか `max_tokens` の調整が要る．
- 計算ノードに `landrun` / `bwrap` が無いので Comparator は sandbox なし．

### 次にやること

- blueprint（依存グラフつき HTML と PDF）の生成，`README.public.md` の更新，公開（承認後）．
- M6 の検討: 論文より仮定を緩める・結論を強める方向（`ToDraft.md` の C を Lean で確定させる:
  ノイズ項なしの回帰定理，マージン条件の自動成立，確率的 rollout 方策 $Q^\mu_t\in[0,1]$ への一般化，
  ランダム化・履歴依存方策）．
- `PLAN.md` §9 の「形式化後にやりたいこと」．

## 2026-11-19（M6: 論文を超える拡張）

- **M6 完了**: 3 モジュールを追加し，すべて証明した（`sorry` なし，標準 3 公理，RIKYU 上の `lake build` で確認）．
  Lean 4,967 行・24 モジュール，blueprint ノード 164 個．
  - `Regret/General`: 一般の参照値 $W$ に対するリグレット解析（`value_bound`，`value_bound_margin`），
    $\eta_t$-最適な候補保持（`occupancy_bound_approx_retention`）．ローカルのサブエージェントが証明．
  - `Deterministic`: $\{0,1\}$ 値関数の Lipschitz 性の特徴づけ，ラベルが a.s. に目標と一致すること，
    ノイズ項なしの回帰定理，マージン条件の自動成立，主定理の厳密最適性版（`main_theorem_exact`）．
  - `Rollout`: ランダム化 Markov 方策 $\mu$ の値を参照値とする近似方策改善（`policy_improvement_bound`）と，
    目標を $Q^\mu_t\in[0,1]$ にした主定理（`main_theorem_rollout`）．
  - RIKYU のワーカー（2 回目）: 10 補題中 9 補題を受理（取り込んだ証明は `kimi-k3.1-pro` 8，`deepseek-v4.1-flash` 1）．残る `marginCondition_qstar` は親が証明．
- **Comparator**: 28 定理（論文 18 + 拡張 10）が合格（commit `5072ae6`，sandbox なし）．
  Challenge は `Setting.Extensions` も import する．
- **blueprint**: `pygraphviz` を入れ直し，依存グラフつき HTML と PDF をローカルで生成できた．
  PDF は証明ステップの docstring 中のコードスパン（Unicode や `^`，`_` を含むもの）で止まるので，
  LaTeX 数式に書き直した．`script/fix_blueprint_tex.py` は `·` の後の docstring も扱う．
- コミットの帰属を `Claude Fable 5.2` に統一した．
- RIKYU の費用は累計 約 965 円（内訳は `SUMMARY.md`）．

### 見つかった問題・メモ

- この Mathlib では，AEMeasurable でない写像による `Measure.map` は零測度ではない
  （元の測度が零でなければ Dirac 測度）．「可測でなければ `map = 0`」を前提にした証明は通らない．
  `occupancy` の全質量が 1 以下であることには影響しない．
- `script/gen_comparator.py` は `omit ... in` を docstring の前に置く必要があった．
- ビルドセッションはアイドル待ちの費用が大きい（2 回目は 184 円の大半）．使い終えたら `session stop`．

### 次にやること

- `README.public.md` の更新，公開（`publish-code.sh`，`publish-page.sh`）は承認後．
- `PLAN.md` §9: 仮定の整理と証明の誤りの一覧（`SUMMARY.md`，`ToDraft.md` が素材），説明スライド，
  証明トレースからの証明可能性の推定手法，実データでの計算，`04neurips2026exp` の改修．
- 拡張の残り: 方策反復（D4 の繰り返し），履歴依存方策，予算配分の明示不等式．

## 2026-11-19（説明スライド）

- `../slide-overview-aimath/src/theory1st-v2.tex` を新規作成した（既存の `theory1st.tex` の改訂版．元ファイルと
  `main.tex` は変更していない）．対象は数理工学系の大学院生〜研究者，英語，17 枚．
  - 設定・仮定・主定理を形式化後の正確な形に直した（$C_{\mathrm{cov}}=4$，$\xi_t$，$r_{0,t}$ と $\eta_t\le 2r_{0,t}$，
    可測性，マージン定理の定数 $C_\Delta$）．
  - 証明の概略 2 枚（一歩補題と telescoping，被覆 + Lipschitz + Hoeffding）を追加．
  - 形式化の紹介（規模，公理，Comparator，作り方），Lean での主定理の文，
    見つかった証明の不備，決定的設定の退化と厳密最適性，rollout 方策への一般化，一般原理（参照値 $W$）．
- スライドのリポジトリではコミットしていない．`main.tex` で `\input{src/theory1st}` を
  `\input{src/theory1st-v2}` に替えると使える．
- beamer 版は密度が高いとの指摘を受け，独立した説明スライドを `slide/` に作った（HTML，英語，35 枚，1 枚 1 メッセージ）．
  動機と定式化から始まり，主定理，証明の考え方，形式検証で分かったこと，論文を超える結果まで．
  正確な定数・条件は発表者ノート（`n` キー）に回した．数式は同梱の KaTeX 0.16.9 で表示し，ネットワーク不要．
  PDF は `slide/export-pdf.sh`（headless Chrome）で書き出す．使い方は `slide/README.md`．
  `slide` は当面 `.publishignore` に入れてある（公開するなら外す）．
- 説明スライドの日本語版 `slide/index-ja.html` を追加した（英語版と同じ 35 枚・同じ順序）．
  `slide/export-pdf.sh ja` で PDF を書き出せる．
- 説明スライドを外部向け（理論のみ）にした: 両言語とも，Lean 4 による形式検証の章（12 枚），全体の流れ，
  参照先のスライドをコメントアウトし（削除はしていない），表紙の副題とフッターから Lean への言及を外し，
  まとめを「定式化，主定理，損失を決めるもの」の 3 点に書き直した．35 枚 → 21 枚．
- 説明スライドに第 4 部「補題はなぜ効くのか」（階層的な証明器，13 枚）を追加した（両言語，計 34 枚）．
  出典は arXiv:2602.10512（原稿 `../draft-ATP-Provability-Separation/04neurips2026exp`）．Lean では未検証．
  内容: カット除去の例（$L_{\mathrm{hi}}=D+1$，$L_{\mathrm{lo}}=\ell$，$L_{\mathrm{flat}}=2^D\ell+2^D-1$），模倣学習の設定，
  平坦な保証 $1-L(\eta+ce^p)$ と top-$k$ の補題，学習曲線，階層的な保証，十分標本数の比，主張の範囲
  （上界から得た十分標本数の比較であって下界ではない，など）．まとめに「階層化の効果」を加えた．
- 説明スライドに考察の 1 枚「最悪ケースの難しさは，仮定の中に残っている」を第 3 部の後に追加した（両言語）．
  NP 困難性の現れる場所を 4 点に整理: ラベル（判定オラクル），表現（分離 $1/L_Q$ と $N\gtrsim(L_H+L_Q)^d/c$），
  回帰の最適化，基準 $\mathrm{SP}_B^*=\mathbb{P}(L^*\le B)$．NP ⊂ P/poly の主張は概略（未検証）．
  日本語版はユーザーが第 4 部をコメントアウトしたので 22 枚，英語版は 35 枚．
- 日本語版を 1 ファイルのまま対外発表用（22 枚）と内部用（35 枚，Lean 4 による形式検証の章つき）に分けた．
  内部用だけの要素に `data-audience="internal"` をつけ，`deck.js` が `?internal` の有無で出し分ける．
  入口は `slide/index-ja-internal.html`，PDF は `slide/export-pdf.sh ja-internal`．
  「考え方」のスライドに迷路の絵（`slide/img/maze.png`）を入れた．

## 2026-11-20（第 II 部の計画: `04neurips2026exp`）

- `../draft-ATP-Provability-Separation/04neurips2026exp`（階層的な証明器の十分標本数，底本 commit `72e4533`）の
  形式化と主張の改良の計画を `PLAN.md` 第 II 部として作成した（状態: 承認待ち）．Lean のコードはまだ書いていない．
- 読んだもの: 本文 `body.tex`，付録 `supp-*.tex`，`code/example-cut.tex`，`rebuttal/` の `theory.md`，
  `theory-simple.md`，`summary.md`．
- 精読での予備的な指摘は `PLAN.md` §II-2（13 件）．主なもの:
  - `lem:kl-topk` はマージン条件なしで指数 $1/2$，マージン条件つきで指数 $(\beta+1)/(\beta+2)$ に改良できる
    見込み（論文は $\beta/(\beta+2)$）．対数損失から $\Pr(\text{脱落})\le R(\pi)/\log(k+1)$ も言える．
  - cut の例の「cut-free なら $2^d$ 回複製」は，使っている sequent 計算では成り立たない（$\to L$ を先に使う
    cut-free の短い証明がある）．後ろ向きの系に固定すれば正しい．
  - 最小模型（`theory-simple.md` §7.2）では，PAC 論法を軌跡単位の 0-1 損失に直接使うと閾値が $L_r$ によらなく
    なり，証明書の指数比が消える．分離の根拠としては予算（最短証明長）の方が頑健．
  - ERM の分母は $\pi$ によらないので，分母の集中の議論は不要．
  - 数値実験（乱数で 20 万例）で $X\le 2\mathrm{TV}$，$X\le\sqrt{2\mathrm{KL}}$，脱落 $\le$ 交差エントロピー$/\log(k+1)$ に
    反例がないことを確認した．
- Mathlib（v4.35.0）の調査: `klDiv`（連鎖律，データ処理不等式）と `tvDist`（値域 $[0,2]$）はあるが，Pinsker の
  不等式，McDiarmid，Rademacher 複雑度はない．`../../lean-stat/lean-rademacher`（FoML）に対称化と Dudley の積分が
  あるが Lean v4.27 用．
- RIKYU: `./script/rikyu.sh status` で接続を確認した．実行中のジョブと tmux セッションはない．課金ジョブは
  投入していない．
- `PLAN.md` §6 に残っていた課題 ID を伏せた（`PLAN.md` は公開スナップショットに含まれるため．値は
  `00note/rikyu.md` にある）．

### 次にやること

- `PLAN.md` §II-7 の 7 点の確認を得てから，N1（`Hier/Setting/*` の定義と文のスケルトン）に着手する．

## 2026-11-20（第 II 部: N1〜N6 の大半と内部向けスライド）

- 計画（`PLAN.md` 第 II 部）が承認された．NeurIPS 2026 の decision（`rebuttal/neurips2026decision.pdf`）を読み，
  `PLAN.md` §II-8 に各指摘への対応を書いた．未出版なので主結果と仮定を変えてよい，という前提で，分離の本体を
  下界つきの 2 定理（予算の分離，標本数の分離）に作り直す方針にした．
- **N1**: `Hier/Setting/{Decision,GoalSystem,Context}` の定義と，7 つの定理モジュールの文のスケルトン（`sorry` 64 個）を
  親が書いた．RIKYU 上で一度でビルドが通った．
- **N2〜N6（大半）完了**: `LeanStatProve/Hier/`（13 モジュール）と `ToMathlib/Pinsker`．Lean 5,647 行，定理・補題 163 個，
  定義 64 個，blueprint ノード 225 個．`sorry` なし．主要 42 定理の `#print axioms` は標準 3 公理のみ
  （RIKYU 上の `lake build` 全体と合わせて確認）．blueprint の TeX 抽出も成功．内容は `SUMMARY.md` 第 II 部．
  - 文を変えた定理はない（すべてスケルトンの文のまま証明できた）．
  - ローカルのサブエージェント 10 本: `Pinsker`，`TopK`，`Success`，`BudgetSeparation`，`ContextSeparation`，
    `MinimalModel`，`Setting/Certificate` + `Unfold`，`Learning`，`SampleCount` の残り 2 個．
  - RIKYU の生成 AI（ワーカー）: `SampleCount` と `SearchComplete` の 11 補題のうち 9 個を受理
    （`kimi-k3.1-pro` 8，`deepseek-v4.1-flash` 1，全 34 試行）．`threshold_ratio` と `threshold_ratio_cut` は
    受理に至らず，ローカルで証明した．
- 原稿への指摘は `ToDraft.md` 第 II 部（E: 不備 4 件，F: 仮定 5 件，G: 改良 5 件，H: 分離の作り直し 3 件，I: 細部 8 件）．
- **内部向けの日本語スライド**: `slide/hier-ja-internal.html`（28 枚）．経緯（decision の 4 点），投稿版の検証，改良，
  「分離」の正体，作り直した 2 つの分離，改訂の提案．PDF は `./slide/export-pdf.sh hier`．
- RIKYU の費用: ビルドセッション 約 150 円，ワーカー 約 108 円．累計 約 1,223 円．

### 見つかった問題・メモ

- ワーカーは実数べき（`Real.rpow`）と `max` が絡む比の不等式 2 個を落とした（`kimi-k3.1-pro` 7 試行，
  `deepseek-v4.1-flash` 8 試行）．こういう補題は，補助補題に切ってからローカルで証明する方が速い．
- この Mathlib での名前の変更（追加分）: `if_pos` / `if_neg` → `ite_eq_left` / `ite_eq_right`，`push_neg` → `push Not`，
  `lintegral_finset_sum` → `lintegral_finsetSum`，`measureReal_inter_add_diff` → `measureReal_inter_add_sdiff`．
- `rikyu.sh push` と `worker start` は，別の `lsp-*` ジョブ（ビルドセッション）が動いていると止まる．並行させるには
  `--force` が要る．
- 証明ステップの docstring にコードスパン（`^`，`_` を含む）が残っている．blueprint の PDF を作る前に
  `script/fix_blueprint_tex.py` で確認する．行長の警告（100 文字超）が定義・文の LaTeX に数行ある．

### 次にやること

- N7: blueprint の web / PDF の生成，Comparator（Challenge に `Hier/Setting/*` を追加），`README.public.md`．
  公開は方針が決まるまで行わない．
- 形式化の残り: graph 予測つきの標本数の分離，完全一致より広い flat のクラス（置換について同変な学習者）への下界，
  一般の分布，Doob 変換，幾何的なクラスの学習率，`theory.md` Thm 8–9・Prop 7．
- 原稿の改訂案（`ToDraft.md` 第 II 部の末尾）について，共著者と方針を決める．

## 2026-11-20（第 II 部: 残りの形式化と Comparator）

- 質問「階層型は flat に対して分離しないのか」への整理を `ToDraft.md` 第 II 部に書いた: 表現力の意味では分離しない
  （flat は内部で階層型を模倣できる）が，インタフェース（再利用）と帰納バイアス（文脈からの切り離し）で分かれる．
  否定されたのは閾値の比という根拠だけ．
- **残りの形式化**（サブエージェント 6 本，すべて `sorry` なし・標準 3 公理）:
  - `Hier/EquivariantLowerBound`: 状態の置換について同変な flat 学習者への下界（`equivariant_lower_bound`）．
    同変性から「未見の状態でのリストは状態に依らない」が従い，均等な規則表を固定しても $\mathrm{SP}\le N/n^m+B/K$．
  - `Hier/GraphPrice`: graph 予測の価格つきの分離（`graph_priced_separation`）．
  - `Hier/ContextGeneral`: 一般のブロック分布（衝突確率，2 次の Rényi エントロピー）．
  - `Hier/LowerBound`: 独立なゲートの下界（等号の達成つき），matching，模倣（`theory.md` Thm 8–9，Prop 7）．
  - `Hier/LearningCover`: 有限被覆からの一様偏差，Lipschitz クラスの被覆，明示的な学習率（単一スケール）．
  - `Hier/Doob`: Doob 変換（`prop:doob-conditional-sampling`）と，核が残り地平に依存する具体例．
- 第 II 部の規模: 24 モジュール，Lean 9,426 行，定理・補題 302 個，定義 87 個，blueprint ノード 387 個．
  追加分の主要 29 定理も `#print axioms` は標準 3 公理のみ．RIKYU 上の `lake build` 全体が通った．
- **Comparator**: 67 定理（第 I 部 28，第 II 部 39）が合格（sandbox なし）．生成スクリプトを第 II 部の名前空間と
  定義モジュールに対応させた．`comparator/README.md` を更新．`home_page/comparator.html` は更新していない
  （第 II 部は未出版）．
- 内部向けスライド `slide/hier-ja-internal.html` を 30 枚に更新した（「階層型は flat と分かれないのか」
  「下界はどこまで広げられたか」を追加，対応表と残りの一覧を更新）．
- RIKYU の費用: ビルドセッション 約 191 円．累計 約 1,414 円．

### 見つかった問題・メモ

- 仕様を文章で渡してサブエージェントに文と証明の両方を書かせる方式でも，文の変更は「不要な仮定を落とす」
  「必要な仮定（$L\ge 0$ など）を足す」の範囲に収まった．変更点は各エージェントの報告を `ToDraft.md` の I に反映した．
- 結論が `fail ≤ δ` だけの定理は，Comparator の Solution 側で `apply T <;> assumption` が暗黙の引数を取り違える．
  生成スクリプトに，束縛変数を名前で渡す形を追加した．

### 次にやること

- blueprint の web / PDF の生成（証明ステップの docstring に残るコードスパンの確認を含む）．
- 形式化の残り: 連鎖による率 $N^{-1/d}$，潜在 graph の EM，確率的な教師の下での標本数の分離．
- 原稿の改訂方針（`ToDraft.md` 第 II 部の末尾，スライド 28 枚目）を共著者と決める．公開はその後．

## 2026-11-20（4 回目）: lean-rademacher の利用，連鎖の率，原稿の改訂版，実験の計画

### やったこと

- **lean-rademacher（FoML）は連鎖の実装に使える．** Dudley の entropy 積分（経験 Rademacher 複雑度），対称化と McDiarmid に
  よる一様偏差の高確率上界，ERM の超過リスクが揃っている．足りなかったのは版（Lean v4.32.0）と，多項式 entropy の
  積分評価だけだった．
- **FoML を v4.35.0 に移植した．** ローカル clone（`../../statml/lean-rademacher`）の最新の `origin/main`（`db9f187`）から
  ブランチ `v4.35.0` を切り，作業ツリーを `deps/lean-rademacher` に置いた（元の clone の `ss` には触れていない）．
  全 69 ファイルがエラーなし・警告なしでビルドでき，FoML 単体でのビルドも成功．コミット `91fa9bc`（41 ファイル，
  +297/−246）．**push はしていない．** 文が変わったのは `PMF.uniformOfFintype` の廃止に伴う 1 か所（`ToDraft.md` J4）．
- **連鎖の率を証明した**（`Hier/LearningChaining`，845 行，定理 11 個，サブエージェント）．主定理は
  `erm_excess_risk_le_chaining`: あらゆるスケールで sup ノルムの被覆が $\exp((A/x)^d)$ 個以下（$d>2$）なら，
  一様偏差は $(16+\frac{96}{d-2})AN^{-1/d}+O(1/\sqrt N)$ 以下．仮説クラスに位相は要らない．`sorry` なし，標準 3 公理．
- 全体ビルド（9,133 ジョブ）成功．blueprint の TeX 抽出も成功．Comparator は 69 定理（第 II 部 41）で合格．
- **`lakefile.toml` に FoML を追加した（開発用のパス依存）．** `script/rikyu.sh` の `push` と `session` の同期が `deps/` を
  扱うようにした．公開と CI には，ブランチを GitHub に push して git 依存に切り替える必要がある（`README.md`「FoML」）．
- **原稿の改訂版**を原稿リポジトリの `06separation/` に作成した（`main-separation.tex`，28 ページ，本文 9 ページ，
  未定義参照なし）．主結果を 2 つの下界つきの分離にし，旧主定理は命題に格下げした．変更の一覧と著者の判断が要る点は
  `06separation/README.md`，`ToDraft.md` との対応は `ToDraft.md`「原稿への反映」．原稿リポジトリではコミットしていない．
- **実験の計画**を `06separation/experiments.md` に書いた（7 実験，最悪費用の合計 約 4,850 円，未実行）．中核は
  「現実の flat 学習者は同変な学習者とブロック局所の学習者のどちらに近いか」（合成データと実コーパスの両方）．
- パス依存を含むコミット（`316aac6`）から新しいジョブが起動でき，全体ビルドが通ることを別のセッションで確認した．
- RIKYU の費用: ビルドセッション 約 277 円と確認用のセッション 約 48 円．累計 約 1,739 円．

### 見つかった問題・メモ

- Lipschitz クラスの格子被覆には対数因子があり，連鎖の定理から得られるのは $d>\max\{d_0,2\}$ での $N^{-1/d}$ まで
  （`ToDraft.md` J3）．原稿の付録にその旨を書いた．
- パス依存のままだと，`git archive HEAD` だけを送る `push` ではジョブが起動できない（`lake` が依存を解決できない）．
  `push` が `deps/` を作業ツリーから送るようにして対処した．
- Lean の `simp`・`rw` が半可約な型の別名（FoML の `Signs` など）を透過しなくなっている（移植で約 9 か所）．
- 原稿の付録の Lean の例 2 本は v4.35.0 でコンパイルを確認した．

### 次にやること

- FoML のブランチ `v4.35.0` を GitHub に push するかどうか（利用者の判断）．push 後に git 依存へ切り替える．
- 実験の実行（`06separation/experiments.md` の段階 A から）．置き場と `05brushup` のデータの利用は利用者に確認する．
- 改訂版の内容の確認（共著者）．題名，主張の重心，投稿先に合わせた checklist．
- blueprint の web / PDF の生成．内部向けスライドに改訂版と実験計画を反映するかどうか．

## 2026-11-20（5 回目）: FoML の push と git 依存，原稿のコミット，実験の段階 A

### やったこと

- 利用者の承認を受けて，**FoML のブランチ `v4.35.0` を GitHub に push した**（`auto-res/lean-rademacher`，コミット `91fa9bc`．
  既存の `v4.32.0` と同じく版ごとのブランチ）．pull request は作っていない．
- **`lakefile.toml` を git 依存に切り替えた**（`rev = "v4.35.0"`，`lake-manifest.json` はコミットを固定）．新しいジョブで
  GitHub からの取得，全体ビルド（9,133 ジョブ），`Challenge`・`Solution` のビルド（9,136 ジョブ）を確認した
  （ビルドセッション 373255，387 秒，約 33 円）．Comparator 自体は再実行していない（FoML のコミットは同じ）．
- 不要になった作業ツリー `deps/lean-rademacher` を削除した（ブランチは clone と GitHub に残る）．`script/rikyu.sh` の `deps/` の
  扱いは，FoML を同時に編集するときの一時的な設定として残した（`README.md`「FoML」）．
- **原稿リポジトリ**: `06separation/` と `main-separation.tex` をコミットして push した（`f7a2504`．`05brushup` の未追跡ファイルは
  含めていない）．
- **実験の段階 A（S0，理論曲線の再現）** をローカルで実行した（コードは原稿リポジトリの `06separation/exp/`，未コミット）．
  - 規則表の族: 完全一致の flat 学習者とブロック局所の学習者のシミュレーションは，成功確率の厳密式と誤差の範囲で一致
    （3,176 点．保守的な標準誤差で最大 1.8σ）．定理の上界（flat の成功 $\le N/n^m+B/K$，ブロック局所の失敗
    $\le m(1-1/n)^{Nm}$）の違反は無い．
  - 成功率 0.9 に要る定理数: flat は下界 $(0.9-B/K)n^m$ の 2.7〜4.2 倍，ブロック局所は十分条件 $\frac nm\log\frac m{0.1}$ の
    0.6〜0.9 倍（$n=16$，$m=4$ で 146,000 対 13）．
  - Zipf 分布: 定理の下界 $(1-\delta-B/K)e^{mH_2}$ は成り立つが，指数が大きいと実際の必要数はそれよりずっと多い
    （まれな定理が支配する）．ブロック局所の必要数は分布によらず 12〜37．
  - 最小模型: 無矛盾な学習者が実際に要る証明書の数は長さ $\ell$ によらず約 37．軌道単位の証明書は 76，決定ごとの
    union bound による証明書は $76\ell$（$\ell=64$ で 4,865）．
- **段階 B（S1，学習者の比較）** を RIKYU で実行した（コードとラッパ `06separation/exp/rikyu.sh` は `05brushup` のものとは別で，
  リモートは `sep/` 以下，ジョブ名は `sp-sep-*`．スモーク 約 4 円，本実行 3,170 秒・約 265 円）．
  $n\in\{8,16\}$，$m\le5$，種 3 個，2,688 点．成功率 0.9 に要る定理数 $N_{0.9}$ の $m$ への依存を「文脈指数」
  $\alpha$（下界どおりなら 1，文脈によらなければ 0）で測った．
  - 完全一致の表と「状態ごとに 1 個の埋め込み」: $\alpha=0.94$〜$1.01$．下界どおり（$n=8$，$m=5$ で約 68,000 定理）．
  - 全状態を入力にする MLP と Transformer: $\alpha\approx-0.1$．$N_{0.9}$ はブロック局所の学習者と同じ（7〜51 定理）．
  - 注目位置を印で与える Transformer: $\alpha\approx0$ で，ブロック局所の 4〜6 倍．
  - **計画の反証条件に当たった**: この族では現実的な flat 学習者とブロック局所の学習者に標本数の差が無い．
    Thm 6 の下界は「状態を不透明なトークンとして扱う学習者」についての主張に限られる．

- **段階 C（R1，実コーパス）** を RIKYU で実行した（CPU のみ，23 秒，約 2 円 × 2 回．`05brushup` のステップ表を読み取りで使用）．
  Mathlib（107,715 定理）と Navier–Stokes（28,679 定理）で，同じ暗記型の検索を 4 つの状態表現に使った．
  - ゴールが 2 個以上ある状態は 0.33%（Mathlib），0.07%（Navier–Stokes）．記録された状態はもともと 1 ゴールで，
    「証明状態の全体」と「注目ゴール」は同じだった．
  - テスト状態が訓練に現れる割合は，表示どおりで 0.7%，正規化（無関係な仮定の削除と名前の付け替え）で 8.8%，
    結論だけで 22.2%（Mathlib，訓練 102,715 定理）．次のタクティクの top-1 は 3.5% → 5.7%．
  - **これも計画の反証条件に部分的に当たる**: 暗記型の学習者は表現をどう選んでも実コーパスの大半を覆えない．
- ここまでの実験費用は約 273 円（S1 269 円，R1 4 円）．

### 見つかった問題・メモ

- Lake は git 依存のうち import される閉包だけをビルドする（FoML は 69 ファイル中 25）．
- S1 の結果は，改訂版の標本数の分離（Thm 6・7）の読み方を変える．同変性の仮定は本質的で，ニューラルな flat 証明器には
  下界が及ばない（原稿の §6「Why equivariance, and what escapes the bound」の記述を実験が裏づけ，かつ強める）．
  `ToDraft.md` K に記録した．

### 次にやること

- S1・R1 の結果を受けた相談: 標本数の分離の書き方（`ToDraft.md` K），段階 D（隠れた分解 S2，cut の族 B1）の進め方．
- 実験コードを原稿リポジトリにコミットするかどうか（利用者の指示は「原稿に関するファイルのみ」）．

## 2026-11-21: 実験の原稿への反映（第 2 版），段階 D（S2・B1）

### やったこと

- 利用者の判断を受けた: (1) 標本数の分離は，多項式同士の分離であっても主要な学びとして位置づける．(2) 段階 D は推奨どおり
  （S2 は「flat なネットワークが分解を自力で学習できるか」に絞り，B1 はそのまま）．(3) 実験コードもコミットする．
- **原稿リポジトリ**: 実験コードをコミットした（`86087e8`）．`ToDraft.md` K を改訂版に反映した（`9179066`，`cc6a278`．push 済み）．
  題名の副題，abstract，§1，§6，新しい §7 “Experiments”，§8，Limitations，付録（実験の詳細，議論）を書き換え，図は
  `06separation/figs/` に置いた．37 ページ，本文は約 12.3 ページ．対応は `ToDraft.md`「K の原稿への反映」．
- **S2（隠れた分解）** を RIKYU で実行した（ジョブ 376350，1 GPU，4,140 秒，約 345 円）．型を $q$ 進 $c$ 桁の符号語にし，
  位置の置換と位置ごとの換字からなる鍵で隠す．16,208 点，ニューラルの学習 1,458 回（訓練精度はすべて 1.00）．
  - 階層側（Thm 8 の学習者）は鍵を 1〜8 個の文で特定し，必要標本数は $m$ とともに減る（$m^{-0.7}$〜$m^{-0.9}$）．
    Thm 8 の十分条件はこのクラスでは 2 桁ゆるい．
  - flat なネットワークは $n^m$ には従わない（最大 2,337 対 下界 $9\times10^8$）．しかし階層側にも追いつかず，
    差は $m$ の多項式で開く: MLP は $m^{1.5}$〜$m^{1.7}$（$m=5$ で 44〜73 倍），Transformer は 2〜22 倍．
  - 分解を教師信号にすると Transformer の必要数は最大で約半分．
- **B1（cut の族と LLM 証明器）** を RIKYU で実行した（ジョブ 376360，4,218 秒，約 352 円，スモーク 約 3 円）．
  **制限時間（70 分）で打ち切られ，計画 864 試行のうち 507 試行**（API の応答が見積もりより遅かった）．
  再利用なしで検証できた証明はすべて $2^d(\ell+1)-1$ 手．出力 4,096 トークンで，flat の証明が 256 手以上の例は
  再利用なし 0/21，再利用あり 8/22．失敗はほぼすべて出力上限での打ち切り（再利用ありも）．
- 実験費用の累計は約 973 円（計画の最悪値 4,850 円）．RIKYU に `sp-sep-*` のジョブは残っていない．

### 見つかった問題・メモ

- B1 の所要時間の見積もりが外れた（1 回 10〜30 秒と見たが，推論つきのモデルは 40〜50 秒）．試行は追記式で，再投入すれば
  続きから取れる．B1 の最悪費用を 400 円と伝えてあったので，超える再投入はしていない（実績 355 円）．
- S2 のネットワークの閾値は 2 の冪の格子の補間で，種は 2〜3 個．個々の値には 2 割程度のばらつきがある．
- 原稿リポジトリは `*.pdf` を無視する設定なので，図は `git add -f` で追加した（`pics/TP-as-MDP.pdf` と同じ扱い）．
- `ToDraft.md` 第 I 部（A〜D）は，どの原稿にも反映していない（底本は `03icml2026camera`）．

### 次にやること

- 利用者の判断: 本文の長さ（約 12.3 ページ）の調整，2 番目のコーパスの引用，B1 の残りの試行を取るか，
  多項式の分離を定理にするか（先頭の $c$ 個のゴールを見る学習者についての中間の定理），第 I 部の書き戻し先．
- 未実行の実験: R2（再利用の量），L1（対数損失の上界のゆるさ），R1 の最近傍検索版．

## 2026-11-21（2 回目）: 多項式の分離の定理（表現の階層），B1 の完了

### やったこと

- 利用者の回答を受けた: (1) 投稿先は内容が固まってから決めるので，ページ数は今は気にしない．(2) B1 は残りを取る．
  (3) 多項式の分離の定理化を進める．(4) 第 I 部の書き戻しは当座は不要．
- **表現の階層を形式化した**（`Hier/Setting/Representation` 95 行・定義 7 個，`Hier/RepresentationSeparation` 1,069 行・42 定理）．
  - 設定: 状態の表現 $\varphi$ の上の学習者（訓練の組と問い合わせを $\varphi$ を通してだけ見る．$\varphi$ の値について同変）．
  - `rep_equivariant_lower_bound`: $\mathrm{SP}\le\Pr(\text{初期状態の表現が訓練に現れる})+B/K$．Thm 6(ii) の一般化．
  - `window_separation`（`thm:window`）: 先頭 $c$ 個のゴールの窓では $(1-\delta-B/K)\,n^c\le N(m-c+1)$ が必要，
    位置つきの窓では $(1-\delta-B/K)\,n^c\le N$ が必要，暗記型学習者は $N\ge n^c\log(m/\delta)$ で足りる．
  - `position_sharing_separation`（`cor:position-sharing`）: $c=1$ で，位置をまたいで共有しない学習者は $n$ 個程度，
    共有する学習者は $\frac nm\log\frac m\delta$ 個．$m$ 倍（対数を除く）の分離．
  - `posWindow_one_mem_success`: （位置，注目ブロック）の暗記型学習者の成功確率はちょうど $(1-(1-1/n)^N)^m$．
  - 暗記型学習者 `memLearner` は同変でリスト長 $\le1$（`memLearner_isEquivariant`，`memLearner_card_le_one`）．
    成功 ⇔ 全状態の表現が訓練に現れる（`repLearnerSucc_memLearner_iff`）．$c=1$ はブロック局所，$c\ge m$ は flat と一致．
- 検査は RIKYU のビルドセッション（376671，741 秒，約 62 円）．定理モジュールは 1 回目の検査でエラーなし（非推奨名と未使用の
  simp 引数の警告 21 件を直した）．全体ビルド成功，主要 16 定理の公理は標準 3 つ，**Comparator は 74 定理（第 II 部 46）で合格**
  （FoML を git 依存にした後の再実行を兼ねる），blueprint の TeX 抽出も成功．証明はサブエージェントを使わず親が書いた（1 ファイル）．
- **B1 を完了させた**（原稿リポジトリ．ジョブ 376652，2,183 秒，約 182 円）．1 回目の `attempts.jsonl` を引き継ぎ，全体 6 並列で
  残り 357 試行を取って 864 試行がそろった．4,096 トークンで flat の証明が 256 手以上の例は，再利用なし 0/54，再利用あり 18/54．
- **原稿の第 3 版**（原稿リポジトリ `fd348bf`，40 ページ）: §6.4 “Between the two representations”（Theorem 10，Corollary 1），
  付録 G.5（一般の下界，証明，厳密式），§7 の S2 に Cor 1 の学習者との比較（図に一点鎖線），abstract・§1・§8・Limitations・
  付録 L を更新，B1 を 864 試行の数値に差し替え．定理番号は変えていない．対応は `ToDraft.md` L．
- S2 の読み直し: Transformer の $N_{0.9}$ は，「注目ブロックを読むが位置ごとに別々に暗記する学習者」の厳密な閾値
  $\log(1-0.9^{1/m})/\log(1-1/n)$ の 0.5〜3.0 倍に収まる（MLP は 2.7〜10 倍）．階層側が得をする $m$ 倍は Cor 1 の分離に当たる．
- 費用: 実験の累計は約 1,155 円（B1 は合計 約 537 円），Lean 側の累計は約 1,834 円．RIKYU にジョブは残っていない．

### 見つかった問題・メモ

- B1 の残りの所要時間を 30 分・最悪 150 円と伝えていたが，実測の遅延から計算すると全体 6 並列でも 36 分かかるので，
  制限 45 分・最悪 225 円で投入した（実績 182 円）．伝えた見積もりを 32 円超えた．投入前にその旨を伝えたが，承認は待っていない．
- 新しい定理を §6.1 の直後に置くと既存の定理番号（Thm 8 = graph の価格，Thm 9 = 一般の分布）がずれるので，§6 の末尾に置いた．
- 窓の上下界は $2\le c<m$ で $(m-c+1)\log\frac m\delta$ の開きがある（$n$ の次数は一致）．上界は同じ位置の窓しか数えていない．
- Theorem 10 は「表現の値を不透明に扱う学習者」への下界で，S2 のネットワークがそのクラスに入るという主張ではない．
  S2 との対応は「測った閾値が Cor 1 の学習者の厳密な閾値に近い」という観察である．

### 次にやること

- 2 番目のコーパス（Navier–Stokes）の引用（`body.tex` の TODO）．
- 窓の上界の改良（互いに素な $\lfloor m/c\rfloor$ 個の窓を数える）は，必要になれば．
- 未実行の実験: R2，L1，R1 の最近傍検索版．blueprint の web / PDF 生成．

## 2026-11-21（3 回目）: 原稿第 3 版の報告スライド（日本語）

### やったこと

- `slide/separation-ja.html` を作った（42 枚，日本語）．改訂した原稿（原稿リポジトリ `fd348bf`，`06separation`，第 3 版）の
  内容に相当する報告用のスライドで，構成は原稿の節の順（問いと結論 → 設定と成功保証 → 上界の比較 → 予算の分離 →
  標本数の分離 → 実験 → 考察・限界・形式化・まとめ）．記法と定理番号は原稿のもの．発表者ノートに正確な条件，付録の数値，
  Lean の定理名を書いた．既存のデッキと同じ `deck.css` / `deck.js` / 同梱の KaTeX を使う．
- 原稿の図 1（S1），図 2（S2），図 8（B1）を `slide/img/sep-*.svg` に変換して載せた．紙面用の図は文字が小さいので，
  スライドでは図の下の英語の凡例を切り落としてプロット部分を大きく見せ，凡例を HTML で日本語にした．
- `./slide/export-pdf.sh sep` を追加（→ `slide/separation-slides-ja.pdf`，git では追跡しない）．`slide/README.md` を更新．
- 確認: headless Chrome で全スライドを描画し，はみ出しなし，KaTeX のエラー 0 件．PDF は 42 ページ．

### 見つかった問題・メモ

- 査読の内容には触れていないが，未出版の原稿の内容なので公開の対象外（`slide/` は `.publishignore` に入っている）．
- S2 と Cor 1 の対応は，スライドでも「実測値が近いという観察」と明記した（ネットワークがクラスに属するという主張ではない）．
- 原稿の文や数値が変わったら，対応するスライドと発表者ノートも直す．図を作り直したら `pdftocairo -svg` で変換し直す．

## 2026-11-22: 宛先違いの依頼の取り消し

### やったこと

- 別のスレッド宛ての依頼（ホームページ冒頭への案内の追記，Comparator の手順の見直し）が届き，着手したあとで取り消された．
  ホームページの案内（`72a5d41`）は revert した（`c7adb8f`）．Comparator のスクリプト・設定・文書は変更していない
  （試した変更はコミットせずに破棄）．Comparator の現状は 2026-11-21 の 74 定理合格のまま．
- RIKYU の費用: ビルドセッション 381704（745 秒，約 63 円）．Lean 側の累計は約 1,897 円．RIKYU にジョブは残っていない．

### 見つかった問題・メモ

- 途中までの調査で分かったこと（採用はしていない）: Lean v4.35 以降には `lake comparator` が同梱されていて，
  別途ビルドした comparator と lean4export は要らない．試しに 74 定理を検査したところ，Lean の通常カーネル，nanoda，
  lean4lean，con-leche，con-ron は受理した．`leanchecker-paranoid` は RIKYU の計算ノード（aarch64，ページサイズ 64K）では
  `--help` でも異常終了するので，そこでは使えない（証明の拒否ではない）．計算ノードに `bwrap` は無い．

## 2026-12-04: blueprint の PDF ビルドの修正と GitHub Pages への公開

### やったこと

- `thm:search-cost` の証明ステップの docstring にあった `` `∑_{a ∈ K x} k ^ t ≤ k * k ^ t` `` が PDF 版の
  ビルドを止めていた（コードスパン内の裸の `_` と `^`）．インライン数式 `$\sum_{a \in K(x)} k^t \le k \cdot k^t$` に
  書き換えた．あわせてグリフが欠けていた 2 か所（`p * γ`，`a ∈ K x`）も数式にした（`ba1a8af`）．
  `./script/generate.sh` は PDF・checkdecls まで通り，Missing character の警告は 0 件．
- `./script/publish-page.sh` で `gh-pages` を初めて push し，https://shosonoda.github.io/lean-stat-prove/ に公開した
  （トップ・`blueprint/`・`blueprint.pdf`・`comparator.html` はすべて 200）．

### 見つかった問題・メモ

- 初回の push で起動した Deploy pages は，`deploy-pages` が `github-pages` アーティファクトを見つけられずに失敗した
  （登録待ちの競合と思われる）．失敗したジョブだけを再実行すると，同じ run にアーティファクトが 2 つできて再び失敗する．
  `gh workflow run pages.yml -R shosonoda/lean-stat-prove --ref gh-pages` で新しい run を起動すれば成功する．
- PDF 版には，blueprint に載っていない補題（`lem:pinsker-fin`，`lem:hoeffding-average` など）を指す未解決の参照が
  17 件残っている（警告のみで，PDF には表示されない）．
- 公開コードリポジトリ（`publish-code.sh`）には今回の docstring 修正をまだ反映していない．
