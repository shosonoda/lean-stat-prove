# SUMMARY — 形式化の現状（2026-11-19）

対象: *Why Agentic Theorem Prover Works: A Statistical Provability Theory of Mathematical Reasoning
Models*（arXiv:2602.10538），camera-ready 版 `03icml2026camera/{body,appendix}.tex`（commit `002ac7d`）．

## 状態

- 論文のラベル付き主張はすべて Lean 4 で証明済み．`sorry` なし，独自公理なし．
- 論文を超える拡張（M6）も証明済み: 一般の参照値でのリグレット解析，決定的設定での強化
  （ノイズ項なしの回帰，マージン条件の自動成立，厳密最適性），rollout 方策 $Q^\mu_t\in[0,1]$ への一般化．
  下の「論文を超える結果」を参照．
- 主定理 `main_theorem`・系 `conditional_bound` を含む全定理の `#print axioms` は
  `propext, Classical.choice, Quot.sound` のみ（RIKYU 計算ノード上の `lake build` で確認）．
- Comparator: 28 定理（論文の 18，論文を超える 10）が合格（`Your solution is okay!`，commit `5072ae6`）．
  ただし計算ノードに `landrun` が無いため sandbox なし（fake-landrun）での実行．
- blueprint: 依存グラフつき HTML（`blueprint/web/`）と PDF（`blueprint/print/print.pdf`）を生成済み．
- 規模: Lean 4,967 行・24 モジュール，blueprint ノード 164 個．Lean v4.35.0 / Mathlib v4.35.0．
- 未了: `README.public.md` の更新，公開（承認後）．

## 主定理（`LeanStatProve/Main.lean`，`thm:main`）が成り立つ仮定

`VerifierSystem.main_theorem` の仮定を，論文の Assumption 1 と対応させて列挙する．

| 対象 | Lean の仮定 | 論文での位置 |
|---|---|---|
| 検証器 $(\mathcal X,\mathcal A,F,\mathsf G)$ | $\mathcal X,\mathcal A$ は擬距離空間かつ可測空間，$\mathcal X\times\mathcal A$ の開集合は可測，$F$ 可測，$\mathsf G$ 可測，$\{\mathrm{Prov}_B\}$ 可測 | 暗黙（可測性は書かれていない） |
| 初期分布 | $q_0$ は $\mathcal X$ 上の確率測度 | Sec. 2 |
| 目標関数 | $Q_t^*$ は $\mathcal C_t$ 上 $L_{Q,t}$-Lipschitz（値 $[0,1]$ は自動） | Ass. 1 (2) |
| 仮説クラス | 各 $h\in\mathcal H_t$ は $\mathcal C_t$ 上 $L_{H,t}$-Lipschitz で値は $[0,1]$ | Ass. 1 (2) |
| 探索分布 | $q_t$ は確率測度，$q_t(\mathcal C_t^c)=0$，$q_t(B(z,r))\ge c_t r^{d_t}$（$z\in\mathcal C_t$，$0<r\le r_{0,t}$），$c_t,d_t,r_{0,t}>0$ | Ass. 1 (3)（$r_0$ は「十分小さい $r$」の明示化） |
| ラベル | Markov 核 $K_t$: 各 $z\in\mathcal C_t$ で $m_t$ 個のラベルが独立・a.s. $[0,1]$ 値・平均 $Q_t^*(z)$ | Ass. 1 (4) |
| サンプル | $D_t\sim(q_t\otimes K_t)^{\otimes N_t}$，$N_t,m_t\ge 1$．深さ間の独立性は不要 | Ass. 1 (3)(4) |
| サンプルサイズ | $\eta_t\le 2r_{0,t}$（被覆半径が質量下界の適用範囲に入る） | 論文にない（必要） |
| 信頼度・許容誤差 | $\delta_t\in(0,1)$，$\xi_t\ge 0$ | Thm 1，remark |
| 推定量 | $\widehat Q_t\in\mathcal H_t$ は $\xi_t$-近似 minimax 回帰（$\xi_t=0$ が論文） | Ass. 1 (5) |
| 方策 | $\hat\pi_t$ 可測．relevant state 上で $\hat\pi_t(x)$ は $\mathcal C_t$ 上の $\widehat Q_t$ の貪欲行動，かつ候補保持（$\mathcal C_t$ 内に Bellman 最適行動がある） | Ass. 1 (1) |
| マージン（後半のみ） | $O_s^{\hat\pi}(\Delta_t\le u)\le C_\Delta u^\beta$（$s=1..B$，$u\ge 0$），$C_\Delta,\beta\ge 0$ | Thm 1 |

結論: 確率 $1-\sum_t\delta_t$ 以上で（正確には，悪い事象の外測度が $\sum_t\delta_t$ 以下で，その外では上の条件をみたす
**すべての** $\widehat Q$，$\hat\pi$ について）

$$\mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)-2\sum_{s=1}^B\mathbb P_{q_0}^{\hat\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1},$$

マージン条件の下では $\mathrm{SP}_B^{\hat\pi}(q_0)\ge\mathrm{SP}_B^*(q_0)-C_\Delta\sum_s\mathbb P(T_{\mathsf G}\ge s)(2\varepsilon_{B-s+1})^{\beta+1}$．
ここで $\varepsilon_t=\varepsilon_{\mathrm{app},t}+4(L_{H,t}+L_{Q,t})c_t^{-1/d_t}(\log(4N_t/\delta_t)/N_t)^{1/d_t}+2\sqrt{\log(4N_t/\delta_t)/(2m_t)}+\xi_t$．

**不要だった仮定**: $\mathcal C_t$ のコンパクト性（貪欲 argmax の存在証明にのみ使う），$\mathsf G$ の吸収性，
$\mathcal X,\mathcal A$ のコンパクト性，深さ間のサンプルの独立性．

## 論文との差分

詳細と状態は `ToDraft.md`．要点:

| 論文 | Lean | 理由 |
|---|---|---|
| $V_B^*:=\sup_\pi V_B^\pi$ | $V_B^*:=\mathbf 1[\mathrm{Prov}_B]$．$\sup$ との一致は定理（`vstar_eq_iSup_vpi`，$\mathcal A\ne\emptyset$） | 空族の上限・方策クラスの曖昧さを避ける |
| 一般の方策 | 決定的・非定常 Markov 方策．ランダム化 Markov 方策は `vrand_le_vstar` で $V^*$ を超えないことを示す | 履歴依存・ランダム化方策の軌道測度は未形式化 |
| $C_{\mathrm{cov}}$「普遍定数」 | $C_{\mathrm{cov}}=4$ | 明示化 |
| マージン定理の定数 $2C_\Delta$ | $C_\Delta$（$2C_\Delta$ 版は `MarginBound.two_mul`） | 証明が与えるのは $C_\Delta$ |
| `prop:overflow`: $V\ge V_{\le W}-\delta_W$ | $\mathrm{SP}_{\le W}\le\mathrm{SP}\le\mathrm{SP}_{\le W}+\delta_W$ | 論文の向きは自明．逆向きを追加 |
| 打ち切り系: 吸収的失敗状態へ送る | 各 overflow 状態自身を吸収的失敗状態にする（状態空間は同じ） | 同値で，方策を持ち上げる必要がない |
| 回帰定理は $Q_t^*$ について | 一般の目標 $Q:\mathcal C\to[0,1]$ について | $Q_t^*\in\{0,1\}$ では退化するため |
| — | `exact_recovery`（`thm:exact`）: 全深さで $\varepsilon_t<1/2$ なら $\mathrm{SP}^{\hat\pi}=\mathrm{SP}^*$ | 決定的設定に固有の強化（新規） |
| $\mathcal X\times\mathcal A$ の距離は未指定 | 直積の上限距離（Lean の `Prod` の距離） | 定数は同値な距離で変わる |

## 論文を超える結果（M6）

詳細は `ToDraft.md` の C，D．

| 定理 | 内容 |
|---|---|
| `value_bound`（`thm:value-bound`） | 参照値 $W$（$\mathsf G$ 上 $W_t\le 1$，$\mathsf G$ の外で $W_0\le 0$）について $\mathrm{SP}_B^{\hat\pi}\ge\mathbb E_{q_0}[W_B]-\sum_s\mathbb P(T_{\mathsf G}\ge s)(2\varepsilon_{B-s+1}+\eta_{B-s+1})$．$W=V^*$，$\eta=0$ が `thm:app-occupancy` |
| `value_bound_margin` | 上の高速レート版（$Q^W$ のギャップに対するマージン条件） |
| `occupancy_bound_approx_retention` | $\eta_t$-最適な候補保持（Assumption 1 の後の remark） |
| `lipschitzOnWith_binary_iff` | $\{0,1\}$ 値関数の $L$-Lipschitz 性 ⇔ 2 つの等位集合が $1/L$ 以上離れている |
| `IsLabelKernel.ae_eq_of_binary`，`uniform_regression_noiseless` | 目標が $\{0,1\}$ 値ならラベルは a.s. に目標と一致し，回帰誤差からノイズ項が消える: $\varepsilon^\circ=\varepsilon_{\mathrm{app}}+4(L_H+L_Q)c^{-1/d}(\log(2N/\delta)/N)^{1/d}+\xi$，$m\ge 1$ は任意 |
| `marginCondition_qstar` | $Q_t^*$ のギャップは $\ge 1$．マージン条件は任意の $\beta\ge 0$ について $C_\Delta=1$ で自動的に成立 |
| `main_theorem_exact`（`thm:main-exact`） | 主定理の仮定の下，確率 $1-\sum_t\delta_t$ 以上で $\mathrm{SP}_B^{\hat\pi}\ge\mathrm{SP}_B^*-\sum_s\mathbb P(T_{\mathsf G}\ge s)\mathbf 1[\varepsilon^\circ_{B-s+1}\ge 1/2]$．全深さで $\varepsilon^\circ_t<1/2$ なら $\mathrm{SP}_B^{\hat\pi}=\mathrm{SP}_B^*$ |
| `policy_improvement_bound`（`thm:rollout-occupancy`） | ランダム化 Markov 方策 $\mu$ について，$\mu_t(\cdot\mid x)$ が候補行動に集中していれば $\mathrm{SP}_B^{\hat\pi}\ge\mathrm{SP}_B^{\mu}-2\sum_s\mathbb P^{\hat\pi}(T_{\mathsf G}\ge s)\varepsilon_{B-s+1}$（候補保持の仮定は不要） |
| `main_theorem_rollout`（`thm:main-rollout`） | 目標を $Q^\mu_t\in[0,1]$（$\mu$ の rollout ラベル）にした主定理．結論は上と同じ下界が確率 $1-\sum_t\delta_t$ 以上で成立 |

$\mathrm{SP}_B^\mu$ はランダム化 Markov 方策の値 `Vrand` の $q_0$ 平均（`SPrand`）．軌道測度は使わず，
後ろ向き再帰 $V^\mu_0=\mathbf 1_{\mathsf G}$，$V^\mu_{t}=\max(\mathbf 1_{\mathsf G},\int V^\mu_{t-1}(F(x,a))\mu_t(da\mid x))$ で定義している．

形式化していないもの: 予算配分・スケーリング則の議論（漸近的な remark），Appendix C の表現学習の目的関数，
$M_{\le W}(K)$（測度値表現）のコンパクト性，履歴依存・ランダム化方策の軌道測度．

## モジュール

| モジュール | 行数 | 内容 | 証明の担当 |
|---|---|---|---|
| `Setting/VerifierSystem` | 164 | 検証器系，`Reach`，`Vstar`，`Qstar`，方策，軌道，`hit`，`Vpi`，`SP`，`Len`，核，`Vrand`，`Lstar`，忠実な符号化 | 親（定義） |
| `Setting/Learning` | 327 | 貪欲性，候補保持，relevant state，ギャップ，占有，マージン条件，回帰モデル，`eps`，`ass:main` | 親（定義） |
| `Setting/Truncation` | 35 | 打ち切り系，overflow 事象 | 親（定義） |
| `Setting/Extensions` | 80 | 先読みスコア $Q^W$，改善可能性，一般スコアのマージン条件，`Qrand`，`SPrand`，`epsNoiseless` | 親（定義） |
| `MDP/Bellman` | 546 | `prop:app-bellman`，方策評価，最適方策の存在，$V^*=\sup_\pi V^\pi$ | ローカル subagent |
| `MDP/Measurability` | 116 | 軌道・到達時刻・値の可測性 | RIKYU AI |
| `MDP/DetMDP` | 102 | `prop:det-mdp`，ランダム化方策との比較 | RIKYU AI |
| `MDP/Faithful` | 80 | `prop:faithful` | ローカル subagent |
| `MDP/Length` | 121 | `eq:avg-proof-length`，最短証明長の解釈 | RIKYU AI + 親 |
| `MDP/WellPosed` | 128 | `prop:app-wellposed` | RIKYU AI |
| `Regret/OneStep` | 77 | `lem:app-onestep`，ギャップ補題 | ローカル subagent |
| `Regret/Basic` | 179 | 点ごとの telescoping，積分補題 | ローカル subagent |
| `Regret/Occupancy` | 222 | `thm:app-occupancy`，`thm:exact` | ローカル subagent |
| `Regret/Margin` | 186 | `thm:app-margin` | ローカル subagent |
| `Regression/Coverage` | 186 | `lem:app-coverage` | ローカル subagent |
| `Regression/Uniform` | 359 | `thm:app-regression`，ラベル集中 | ローカル subagent |
| `Main` | 247 | `thm:main`，`cor:conditional` | ローカル subagent |
| `Truncation` | 199 | `prop:overflow` | RIKYU AI |
| `Regret/General` | 467 | 一般の参照値でのリグレット解析（`thm:value-bound` ほか） | ローカル subagent |
| `Deterministic` | 486 | 決定的設定に固有の強化（`thm:main-exact` ほか） | RIKYU AI + 親 |
| `Rollout` | 274 | rollout 方策への一般化（`thm:main-rollout` ほか） | RIKYU AI |
| `ToMathlib/Separated` | 142 | 球の質量下界 ⇒ 分離集合の濃度上界・有限 net | ローカル subagent |
| `ToMathlib/IIDCover` | 96 | i.i.d. サンプルが有限個の球すべてに当たる確率 | ローカル subagent |
| `ToMathlib/HoeffdingAverage` | 148 | $[0,1]$ 値独立変数の平均の両側 Hoeffding | ローカル subagent |

## RIKYU の利用実績

| ジョブ | 内容 | 実績 |
|---|---|---|
| スモーク（366867） | toolchain，cache，build，API，toy 補題 | 644 秒，約 54 円 |
| ワーカー（366875） | 17 補題の生成・検証・修復 | 2,564 秒，約 214 円．16 補題を受理（`kimi-k3.1-pro` 15，`deepseek-v4.1-flash` 1），全 123 試行 |
| ビルドセッション（367073） | 全体ビルド，公理チェック，Comparator，blueprint 抽出 | 1,095 秒，約 92 円 |
| ビルドセッション 2（367111） | M6 の定義・文のスケルトンの検査 | 2,200 秒，約 184 円 |
| ワーカー 2（367114） | M6 の 10 補題 | 4,192 秒，約 350 円．9 補題を受理（`kimi-k3.1-pro` 8，`deepseek-v4.1-flash` 1），全 50 試行 |
| ビルドセッション 3（367305） | M6 の全体ビルド，公理チェック，Comparator，blueprint 抽出 | 852 秒，約 71 円 |
| 合計 | | 約 965 円 |

Lean の検査 1 回はノードローカルディスク上で約 9 秒（ホームの Lustre 上では約 60 秒）．
試行の全記録は `.rikyu/runs/*/attempts.jsonl`（証明探索の統計の研究用データ）．

---

# 第 II 部 — 階層的な証明器（`04neurips2026exp`）: 形式化の現状（2026-11-21）

対象: *Exponential Sample Complexity Separation between Flat and Hierarchical Agentic Theorem Provers*
（NeurIPS 2026 投稿版，`04neurips2026exp/{body,supp-*}.tex`，commit `72e4533`）と，その改訂案．
計画と decision への対応は `PLAN.md` 第 II 部，原稿への指摘は `ToDraft.md` 第 II 部，説明スライド（内部用）は
`slide/hier-ja-internal.html`．

## 状態

- `LeanStatProve/Hier/`（26 モジュール）と `ToMathlib/Pinsker` を追加した．Lean 11,435 行，定理・補題 355 個，
  定義 94 個，blueprint ノード 447 個．
- 投稿版のラベルつきの主張のうち，成功保証（`thm:flat-neurips`，`thm:hier-neurips`），top-$k$ 補題（`lem:kl-topk`），
  十分標本数（`thm:sample-neurips`），高位の証明書と決定数の勘定（`def:app-*`，`ex:two-m`），事後分布のずれの補題を
  形式化した．学習率の定理は明示的な形に置き換えた（有限クラス，被覆，連鎖）．
- 投稿版にない結果: top-$k$ 補題の改良 3 種，探索完全性の証明，予算の分離，標本数の分離，最小模型での
  直接の PAC 上界．
- `sorry` なし．主要 93 定理の `#print axioms` は `propext, Classical.choice, Quot.sound` のみ
  （RIKYU 計算ノード上の `lake build` 全体と合わせて確認）．blueprint の TeX 抽出も成功．
- Comparator: 74 定理（第 I 部 28，第 II 部 46）が合格（`Your solution is okay!`．FoML を git 依存にした後の再実行を兼ねる）．Challenge は定義モジュール
  `LeanStatProve.Setting.*` と `LeanStatProve.Hier.Setting.*` だけを import する．計算ノードに `landrun` が無いので
  sandbox なし（fake-landrun）．一覧は `comparator/README.md`．`home_page/comparator.html` は第 II 部が未出版のため
  更新していない．
- 2 回目の作業（同日）で追加: 置換について同変な flat 学習者への下界，graph 予測の価格つきの標本数の分離，
  一般のブロック分布（衝突確率），独立なゲートの下界・matching・模倣（`theory.md` Thm 8–9，Prop 7），
  被覆による学習率（Lipschitz クラス），Doob 変換．
- 3 回目の作業（同日）で追加: 連鎖（Dudley）による率 $N^{-1/d}$（`Hier/LearningChaining`）．`lean-rademacher`（FoML）の
  Dudley の entropy 積分・対称化・McDiarmid を使う．FoML はブランチ `v4.35.0` に移植して GitHub に push した
  （`auto-res/lean-rademacher`，コミット `91fa9bc`）．`lakefile.toml` は git 依存でこのブランチを参照し，
  `lake-manifest.json` がコミットを固定する（`README.md`「FoML」）．
- 4 回目の作業（2026-11-21）で追加: 表現の階層（`Hier/Setting/Representation`，`Hier/RepresentationSeparation`）．
  状態の表現の上で同変な学習者への一般の下界，窓と位置つきの窓についての多項式の分離，暗記型学習者の上界と
  厳密な成功確率．実験 S1・S2 で見えた「多項式同士の分離」を定理にしたもの（`ToDraft.md` L）．
- 原稿への反映: 改訂版を原稿リポジトリの `06separation/` に作成した（`ToDraft.md`「原稿への反映」）．
- 未形式化: Lipschitz クラスでちょうど次元 $d_0$ の指数を出す多重スケールの被覆（証明したのは $d>\max\{d_0,2\}$），
  潜在 graph の EM が小さい事後分布のずれを達成すること，確率的な教師の下での標本数の分離，blueprint の web / PDF 生成．

## 投稿版の主張と Lean の定理

| 論文 | Lean（`LeanStatProve.Hier`） | 論文との差 |
|---|---|---|
| `lem:kl-topk` | `topk_omission_margin` | 文・定数ともそのまま．可測性と $q\ll\pi$ を仮定に明示．top-$k$ 集合は性質 `IsTopK`（任意のタイブレーク） |
| `thm:flat-neurips` | `flat_success` | 探索完全性は仮定 `fail ⊆ D.omitted`．教師核は出現測度の条件つき分布（`HasLaw`） |
| `thm:hier-neurips` | `hier_success` | 同上．被覆事象 `cover` は任意の事象 |
| `ass:search-complete` | `reachIn_of_run`，`not_reachIn_subset_omitted`，`card_searchPaths_le` | 深さ $T$ の全探索については定理．呼び出し回数 $\le\sum_{t\le T}k^t$ |
| `thm:flat-geom-neurips` ほか | `erm_excess_risk_le_finite`，`erm_excess_risk_le_finite_ratio`，`erm_imitationError_le_finite` | 有限クラス，定数 $2b\sqrt{\log(2\lvert H\rvert/\alpha)/(2N)}$．分母の集中は不要 |
| `lem:posterior-mismatch-neurips`，`lem:graph-posterior-mismatch`，`cor:observed-graph-main` | `posterior_mismatch_fin`，`graph_posterior_mismatch`，`graph_posterior_mismatch_observed` | 潜在空間は有限 |
| `thm:sample-neurips` | `flat_sufficient_samples`，`hier_sufficient_samples`，`threshold_ratio`，`threshold_ratio_cut` | 明示的な閾値と不等式．「comparable constants」は仮定 $c_fa_f^{p_f}\ge\rho\,c_\tau a_\tau^{p_\tau}$ |
| `def:app-hilevel-dag`，`def:app-unfolding` | `BlockCert`，`BlockCert.unf`，`LocallyValid` | ブロックは依存順に並べ，呼び出しは前のブロックだけ．インタフェースは単一のゴール |
| `ex:two-m`，`ex:app-hilevel-cut` | `cutCert_counts`，`cutCert_counts_seven_two` | 低位の系は後ろ向きの系 `cutSystem`．$L_{\mathrm{flat}}=2^d\ell+2^d-1$ はその最短証明長（`cut_flat_lstar`） |
| `prop:doob-conditional-sampling`，`def:doob-success-teacher` | `doob_pathProb_eq`，`doob_conditional_law`，`doobTeacher_isPMF`，`successToGo_eq_sum_rolloutProb` | 有限行動．成功軌道では変換後の確率 = 基底の確率 / $h_T(s_0)$，総和 1，失敗軌道は確率 0．$h=0$ の中間状態の扱いを補った |
| `thm:flat-geom-neurips`（幾何的なクラス） | `erm_excess_risk_le_lipschitz`，`uniform_deviation_cover`，`exists_lipschitz_cover` | 状態空間の有限 $\rho$-ネット（大きさ $M$）から明示的な上界．単一スケールなので率は $N^{-1/(d+2)}$ |
| `thm:flat-geom-neurips`（率 $N^{-1/d}$） | `erm_excess_risk_le_chaining`，`uniform_deviation_chaining`，`erm_excess_risk_le_lipschitz_chaining` | あらゆるスケール $x\in(0,b]$ で sup ノルムの被覆が $\exp((A/x)^d)$ 個以下，$d>2$，$N>(4A/b)^d$ のとき，確率 $1-\alpha$ 以上で一様偏差 $\le(16+\frac{96}{d-2})AN^{-1/d}+(12b\sqrt{\log2}+3b\sqrt{2\log(2/\alpha)})/\sqrt N$．仮説クラスに位相は要らない．Lipschitz クラスの系は格子被覆の対数因子のため $d>\max\{d_0,2\}$ |
| `sec:app-small-k` の命題 | `omissionProb_le_of_concentrated`，`one_step_term_le` | そのまま |
| Standing conventions（条件なしの分布） | `success_unconditional` | $\mathbb P^0(\text{成功})\ge\alpha(1-\varepsilon)$ |

## 論文を超える結果

| 定理 | 内容 |
|---|---|
| `topk_omission_sqrt` | マージン条件なしで $\Pr(A\notin T_k(\pi))\le\eta+\sqrt{2e(\pi)}$ |
| `topk_omission_margin_sharp` | マージン条件の下で指数 $(\beta+1)/(\beta+2)$（原稿は $\beta/(\beta+2)$） |
| `topk_omission_logloss`，`topk_omission_deterministic` | $\Pr(A\notin T_k(\pi))\log(k+1)\le R(\pi)=\bar H+e(\pi)$．決定的教師なら $\le e(\pi)$ |
| `flat_success_sqrt`，`flat_success_sharp`，`flat_success_logloss`，`hier_success_logloss` | 上の変換を使った成功保証．最後のものは graph を 1 回の決定として価格付けする |
| `hier_sufficient_samples_graph` | graph 予測器の項を閾値に入れた十分標本数 |
| `fallback_fail_le` | fallback つきの証明器は，2 つの証明器のどちらよりも悪くならない |
| `measure_omitted_le_occ_of_covered` | 和集合の上界は相異なる決定の数で数えてよい |
| `memo_reach_of_flat_reach`，`flat_provable_of_memo_reach` | メモ化つきの検証器系は元の系と同じものを証明し，証明は長くならない |
| `cut_flat_reach_iff`，`cut_flat_lstar`，`cut_memo_reach`，`budget_separation` | cut の族: 最短証明長 $2^d\ell+2^d-1$ 対 $\ell+2d$．間の予算では元の系のどの方策も $V_T^\pi=0$，メモ化系は $V_T^*=1$ |
| `unfolding_sound` | 局所的に正しい証明書を展開すると元の系の証明になる |
| `pac_consistent`，`certificate_direct`，`certificate_via_rate` | 最小模型: 閾値 $\log(\lvert H\rvert/\alpha)/\delta$ は証明書の長さによらない．決定ごとの率を経由すると $\ell$ 倍になる |
| `flat_exact_lower_bound`，`exists_table_flat_exact_le` | 完全一致でしか共有しない flat 学習者: $\mathrm{SP}\le N/n^m+B/K$ |
| `hier_exact_upper_bound`，`context_separation` | ブロック局所の学習者: 失敗 $\le m(1-1/n)^{Nm}$．閾値 $(1-\delta-B/K)n^m$ 対 $(n/m)\log(m/\delta)$ |
| `pinsker_fin` | 有限集合上の Pinsker の不等式（Mathlib にない） |
| `equivariant_lower_bound`，`flat_blind_lower_bound`，`equivariant_blind` | 状態の置換について同変な flat 学習者（訓練データ全体に依存してよい）: 均等な規則表を固定しても $\mathrm{SP}\le N/n^m+B/K$．同変性から「未見の状態でのリストは状態に依らない」が従う |
| `rep_equivariant_lower_bound` | 状態の表現 $\varphi$ を任意に固定する．$\varphi$ の値について同変な学習者（リスト長 $\le B$）と均等な規則表について $\mathrm{SP}\le\Pr(\text{初期状態の表現が訓練に現れる})+B/K$．$\varphi=\mathrm{id}$ が `equivariant_lower_bound` |
| `window_lower_bound`，`posWindow_lower_bound` | 先頭 $c$ 個のゴールの窓 $W_c$（$c\le m$）では $\mathrm{SP}\le N(m-c+1)/n^c+B/K$．位置つきの窓 $W^{\mathrm{pos}}_c=(\lvert s\rvert,W_c(s))$ では $\mathrm{SP}\le N/n^c+B/K$ |
| `memLearner_isEquivariant`，`memLearner_card_le_one`，`RepSeen.memLearner_succ`，`repLearnerSucc_memLearner_iff` | 暗記型学習者 `memLearner` は同変でリスト長 $\le 1$．表現が先頭のゴールを決めるなら，証明の全状態の表現が訓練に現れることと成功が同値（任意の規則表） |
| `posWindow_upper_bound`，`window_mem_failure_le` | 暗記型学習者の失敗確率は，どちらの窓でも $\le m(1-n^{-c})^N\le m\,e^{-N/n^c}$ |
| `window_separation`（`thm:window`） | 閾値: 窓では $(1-\delta-B/K)\,n^c\le N(m-c+1)$ が必要，位置つきの窓では $(1-\delta-B/K)\,n^c\le N$ が必要，どちらも $N\ge n^c\log(m/\delta)$ で十分．必要標本数は $n$ の $c$ 次の多項式 |
| `position_sharing_separation`（`cor:position-sharing`） | $c=1$: （位置，注目ブロック）の上で同変な学習者は $N\ge(1-\delta-B/K)\,n$ を要し，注目ブロックだけを見る暗記型学習者は $N\ge\frac nm\log\frac m\delta$ で足りる．位置をまたぐ共有の価値は（対数を除いて）$m$ 倍 |
| `posWindow_one_mem_success` | （位置，注目ブロック）の暗記型学習者の成功確率はちょうど $(1-(1-1/n)^N)^m$（任意の規則表）．実験 S2 の参照曲線 |
| `repSeen_window_one_iff`，`repLearnerSucc_window_of_le`，`repLearnerSucc_iff_reachIn` | $c=1$ はブロック局所の学習者，$c\ge m$ は flat 学習者．成功事象は規則表の flat 系でのリスト探索の成功 |
| `graph_pick_error_le`，`graph_hier_failure_le`，`graph_priced_separation` | 分解が文から読めない場合: graph 予測器（有限クラス $\mathcal G$，無矛盾な選択）の誤りは $t+\lvert\mathcal G\rvert(1-t)^N$．階層側の閾値は $\max\{(3/\delta)\log(3\lvert\mathcal G\rvert/\delta),(n/m)\log(3m/\delta)\}$，flat 側は $(1-\delta-B/K)n^m$ |
| `flat_exact_lower_bound_general`，`hier_exact_upper_bound_general`，`context_separation_general`，`flat_exact_threshold_renyi` | ブロックの型が任意の分布 $p$ に従う場合: flat は $\mathrm{SP}\le N(\sum_jp_j^2)^m+B/K$，閾値 $(1-\delta-B/K)e^{mH_2(p)}$．ブロック局所は失敗 $\le m\sum_jp_j(1-p_j)^{Nm}\le n/N$ |
| `tensor_success_le`，`tensor_success_attained`，`tensor_samples_lower_bound` | 独立な $K$ 個のゲート: どんな学習者でも全問正解の確率は（1 ゲートの Bayes 成功率）$^K$ 以下で，等号が達成される．必要標本数 $(cK/(-\log(1-\delta)))^{1/\kappa}$ |
| `matching_order`，`matching_ratio`，`matching_threshold_ratio` | 失敗確率の両側評価があれば，実際の閾値 $\inf\{N:\mathrm{fail}(N)\le\delta\}$ が $(a_\mp W/\delta)^{1/\kappa}$ ではさまれる．比には flat の下界と階層の上界だけが要る |
| `flat_run_of_memo_reach`，`cut_flat_run_length`，`cut_simulation_budget` | 模倣: メモ化系の証明は元の系で再生できるが，cut の族ではどの再生も $2^d\ell+2^d-1$ 手以上 |
| `doobTeacher_support`，`exists_doobTeacher_time_dependent` | Doob 連鎖は成功の可能性が残る状態にしか進まない．成功条件つきの核が残り地平に依存する具体例 |

## モジュール

| モジュール | 行数 | 内容 | 証明の担当 |
|---|---|---|---|
| `Hier/Setting/Decision` | 343 | 確率ベクトル，top-$k$，KL，脱落確率，模倣誤差，マージン条件，決定過程，出現測度，模倣設定 | 親（定義） |
| `Hier/Setting/GoalSystem` | 182 | リスト探索 `ReachIn`，ゴールの系，後ろ向きの系，メモ化系，cut の族，規則表の系 | 親（定義） |
| `Hier/Setting/Context` | 71 | 一様確率 `frac`，完全一致型の成功事象，閾値 `sampleThreshold` | 親（定義） |
| `Hier/Setting/Certificate` | 174 | ブロック証明書，展開，決定数，局所的な正しさ，cut の族の証明書 | ローカル subagent |
| `Hier/TopK` | 858 | `lem:kl-topk` と改良 3 種 | ローカル subagent |
| `Hier/Success` | 590 | `thm:flat-neurips`，`thm:hier-neurips` と変種，条件なし版，fallback，重複除去 | ローカル subagent + 親 |
| `Hier/SearchComplete` | 179 | 探索完全性，探索コスト | RIKYU AI |
| `Hier/SampleCount` | 231 | `thm:sample-neurips`，graph 込みの閾値 | RIKYU AI + ローカル subagent |
| `Hier/Learning` | 647 | ERM，有限クラスの一様偏差，事後分布のずれ | ローカル subagent |
| `Hier/Unfold` | 522 | 展開の健全性，`ex:two-m` | ローカル subagent |
| `Hier/BudgetSeparation` | 794 | メモ化系の保存性，cut の族，予算の分離 | ローカル subagent |
| `Hier/MinimalModel` | 251 | 最小模型の PAC 上界 | ローカル subagent |
| `Hier/ContextSeparation` | 594 | 標本数の分離 | ローカル subagent |
| `ToMathlib/Pinsker` | 211 | Pinsker の不等式 | ローカル subagent |
| `Hier/Setting/{Equivariant,GraphPrice,ContextGeneral,Doob}` | 371 | 均等な規則表・同変な学習者，graph 予測器，重みつき確率，成功確率 $h_r$・Doob 核・経路の確率 | ローカル subagent |
| `Hier/EquivariantLowerBound` | 368 | 同変な flat 学習者への下界 | ローカル subagent |
| `Hier/Setting/Representation` | 95 | 表現の上の学習者: データ `repData`，成功事象 `RepLearnerSucc`・`RepSeen`，暗記型学習者，窓 `window`・`posWindow` | 親（定義） |
| `Hier/RepresentationSeparation` | 1,069 | 表現の階層: 一般の下界，窓と位置つきの窓の分離，暗記型学習者の上界と厳密な成功確率 | 親 |
| `Hier/GraphPrice` | 499 | graph 予測の価格つきの分離 | ローカル subagent |
| `Hier/ContextGeneral` | 847 | 一般のブロック分布 | ローカル subagent |
| `Hier/LowerBound` | 454 | 独立なゲート，matching，模倣 | ローカル subagent |
| `Hier/LearningCover` | 435 | 被覆による一様偏差，Lipschitz クラス | ローカル subagent |
| `Hier/Doob` | 695 | Doob 変換 | ローカル subagent |
| `Hier/LearningChaining` | 845 | 連鎖による一様偏差と ERM の率 $N^{-1/d}$（FoML を利用） | ローカル subagent |

## RIKYU の利用実績（第 II 部，2026-11-20）

| ジョブ | 内容 | 実績 |
|---|---|---|
| ビルドセッション（371816） | スケルトンの型検査，サブエージェント 9 本の検査，全体ビルド，公理チェック，blueprint 抽出 | 1,795 秒，約 150 円 |
| ワーカー（371818） | 代数的な補題 11 個（`SampleCount`，`SearchComplete`） | 1,286 秒，約 108 円（途中で cancel）．9 個を受理（`kimi-k3.1-pro` 8，`deepseek-v4.1-flash` 1），全 34 試行．残る 2 個はローカルで証明 |
| ビルドセッション 2（371859） | 2 回目のサブエージェント 6 本の検査，全体ビルド，公理チェック，Comparator，blueprint 抽出 | 2,282 秒，約 191 円 |
| ビルドセッション 3（372199） | FoML の v4.35.0 への移植（69 ファイル），連鎖のモジュールの検査，全体ビルド，公理チェック，Comparator，blueprint 抽出 | 3,315 秒，約 277 円 |
| ビルドセッション 4（372594） | パス依存を含むコミットから新しいジョブが起動できることの確認（起動，全体ビルド） | 575 秒，約 48 円 |
| ビルドセッション 5（373255） | FoML を git 依存にしたコミットからの起動（GitHub からの取得，全体ビルド 9,133 ジョブ，`Challenge`・`Solution` のビルド） | 387 秒，約 33 円 |
| ビルドセッション 6（376671，2026-11-21） | 表現の階層のモジュールの検査（1 回目で通過），全体ビルド，公理チェック，Comparator（74 定理），blueprint 抽出 | 741 秒，約 62 円 |
| 合計（第 II 部） | | 約 869 円（第 I 部と合わせて約 1,834 円） |
