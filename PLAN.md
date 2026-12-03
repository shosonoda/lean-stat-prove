# PLAN — 統計的証明可能性理論の Lean 4 形式化

作成: 2026-11-18（状態: **承認済み**，2026-11-18）

この文書は 2 部からなる．**第 I 部**（§1–§9）は ICML 版（統計的証明可能性の主定理）の計画で，M0–M7 は
公開を除いて完了している．**第 II 部**（§II-1–§II-7，文書の後半）は `04neurips2026exp`（階層的な証明器）の
計画で，2026-11-20 に作成し，同日に承認された（§II-8 が decision を踏まえた更新）．

## 1. 対象

- 論文: *Why Agentic Theorem Prover Works: A Statistical Provability Theory of Mathematical
  Reasoning Models*（arXiv:2602.10538，ICML 2026）．
- 底本: `../draft-ATP-Provability-Separation/03icml2026camera/{body,appendix}.tex`
  （commit `002ac7d`，2026-05-23，camera-ready 版）．同じ repo にある COLT 版（Don't Eliminate
  Cut）と NeurIPS 版（Exponential Separation）は対象外．
- Lean `v4.35.0` + Mathlib `v4.35.0` + LeanArchitect．ライブラリ名 `LeanStatProve`．

### 形式化する主張（ラベルは論文の `\label`）

| ラベル | 内容 | 層 | 難度 |
|---|---|---|---|
| `prop:det-mdp` | 検証器インタフェース $(\mathcal X,\mathcal A,F,\mathsf G)$ が決定的到達可能性 MDP を誘導 | MDP | 易 |
| `eq:avg-proof-length` | $\mathrm{Len}_B^\pi(q_0)=\sum_{s=1}^B\mathbb P(T_{\mathsf G}\ge s)$（tail-sum） | MDP | 易 |
| `prop:faithful` | 忠実な抽象化で $V_B^*(e(r))=\mathbf 1[\mathrm{Prov}_B(r)]$，$\mathrm{SP}_B^*$ = 証明可能質量 | MDP | 易 |
| `prop:app-bellman` | 決定的 Bellman 再帰 | MDP | 易 |
| `prop:app-wellposed` | コンパクト・連続・閉の下で最大化元が存在，$V_t^*$ は上半連続 | MDP | 中 |
| `lem:app-onestep` | 一歩貪欲リグレット $\le 2\varepsilon_t$ | Regret | 易 |
| `thm:app-occupancy` | 占有測度つき証明可能性下界 | Regret | 中 |
| `thm:app-margin` | マージン条件下の高速レート | Regret | 中 |
| `lem:app-coverage` | i.i.d. サンプルが $\eta_t$-net をなす確率 | Regression | 難 |
| `thm:app-regression` | 一様回帰誤差（被覆 + Hoeffding + minimax 回帰） | Regression | 難 |
| `ass:main` / `thm:main` | 主定理（`eq:main-occ`，`eq:main-eps`，`eq:main-margin`） | Main | 中 |
| `cor:conditional` | 証明可能インスタンス上の条件つき下界 | Main | 易 |
| `prop:overflow` | 高確率打ち切り | Trunc | 易 |
| （本文の remark） | 最短証明長 $L^*$ による $\mathrm{SP}_B^*$ の解釈，$\bar\varepsilon_B\,\mathrm{Len}$ 形 | MDP/Main | 易 |

## 2. 精読で見つかった論点（形式化で確定し `ToDraft.md` に記録する）

原稿を読んだ段階での予備的な指摘．いずれも Lean の文で厳密化し，確定したら `ToDraft.md` へ移す．

1. **$Q_t^*$ は $\{0,1\}$ 値．** 遷移が決定的で $V^*$ が最適値なので $Q_t^*\in\{0,1\}$．
   このとき (a) $\mathbb E[Y\mid X,A]=Q_t^*$ をみたす 2 値ラベルは a.s. に決定的で，rollout-noise 項は
   （正しいが）不要になる．(b) $Q_t^*$ の Lipschitz 性は成功領域と失敗領域が $1/L_{Q,t}$ 以上離れることと
   同値．(c) ギャップ $\Delta_t$ も $\{0,1,\infty\}$ 値に退化する．
   → 回帰層・リグレット層は**一般の目標関数 $Q:\mathcal C\to[0,1]$** について述べ，$Q_t^*$ に特殊化する
   （Hoeffding 項やマージン条件が意味を持つ形で形式化する）．
2. **`lem:app-coverage` の「十分小さい $r$」と「普遍定数 $C_{\mathrm{cov}}$」．** 質量下界が $r\le r_{0}$
   でのみ成り立つなら $\eta_t/2\le r_0$（$N_t$ が十分大きい）という明示的条件が必要．一方
   $C_{\mathrm{cov}}=4$ で足りる見込み（$d_t>0$ のみ仮定）．また極大分離集合の有限性は質量下界から従うので，
   この補題に $\mathcal C_t$ のコンパクト性は不要．
3. **`thm:app-margin` の定数．** 証明は $C_\Delta(2\varepsilon)^{\beta+1}$ を与えており，$2C_\Delta$ は 2 倍緩い．
   $\Delta_t$（「2 番目に良い値」）の定義と，空集合・同点の場合の規約を明示する必要がある．
4. **`thm:app-occupancy` の証明中の $\mathbb P(X_{s-1}\notin\mathsf G)=\mathbb P(T_{\mathsf G}\ge s)$．**
   $\mathsf G$ が吸収的でなければ成り立たない．$D_t=0$ on $\mathsf G$ を使い初到達時刻で和を止めれば定理は
   そのまま正しい（証明の修正のみ）．
5. **`prop:overflow` の向き．** 打ち切り系は成功軌道を減らすだけなので
   $V_B^\pi\ge V_{B,\le W}^\pi$ は $\delta_W$ なしで自明．意味のある主張は逆向き
   $V_{B,\le W}^\pi\ge V_B^\pi-\delta_W$．両方を形式化する．
6. **可測性．** 貪欲方策 $\hat\pi_t$（argmax の選択）と $V_B^*$（到達可能集合 = 可測集合の射影）の可測性は
   一般には自明でない．$\hat\pi_t$ は「可測な貪欲選択が与えられている」と仮定し，$V_B^*$ は
   (i) $\mathcal A$ 可算，(ii) `prop:app-wellposed` の条件（到達可能集合が閉）のどちらかで可測性を示す．
7. **minimax 回帰の argmin の存在．** 一般には保証されない．$\xi_t$-近似最小化元で述べ（本文の remark に
   一致），$\xi_t=0$ が論文の場合．推定量のサンプルに関する可測性を避けるため，「確率 $1-\delta_t$ 以上の
   可測事象 $\mathcal E_t$ があり，その上で**すべての**近似最小化元が誤差評価をみたす」という形にする．
8. **ラベルの条件つき独立性.** 「$m_t$ 個の条件つき独立なラベル」を，クエリ分布 $q_t$ とラベル核
   $\kappa_t$（平均 $Q$）による標準モデル $(q_t\otimes\kappa_t^{\otimes m_t})^{\otimes N_t}$ として定式化する．
9. **$\sup_\pi$ の方策クラス.** 本体は決定的・非定常 Markov 方策で定式化し，$V_t^*$ は到達可能性
   （`Prov`）の指示関数として定義，$V_t^*=\sup_\pi V_t^\pi$ を定理として示す．ランダム化・履歴依存方策への
   拡張は任意マイルストーン（M6）．
10. **「relevant state」.** 「$q_0$-a.e. の初期状態について，未解決のまま訪れる状態 $X_{s-1}$ で条件が成立」
    と定式化する．

## 3. 設計方針

- **Prop で定義し，実数値は指示関数で．** `Reach t x`（$t$ 手以内に $\mathsf G$ へ到達可能）を再帰で定義し，
  `Vstar t x := if Reach t x then 1 else 0`．`⨆` を定義に使わない（空族・非有界で `0` になる罠を避ける）．
  Bellman 方程式（`⨆ a` を含む形）は定理として示す．
- **決定的方策では軌道は関数.** `traj π B x s`，到達時刻 `hit`（`ℕ∞` 値）を初期状態の関数として定義し，
  $\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)$ は `q₀ {x | s ≤ hit x}`．Ionescu-Tulcea は本体では使わない．
- **条件つき占有分布は割り算を避ける.** マージン条件は
  `q₀ {T ≥ s ∧ Δ ≤ u} ≤ C * u^β * q₀ {T ≥ s}` の形で述べ，`ProbabilityTheory.cond` との同値は補題にする．
- **回帰層は抽象距離空間 $Z$ 上で述べる**（$\mathcal C_t$ を部分型として代入）．直積距離の選び方に依存しない．
- **確率空間.** 主定理は抽象 $(\Omega,\mathbb P)$ と各深さのサンプル写像（法則が標準モデル）で述べ，
  深さ間の独立性は仮定しない（union bound のみ）．
- AGENTS.md の罠への対応: 積分には可積分性（値が $[0,1]$ なので有界可測から従う），`iInf`/`iSup` は
  部分型で添字づけし `Nonempty`・`BddAbove` を明示，距離が絡む被覆は外部被覆（net）で扱う．
- 定義モジュールと定理モジュールを分離（Comparator のため）．公理は
  `propext, Classical.choice, Quot.sound` のみ，`sorry` なし．

## 4. モジュール構成

```
LeanStatProve/
  Setting/                      -- 定義のみ（Comparator の Challenge が import）
    VerifierSystem.lean         -- VerifierSystem (F, G), Reach/Prov, Vstar, Qstar, 方策, 軌道,
                                --   hit, Vpi, SP, Len, 誘導される核, 忠実な符号化, 最短証明長
    Learning.lean               -- 集中集合とスライス, 貪欲性, 候補保持, ギャップ Δ, 占有,
                                --   サンプル空間・標準モデル, 近似 minimax 回帰, ε_app, ε_t
    Truncation.lean             -- overflow 集合と打ち切り系
  MDP/
    Bellman.lean                -- prop:app-bellman, Vstar = sup_π Vpi, 単調性, Vpi ≤ Vstar
    DetMDP.lean                 -- prop:det-mdp
    Faithful.lean               -- prop:faithful
    Length.lean                 -- eq:avg-proof-length, 最短証明長の解釈
    WellPosed.lean              -- prop:app-wellposed
  Regret/
    OneStep.lean                -- lem:app-onestep
    Occupancy.lean              -- thm:app-occupancy
    Margin.lean                 -- thm:app-margin
  Regression/
    Coverage.lean               -- lem:app-coverage
    Uniform.lean                -- thm:app-regression
  Main.lean                     -- thm:main, cor:conditional
  Truncation.lean               -- prop:overflow
  ToMathlib/                    -- 上流向け補題（プロジェクトの他モジュールに依存しない）
    Separated.lean              --   球の質量下界 ⇒ 分離集合の濃度上界・有限 net の存在
    IIDCover.lean               --   i.i.d. サンプルが有限個の球すべてに当たる確率
    HoeffdingAverage.lean       --   [0,1] 値 i.i.d. 平均の両側 Hoeffding（Measure.pi 上）
    Semicontinuous.lean         --   コンパクト射影・上半連続関数の最大値（必要なら）
```

テンプレートの見本 `Defs.lean` / `Basic.lean`（`double`）は削除する．`blueprint/src/content.tex` の章立ては
論文に合わせる（2 Reachability MDP / 3 Offline Action-Value Learning / A Technical Details /
B Truncation / ToMathlib）．

## 5. マイルストーン

| # | 内容 | 担当 | 完了条件 |
|---|---|---|---|
| M0 | 環境: RIKYU 作業ディレクトリ・toolchain・`lake exe cache get`・スモークビルド，API 疎通，ワーカー MVP，AGENTS.md に RIKYU 節，見本モジュール削除，Mathlib 調査 | ローカル + RIKYU | 計算ノードで `lake build` 成功，`status` で経過が見える |
| M1 | `Setting/*` の定義と全主張の**文のスケルトン**（証明は `sorry`），blueprint 依存グラフ生成 | ローカル（親） | `lake build` 成功，ユーザーが定義と文を確認 |
| M2 | MDP 層（Bellman, det-mdp, faithful, length, wellposed） | サブエージェント + RIKYU | 該当モジュール `sorry` なし |
| M3 | Regret 層（one-step, occupancy, margin） | 同上 | 同上 |
| M4 | Regression 層（ToMathlib 補題, coverage, uniform） | 同上（最難） | 同上 |
| M5 | 主定理・系・overflow の結合 | 親 + サブエージェント | `#print axioms` が標準 3 公理 |
| M6 | 拡張（2026-11-19 完了）: 一般の参照値でのリグレット解析と $\eta_t$-最適保持（`Regret/General`），決定的設定に固有の強化（`Deterministic`: ノイズ項なしの回帰，マージン条件の自動成立，厳密最適性），rollout 方策 $Q^\mu_t\in[0,1]$ への一般化（`Rollout`）．見送り: 履歴依存方策（`Kernel.traj`），予算配分の明示不等式，$M_{\le W}(K)$ のコンパクト性 | サブエージェント + RIKYU | 該当モジュール `sorry` なし，標準 3 公理 |
| M7 | 仕上げ: blueprint（web + PDF），Comparator（RIKYU 上の Linux で実行），`SUMMARY.md`，`ToDraft.md`，公開 | 親 | Comparator 合格，公開は承認後 |

M2・M3・M4 は M1 のスケルトンに対して並行に進める（ファイル集合が互いに素なので衝突しない）．
規模の見積もり: Lean 3,000〜4,500 行（うち Regression + ToMathlib が約半分）．

## 6. RIKYU の使い方

2026-11-18 に確認済み: ssh 接続可（鍵認証，passkey 不要），`gpu` パーティション稼働中，自分のジョブなし，
`/home` 空き 43 GB・課題用の `/data1` 領域 空き 988 GB，生成 AI API 疎通（モデル: `qwen3.6-35b`,
`qwen3.8-27b`, `kimi-k2.6`, `kimi-k3`, `kimi-k3.1-pro`, `glm-5.2`, `glm-5.3`, `glm-5.3-flash`,
`deepseek-v4.1-flash`）．スペックと課金は `../../rikyu/rikyu-bench-lean/AGENTS.md` の調査結果を引き継ぐ
（全ノード GB200 NVL4: 144 コア・約 1.7 TB・B200×4；CPU 専用パーティションなし；1 GPU = 32 コア・400 GB；
**300 円/GPU 時間**；生成 AI API は当面無料）．

### 役割分担

| 主体 | 役割 |
|---|---|
| ローカル Claude（親） | 計画，定義と文の設計（信頼の要），証明の分解（小さい補題への切り分け），レビュー，`PLAN/PROGRESS/SUMMARY/ToDraft` |
| ローカル Claude（サブエージェント） | モジュール単位の形式化，RIKYU ワーカーが落とした補題の証明，長いログの要約，ジョブ待ち |
| RIKYU 計算ノード | Lean のビルドと検証（並列），ワーカーのループ実行，Comparator |
| RIKYU 生成 AI（API） | 補題単位の「生成 → `lake env lean` で検証 → エラーを返して修復」ループ（複数モデルのポートフォリオ） |

### 仕組み

- 作業ディレクトリ: `~/work/lean-stat-prove-dev/`（ホーム配下，`.lake` 込みで 10 GB 未満の見込み）．
  toolchain は専用の `ELAN_HOME` に入れる．ジョブ名 `lsp-*`，tmux セッション `lsp-*`．
  同じアカウントの別タスク（ジョブ `lb-*`，`rbl-*` とそのディレクトリ．一覧は `00note/rikyu.md`）
  には触れない．
- 同期は git: ローカルで文を commit → RIKYU 側の clone が fetch → ワーカーは `rikyu/<target>` ブランチ
  （または patch ファイル）に結果を出す → ローカルで取り込み・レビュー・`lake build`．
- ワーカー（`script/rikyu/`，Python 標準ライブラリのみ．`../../rikyu/pre-rikyu/rikyu_formalize` の
  生成・検証・修復ループを流用）:
  1. 親が `sorry` 付き補題を「ターゲット」として登録（文は固定，ワーカーは証明だけを書く）．
  2. 計算ノード上で各ターゲット × 各モデルに対し，生成 → 単一ファイル検証 → エラー付き再試行（上限 K 回）．
  3. 合格した証明は `sorry`・追加公理・文の改変がないことを機械的に検査してから採用候補にする．
  4. 不合格のターゲットは試行ログの要約とともにローカルのサブエージェントへ回す．
- 経過の確認: ローカルから `script/rikyu.sh status`（Slurm 状態，ターゲット別の状態・試行回数・モデル，
  残り `sorry` 数，消費 GPU 時間と概算費用）．RIKYU 上では `bash ~/work/lean-stat-prove-dev/script/rikyu/status.sh`
  と `tmux attach -t lsp-main`．
- 切断対策: ドライバは RIKYU の tmux 内で動かし，重い処理はすべて `sbatch`（`-A <課題 ID>` を明示，
  `--gpus 1` 以上が必須）で計算ノードへ．ログインノードには待機と集計だけを置く．
- 秘密情報: API キーと ssh 情報は `localdata/`（`.gitignore` 済み）に置く．このリポジトリにはまだ無いので
  `../../rikyu/rikyu-bench-lean/localdata/` から複製する．RIKYU 側は `chmod 600`．キーは RIKYU 公式 API
  以外へ送らない．

### 費用の目安（1 回の投入で 1 万円以内）

| 用途 | 構成 | 上限 |
|---|---|---|
| M0 スモーク（cache get + build + API 疎通） | 1 GPU × 30 分 | 約 150 円 |
| ワーカーセッション（32 コアで 16〜32 並列検証） | 1 GPU × 最大 12 時間 | 3,600 円 |
| 並列度を上げる場合 | 4 GPU（1 ノード）× 最大 8 時間 | 9,600 円 |
| Comparator・最終ビルド | 1 GPU × 1 時間 | 300 円 |

課金ジョブは毎回，投入前に最悪ケースの費用を提示して了承を得る．

## 7. 進め方の規約

- `AGENTS.md` に従う: 1 エージェント 1 ファイル集合，`lake env lean <file>` で反復し `lake build <module>` で
  締める，全宣言に `@[blueprint "label" (statement := ...)]`，証明ステップは docstring．
- 文が偽または不明確な場合は Lean の文を直し `ToDraft.md` に記録する（§2 が初期リスト）．
- `PROGRESS.md` は日付つきログ，`SUMMARY.md` は現状（文，論文との差分，規模）．M1 完了時に作成する．
- commit は小さく英語で．公開（`publish-*.sh`）はユーザーの承認後のみ．

## 8. 決定事項（2026-11-18 承認）

1. 底本は camera-ready 版（`03icml2026camera`）．
2. 回帰層・リグレット層は一般の目標関数 $Q$ で述べ，$Q_t^*$ に特殊化する．
3. M6 は M5 完了後に判断する．M5 までできたら，論文よりも仮定を緩める・結論を強める方向を検討する．
4. RIKYU の手順は `AGENTS.md`，アカウント固有の値は非公開の `00note/rikyu.md`（と `00note/rikyu.env`）．
5. M0 のスモークジョブ（1 GPU × 30 分，上限約 150 円）は承認済み（実績 54 円）．
6. （2026-11-19）ワーカーセッションは 1 回の最悪ケースが 600 円以内（1 GPU × 2 時間以内）なら確認不要．
   それを超える投入は都度，最悪ケースの費用を示して確認する．

## 9. 形式化後にやりたいこと（ユーザー要望）

- 主結果がどのような仮定のもとに成り立つかの整理（`SUMMARY.md` と `ToDraft.md` にまとめる）．
- 論文の証明の誤りの一覧（`ToDraft.md`）．
- 説明スライドの生成．→ 2026-11-19 作成: `../slide-overview-aimath/src/theory1st-v2.tex`（`theory1st.tex` の改訂版，英語，17 枚）． 独立した HTML 版（1 枚 1 メッセージ）: `slide/index.html`（英語），`slide/index-ja.html`（日本語）．外部向けに理論のみにした（形式検証の章はコメントアウト）．第 4 部として階層的な証明器（`04neurips2026exp`，Lean では未検証）と，考察 1 枚（NP 困難性の現れる場所）を追加．英語版 35 枚，日本語版 22 枚（第 4 部はコメントアウト中）． 2026-11-21: 改訂した原稿（`06separation`，第 3 版）の報告用に `slide/separation-ja.html`（日本語，42 枚）を追加．
- 主結果の条件を満たす例を求める（2026-11-19 追加）．
- 適当な証明トレースから証明可能性を推定する手法の考案．
- 考案した推定手法に基づく実データセット（Mathlib など）の証明可能性の計算．
- `04neurips2026exp` の改修．→ 第 II 部（下）．

---

# 第 II 部 — 階層的な証明器（`04neurips2026exp`）の形式化と主張の改良

作成: 2026-11-20（状態: **承認済み**，2026-11-20．主結果や仮定を大きく変えてよい，という前提で進める）

## II-1. 対象

- 論文: *Exponential Sample Complexity Separation between Flat and Hierarchical Agentic Theorem Provers*
  （NeurIPS 2026 投稿版，`main-neurips2026exp.tex`）．
- 底本: `../draft-ATP-Provability-Separation/04neurips2026exp/{body,supp-*}.tex` と `code/example-cut.tex`
  （commit `72e4533`）．
- 改訂の素材（同じディレクトリの `rebuttal/`）: `theory.md`（再構成した完全版．graph 予測器の価格付け，
  下界のテンプレート），`theory-simple.md`（最小模型）．
- 目的: (a) 投稿版の主張を忠実に形式化する，(b) 証明の不備を直す，(c) 主張を改良する（仮定を弱める，結論を
  強める，「分離」の主張を裏づける）．(c) は Lean で確定したものだけを原稿に提案する．
- 第 I 部と同じライブラリ `LeanStatProve` に `Hier/` として追加し，第 I 部の `VerifierSystem`，`Reach`，
  `Lstar`，`SP`，`Vrand`，`ToMathlib/HoeffdingAverage` を再利用する．blueprint のラベルは第 I 部と衝突しない
  （確認済み）．

### 形式化する主張（ラベルは論文の `\label`）

| ラベル | 内容 | 層 | 文の扱い | 難度 |
|---|---|---|---|---|
| `lem:kl-topk` | KL 誤差から top-$k$ 脱落確率へ: $\Pr(A\notin T_k(\pi))\le\eta+c(C,\beta)\,e(\pi)^{\beta/(\beta+2)}$ | 変換 | そのまま（定数も）＋改良版 | 中 |
| `thm:flat-neurips` | Setting 1: $\mathbb E[V_T^\pi]\ge 1-L(\eta+c\,e(\pi)^p)$ | 成功保証 | 探索完全性を仮定に明示，$c=c(C,\beta)$ | 易 |
| `thm:hier-neurips` | Setting 2: $1-\Delta_{\mathrm{graph}}-\sum_{\tau\in\{\mathrm{hi},\mathrm{lo}\}}L_\tau(\eta_\tau+c_\tau e_\tau^{p_\tau})$ | 成功保証 | 同上 | 易 |
| `thm:flat-geom-neurips`，`prop:geom-random-denom` | flat の ERM 学習率 | 学習 | 明示的な定数つきの率に置き換える | 中〜難 |
| `thm:hier-geom-neurips`，`lem:posterior-mismatch-neurips` | 事後重みつき ERM の学習率 | 学習 | 同上．ずれの補題はそのまま | 中 |
| `thm:graph-pred-neurips`，`lem:graph-posterior-mismatch`，`cor:observed-graph-main` | graph 予測器の学習率 | 学習 | 同上．近似誤差の項を補う | 中 |
| `thm:sample-neurips` | 十分標本数 $\bar N_{\mathrm{flat}},\bar N_{\mathrm{hier}}$ とその比 | 証明書 | 明示的な閾値と不等式にする | 易 |
| `def:doob-success-teacher`，`prop:doob-conditional-sampling` | 成功条件つき教師 = Doob 変換 | 構造 | 有限行動で述べる | 中 |
| `def:app-block-interface`，`def:app-hilevel-dag`，`def:app-hilevel-actions`，`def:app-unfolding` | 高位証明 DAG，局所証明書，展開 $\mathrm{Unf}$ | 構造 | 定義を確定させる（論点 5） | 中 |
| `ex:app-hilevel-cut`，`ex:two-m`，`sec:example-cut` | cut の族: $L_{\mathrm{hi}}=d+1$，$L_{\mathrm{lo}}=\ell$，$L_{\mathrm{flat}}=2^d\ell+2^d-1$ | 構造 | 低位の系を固定する（論点 4） | 中 |
| `sec:app-small-k` の命題 2 件 | effective rank，小さい $k$ で足りる条件 | 成功保証 | そのまま | 易 |
| `theory.md` Lemma 1，Thm 5–6 | 展開の健全性，graph を含む end-to-end の上界と十分標本数 | 構造・証明書 | そのまま | 易〜中 |
| `theory.md` Prop 7，Thm 8–9 | 模倣による障害，条件つき matching，積構造の下界 | 下界 | 明示的な形にする | 中 |
| `theory-simple.md` Thm 1，Cor 2，Prop 3，§7.1 | 最小模型（脱落の上界，実現可能な有限クラス，$H_D=2D+1$，$F_D=3\cdot 2^D-2$） | 最小模型 | そのまま＋論点 9 | 易 |

`ass:margin`，`ass:search-complete`，`ass:geometry`，`ass:graph-learning`，`ass:reusable` は Lean の仮定（構造体）
として定式化する．`sec:app-matching-orders`（下界の議論）は `theory.md` Thm 8 の形で扱う．

## II-2. 精読で見つかった論点（形式化で確定し `ToDraft.md` 第 II 部に記録する）

原稿と `rebuttal/` を読んだ段階での予備的な指摘．1，2，7，9 は数値実験や手計算で確かめたが，いずれも
Lean の文で厳密化するまでは予備である．

1. **top-$k$ 補題（`lem:kl-topk`）の指数は改良でき，マージン条件なしでも指数 $1/2$ が出る．**
   超過分 $X(s):=Q(T_P^c)-Q(T_Q^c)$ は $0\le X\le 2\,\mathrm{TV}(Q,P)$ をみたす（$|T_Q\setminus T_P|=|T_P\setminus T_Q|$ と
   $P(T_Q\setminus T_P)\le P(T_P\setminus T_Q)$ による）．よって仮定なしで $\Pr(A\notin T_k(\pi))\le\eta+\sqrt{2e(\pi)}$．
   論文の証明は $X\le\mathbf 1\{T_Q\ne T_P\}$ と評価するので指数が $\beta/(\beta+2)$ になり，$\beta<2$ では
   仮定なしの評価より弱い．マージン条件を使うなら $X\le 2\,\mathrm{TV}\cdot\mathbf 1\{2\,\mathrm{TV}\ge\Delta_k\}$ から
   指数 $(\beta+1)/(\beta+2)$（Tsybakov 型の標準的な指数）が得られる見込み．十分標本数の指数 $1/(p\gamma)$ が
   その分小さくなる（例: $\beta=1$ で $p=1/3\to 2/3$）．
2. **対数損失から直接言える．** 学生の top-$k$ リストの外にある行動の学生確率は $1/(k+1)$ 以下である．
   よって $\Pr(A\notin T_k(\pi))\le R(\pi)/\log(k+1)$（$R=\bar H+e$ は対数損失のリスク）．軌跡単位では
   「失敗 $\Rightarrow$ 教師の証明の負の対数尤度が $\log(k+1)$ 以上」なので，Markov の不等式から
   $1-\mathrm{SP}\le\mathbb E[-\log\pi(Y)]/\log(k+1)$．マージン条件は不要で，ビーム幅 $k$ への依存が式に現れる．
   教師が決定的（正準な証明書）なら $\bar H=\eta=0$ で $1-\mathrm{SP}\le L\,e(\pi)/\log(k+1)$（指数 1）．
   第 I 部の C（決定的設定の退化）に対応する．
3. **`ass:search-complete` は定理にできるが，予算が隠れている．** 学生の top-$k$ リストに行動を制限した検証器系
   での深さ $T$ の全探索については，探索完全性は帰納法で証明できる．ただし検証器の呼び出しは最大
   $\sum_{t\le T}k^t$ 回で，flat 側は $T\ge L_{\mathrm{flat}}$（深さ $D$ について指数）を要する．
   「地平 $T$ は両方の証明書に十分大きい」という仮定がこのコストを隠している．
4. **cut の例（`sec:example-cut`，`ex:two-m`）: 「cut-free なら $\pi_Y$ を $2^d$ 回複製する」は，使っている
   sequent 計算では成り立たない．** $\to L$ は $\Gamma$ の含意を残したまま使えるので，先に $\to L$ を $\ell$ 回
   適用して $B$ を文脈に入れれば，cut なしで長さ $O(\ell+2^d)$ の証明がある．複製が強制されるのは，後ろ向き
   （goal-directed）の規則だけの系，あるいは正規形の証明項で長さを測る場合である．低位の系を後ろ向きの
   goal-stack 系として固定し，最短証明長（第 I 部の $L^*$）として $L_{\mathrm{flat}}=2^d\ell+2^d-1$ を証明する．
   （$\ell$ が $d$ の多項式なら比は指数的，という結論は最短の cut-free 証明 $\Theta(\ell+2^d)$ と比べても残る．）
5. **高位層の定義と決定数の勘定が整合していない．** `def:app-hilevel-actions` の $\operatorname{close}(v,c)$ は
   局所証明書 $c$ 全体を 1 つの行動に含むので，候補集合が有限（$k+1\le|\mathcal A(s)|<\infty$）という共通の
   仮定と合わず，$\pi_{\mathrm{lo}}$ の役割と $L_{\mathrm{lo}}$ の定義が例の「数え方の規約」に依存している．
   高位の証明書を「ブロックごとの局所スクリプト（低位の行動と子ブロックの呼び出しの列）」と定義し，
   $L_{\mathrm{hi}}$，$L_{\mathrm{lo}}$，$L_{\mathrm{flat}}=|\mathrm{Unf}|$ を証明書の関数として定める．
6. **学習率の定理は文として確定していない．** `thm:flat-geom-neurips`，`thm:hier-geom-neurips`，
   `thm:graph-pred-neurips`，`prop:geom-random-denom` は $O(\cdot)$，$\simeq$，「polylog を除いて」で述べられ，
   証明は文献の結果を呼ぶ概略である．気づいた点:
   (a) ERM の目的関数の分母 $\sum_n L_n$ は $\pi$ によらないので，ERM は分子（軌跡単位の負の対数尤度の和）の
   最小化と同じである．分母の集中（とそのための標本数の条件）は不要になる．
   (b) 軌跡は i.i.d. なので sequential な対称化と Rademacher 複雑度は不要で，軌跡単位の関数クラスの通常の
   一様収束で足りる．
   (c) 定数は $L_{\max}/\mu_{\min}$，$|\mathcal A|$，$1/\rho$ に依存する．
   (d) `thm:graph-pred-neurips` には近似誤差 $\inf_{g}e_{\mathcal M}(g)$ の項がない（「excess」の基準が未定義）．
7. **graph 被覆への変換は仮定しなくてよい場合がある．** テスト時に $\widehat M\sim g(\cdot\mid s_0)$ を 1 つ引くなら
   $\Delta_{\mathrm{graph}}(g)\le\Pr(\widehat M\ne M)\le 1-e^{-R_{\mathcal M}(g)}\le H(M\mid S_0)+e_{\mathcal M}(g)$（Jensen）．
   $k_{\mathcal M}$ 個の候補を出すなら論点 2 と同じく $R_{\mathcal M}(g)/\log(k_{\mathcal M}+1)$．graph の選択は
   「1 軌跡に 1 回の決定」として他の決定と同じ補題で扱え，`ass:graph-learning` の変換は
   $\zeta_{\mathcal M}=H(M\mid S_0)$，$C_{\mathcal M}=1$，$p_{\mathcal M}=1$ で成り立つ．
8. **`thm:sample-neurips` は明示的な数の間の恒等式で，階層側の閾値に graph の項がない．** $\bar N$ は上界から
   作った閾値で，比は上界どうしの比である．「comparable constants」は仮定として書く必要がある
   （$c_fa_f^{p}\ge\rho\,c_\tau a_\tau^{p}$）．訓練標本についての信頼度と目標失敗率が同じ記号 $\delta$ で
   書かれている．graph を含む形は `theory.md` Thm 5–6．
9. **（最重要）証明書の指数比は，解析の経路に由来している可能性が高い．** 最小模型（`theory-simple.md` §7.2，
   有限・実現可能）は，決定ごとの脱落率 $\varepsilon_r\le\log(2Q/\alpha)/N$ に $L_r$ を掛け戻して
   $\bar N_r=L_r\log(2Q/\alpha)/\delta$ を得ている．しかし「軌跡に脱落が 1 つでもある」という 0-1 損失に同じ
   PAC 論法を直接使うと $1-\mathrm{SP}_r\le\log(2Q/\alpha)/N$ となり，閾値は両表現で同じ
   $\log(2Q/\alpha)/\delta$（$L_r$ によらない）になる．投稿版の設定でも，$L$ への依存は「決定ごとの学習率 ×
   出現数の和」という上界の作り方から来ている．証明書の比は分離の根拠にならず，分離を主張するには
   (i) 必要な仮説クラスの大きさが表現によって変わること，(ii) 予算（論点 11），(iii) 制限した flat クラスに
   対する下界，のいずれかが要る．まず最小模型について Lean で確定させる．
10. **コピーの扱い．** 和集合の上界は出現数 $L_{\mathrm{flat}}$ を数えるが，学生の候補リストが（出現番号を除いた）
    状態の関数なら，コピーの脱落事象は一致する．$L$ は「相異なる決定の数」で置き換えられ，完全なコピーに
    ついては標本側の差が消える．残る差は，実行に要する検証器の呼び出し回数（地平）である．
11. **予算つきの分離は無条件に言える（改良の候補）．** メモ化（証明済みゴールの再利用）を行動に加えた
    検証器系と元の系について，cut の族では最短証明長が $\ell+O(d)$ と $2^d\ell+2^d-1$ になる．
    $L^*_{\mathrm{memo}}\le T<L^*_{\mathrm{flat}}$ の予算では，どの flat 方策も成功確率 0，階層側は標本数
    $\bar N_{\mathrm{hier}}$ で $1-\delta$．第 I 部の $\mathrm{SP}_B^*=\Pr(L^*\le B)$ の意味での分離で，学習の仮定に
    依存しない下界になる（「flat はメモ化なし」という表現の制限は残る）．`theory.md` Prop 7 の模倣（内部メモリを
    もつ flat agent）は標本側の差を消すが，出力する低位の行動列は展開後の長さのままなので，予算側の差は消えない．
12. **成功条件つき教師核は時間に依存する．** Doob 変換 $q_r^\star$ は残り地平 $r$ に依存するので，
    「$\mathbb P$ が誘導する 1 ステップ核 $q(\cdot\mid s)$」は，状態が残り地平を含むとするか，出現測度 $\mathcal D$ の
    条件つき分布として定義する必要がある（補題は $\mathcal D=\mathcal D_S\otimes q$ だけを使う）．
    `prop:doob-conditional-sampling` の証明は早期停止の扱いが概略である．
13. **細部．** (a) `ass:margin` を $u>0$ 全体で課すなら $C\ge 1$ が必要（$\Delta_k\le 1$）．決定的教師の top-1 では
    $\Delta_1=1$ で，任意の $\beta$ について $C=1$ で成立する（第 I 部 C2 と同じ退化）．
    (b) 条件なしの初期分布への移行は $\mathrm{SP}(q_0)\ge\alpha_{\mathrm{teach}}\cdot(\text{条件つきの下界})$．
    (c) top-$k$ 集合の状態に関する可測性と，$e(\pi)=\infty$ の場合の扱いが書かれていない．
    (d) $L_{\mathrm{flat}}$ が指数的なら，前提 $L_{\mathrm{flat}}\eta_{\mathrm{flat}}\le\delta/2$ は $\eta_{\mathrm{flat}}$ が
    指数的に小さいことを要求する（決定的教師なら $\eta=0$）．

## II-3. 設計方針

- **決定型で統一する．** 決定型 $\tau$ は（決定状態の型 $S_\tau$，有限の行動型 $A_\tau$）の組．教師の証明書は
  決定の列で，`List` 値の可測性を避けるため「長さ `len : Ω → ℕ` と第 $i$ 決定 `dec i : Ω → S × A`」で表す．
  Setting 1 は決定型 1 つ，Setting 2 は graph（1 軌跡に 1 回），hi，lo の 3 つ．成功保証は「決定型の有限族に
  ついての脱落の上界」という 1 つの定理の特殊化にする．
- **出現測度．** $\mathcal D_\tau(E):=\mathbb E[\#\{i<\mathrm{len}:\mathrm{dec}_i\in E\}]/L_\tau$，$L_\tau:=\mathbb E[\mathrm{len}]$
  （$0<L_\tau<\infty$ を仮定）．教師核 $q_\tau$ は $\mathcal D_\tau=\mathcal D_{\tau,S}\otimes q_\tau$ をみたす核として与える．
- **KL は $[0,\infty]$ 値．** $e(\pi)$ は `klDiv` の `lintegral` で定義する（`toReal` は $\infty$ を $0$ にする）．
  Mathlib の `tvDist` は値域 $[0,2]$（半分にしない規約）で，Pinsker の不等式は Mathlib にない
  （データ処理不等式 `klDiv_map_le` と連鎖律はある）．`ToMathlib/Pinsker.lean` に
  $\mathrm{tvDist}\le\sqrt{2\,\mathrm{klDiv}}$ を置く．
- **top-$k$ は性質で述べる．** `IsTopK p cand k T`（$T\subseteq\mathrm{cand}$，$|T|=k$，$T$ の外の候補の確率は
  $T$ の中の確率以下）．補題は任意のタイブレークについて成り立つ形にし，可測な選択は仮定として与える
  （存在は別の補題）．
- **探索完全性は 2 段．** (i) 抽象版: 「全決定が候補リストに入れば成功」を仮定する（投稿版と最小模型の形）．
  (ii) 具体版: 第 I 部の `VerifierSystem` を候補リストに制限した系の `Reach T`（深さ $T$ の全探索）について
  証明し，検証器の呼び出し回数を数える．
- **高位層は 2 つの定義で．** (i) 証明書の言語: ブロックの DAG と局所スクリプト，再帰で定義した $\mathrm{Unf}$，
  健全性（代入の補題），長さの公式．(ii) 意味論: メモ化つき検証器系（それ自体が `VerifierSystem`）と，元の系への
  展開．flat と階層の成功保証は，同じ定理を 2 つの検証器系に適用したものになる．
- **学習層は 3 段．** (i) 一様偏差の上界 $\varepsilon_N$ を仮定した ERM の帰結（軌跡単位の負の対数尤度，
  分子のみ）．(ii) $\varepsilon_N$ の具体化: 有限クラス（Hoeffding + 和集合），有限 $\epsilon$-被覆をもつクラス，
  Lipschitz・倍加次元のクラス（被覆数の評価）．(iii) 実現可能な有限クラスの $1/N$ 率．
  連鎖による $\Psi_d(N)$ は任意とする（`../../lean-stat/lean-rademacher`（FoML）に Dudley の積分と対称化が
  あるが，Lean v4.27 用なので v4.35 への移植が要る）．標本空間は第 I 部と同じ `Measure.pi`．
- **定数は明示する．** 文に $\lesssim$・$O(\cdot)$ を使わない．「指数的」は $D$ で添字づけた族についての
  明示的な不等式で述べる．
- 第 I 部と同じく，定義モジュールと定理モジュールを分け，全宣言に `@[blueprint]`，公理は標準 3 つ，`sorry` なし．

## II-4. モジュール構成

```
LeanStatProve/Hier/
  Setting/                       -- 定義のみ（Comparator の Challenge が import）
    Decision.lean                -- 決定型，証明書（決定の列），出現測度，L，IsTopK，η_k，Δ_k，e(π)，R(π)，脱落数
    Search.lean                  -- 候補リストに制限した検証器系，top-k 探索の成功，SP
    Certificate.lean             -- ブロックの DAG，局所スクリプト，Unf，L_hi / L_lo / L_flat，cut の族
    Memo.lean                    -- メモ化つき検証器系
    Learning.lean                -- 軌跡単位の対数損失，ERM，事後重みつきの目的関数，学習曲線，N̄
  TopK.lean                      -- lem:kl-topk と改良版（マージンなし，指数 (β+1)/(β+2)，対数損失）
  Success.lean                   -- 脱落の上界，thm:flat-neurips，thm:hier-neurips，条件なし版，effective rank
  SearchComplete.lean            -- 探索完全性（具体版），検証器の呼び出し回数
  Doob.lean                      -- def:doob-success-teacher，prop:doob-conditional-sampling
  Unfold.lean                    -- 展開の健全性，長さの公式
  CutFamily.lean                 -- ex:two-m（決定数），最短証明長
  Learning/ERM.lean              -- ERM の不等式，エントロピー + KL の分解，分子のみへの帰着
  Learning/Finite.lean           -- 有限クラス・被覆つきクラスの一様偏差，実現可能な場合の 1/N
  Learning/Posterior.lean        -- lem:posterior-mismatch-neurips，lem:graph-posterior-mismatch，cor:observed-graph-main
  Learning/Rates.lean            -- thm:flat-geom-neurips，thm:hier-geom-neurips，thm:graph-pred-neurips（明示的な率）
  Learning/Geometric.lean        -- Lipschitz・倍加次元のクラスの被覆数
  SampleCount.lean               -- thm:sample-neurips，graph を含む end-to-end（theory.md Thm 5–6），指数比
  Separation.lean                -- 直接の PAC 上界（L なし），重複除去，予算つきの分離，模倣による障害
  LowerBound.lean                -- 積構造の下界（theory.md Thm 9），条件つき matching（Thm 8）
LeanStatProve/ToMathlib/
  Pinsker.lean                   -- tvDist ≤ sqrt(2 klDiv)
  TopKFinset.lean                -- 有限集合上の top-k 選択の存在と基本性質
```

blueprint には第 II 部の章を追加する（Top-$k$ Quantities / Setting 1 / Setting 2 / Setting 3 / Proofs /
Learning Rates / Success-Conditioned Teachers / High-Level Structures / Beyond the Paper）．

## II-5. マイルストーン

| # | 内容 | 担当 | 完了条件 |
|---|---|---|---|
| N0 | 準備．済: 原稿と `rebuttal/` の精読，Mathlib の調査，ラベルの衝突確認，RIKYU の接続確認．残り: blueprint の章とマクロ | 親 | — |
| N1 | `Hier/Setting/*` の定義と全主張の**文のスケルトン**（証明は `sorry`）．論点 1–13 を文に反映する | 親 | RIKYU 上で `lake build` 成功，ユーザーが定義と文を確認 |
| N2 | 変換と成功保証: Pinsker，`lem:kl-topk`（原版と改良 3 種），脱落の上界，`thm:flat-neurips`，`thm:hier-neurips`，探索完全性の具体版 | サブエージェント + RIKYU | 該当モジュール `sorry` なし |
| N3 | 構造: 証明書と $\mathrm{Unf}$，健全性，cut の族の決定数，Doob 変換，メモ化系 | 同上 | 同上 |
| N4 | 学習: ERM，有限・被覆つきクラス，事後分布のずれ，graph 予測，学習率の定理（明示的な率） | 同上（最難） | 同上 |
| N5 | 結合: end-to-end の上界，十分標本数（原版と graph 込み），指数比 | 親 + サブエージェント | `#print axioms` が標準 3 公理 |
| N6 | 改良と検証: 論点 9–11（直接の PAC 上界，重複除去，予算つきの分離），下界のテンプレート．結果から原稿への提案をまとめる | サブエージェント + RIKYU | 同上 |
| N7 | 仕上げ: blueprint（第 II 部の章），Comparator，`SUMMARY.md`・`ToDraft.md` の第 II 部 | 親 | Comparator 合格 |

N2・N3・N4 は N1 のスケルトンに対して並行に進める（ファイル集合が互いに素）．
規模の見積もり: Lean 4,000〜6,000 行（学習層が約 4 割）．

**進捗（2026-11-20）**: N1（スケルトン），N2（変換と成功保証），N5（十分標本数），N6 のうち直接の PAC 上界・
重複除去・予算の分離・標本数の分離は完了（`sorry` なし，標準 3 公理）．N3 は証明書・展開・cut の族・メモ化系が完了，
Doob 変換は未着手．N4 は有限クラスの学習率と事後分布のずれが完了，幾何的なクラスは未着手．N6 の残りは
`theory.md` Thm 8–9・Prop 7 と graph 予測つきの標本数の分離．N7 は blueprint の TeX 抽出まで（web / PDF の生成と
Comparator は未了）．現状は `SUMMARY.md` 第 II 部．

**進捗（2026-11-20，2 回目）**: 残りの形式化を進めた．N3 の Doob 変換，N4 の幾何的なクラス（単一スケールの率），
N6 の `theory.md` Thm 8–9・Prop 7，graph 予測の価格つきの分離，同変な flat 学習者への下界，一般の分布が完了．
残るのは，連鎖による率 $N^{-1/d}$，潜在 graph の EM，確率的な教師，blueprint の web / PDF 生成．

**進捗（2026-11-20，3 回目）**: 連鎖による率 $N^{-1/d}$ を証明した（`Hier/LearningChaining`）．`lean-rademacher`（FoML）を
ブランチ `v4.35.0` に移植して依存に加えた（ブランチは GitHub に push 済みで，`lakefile.toml` は git 依存．II-7 の
「FoML の移植は任意」はこれで決着）．原稿の改訂版を原稿リポジトリの `06separation/` に作成し，実験の計画を `06separation/experiments.md` に
書いた．残るのは，Lipschitz クラスでちょうど次元 $d_0$ の指数を出す多重スケールの被覆，潜在 graph の EM，確率的な教師，
blueprint の web / PDF 生成．実験は原稿リポジトリの `06separation/exp/` で段階 A から実行中．

**進捗（2026-11-21）**: 実験（S1・S2）で，状態を読む flat 学習者と階層側の差が指数ではなく多項式で出ることが分かり，
利用者の判断で多項式の分離を定理にした（`Hier/Setting/Representation`，`Hier/RepresentationSeparation`）．
状態の表現 $\varphi$ の上で同変な学習者への一般の下界，先頭 $c$ 個のゴールの窓（必要標本数は $n$ の $c$ 次の多項式），
位置つきの窓（位置をまたいで共有しない学習者は $m$ 倍を要する），暗記型学習者による上界と厳密な成功確率．
`sorry` なし，標準 3 公理，Comparator は 74 定理で合格．原稿には §6.2 として反映した（`ToDraft.md` L）．

## II-6. RIKYU の使い方（第 II 部）

2026-11-20 に確認: `./script/rikyu.sh status` で接続可，実行中のジョブと tmux セッションなし．手順と規則は
`AGENTS.md` の「RIKYU」節，アカウント固有の値と実測は `00note/rikyu.md`．第 I 部の実績から決めた運用:

- ローカルでは `lake` を回さない．`session start` → `build` / `lean` / `exec` → `session stop`．
  費用の大半はアイドル待ちなので，用が済んだらすぐ `session stop` する（放置すると 25 分後に自動終了）．
- ワーカーは `--models kimi-k3.1-pro,deepseek-v4.1-flash --parallel 6`（16 並列は HTTP 429）．スケルトンの段階では
  `--allow-sorry-deps`．ターゲットは `00note/rikyu/targets-0N.json`．`push` が送るのは commit 済みの状態だけ
  なので，投入前に commit する．
- ワーカーが落とした補題と，定義・文の設計はローカル（親とサブエージェント）で行う．
- 同じアカウントで別の作業（原稿リポジトリの `05brushup` の実験）が RIKYU を使っている．`lsp-*` 以外の
  ジョブ・tmux・ディレクトリには触れない．

| 用途 | 構成 | 回数の目安 | 1 回の最悪ケース |
|---|---|---|---|
| 定義と文のスケルトンの検査（N1） | session，1 GPU × 2 時間以内 | 1〜2 | 600 円 |
| ワーカー（N2–N4，N6） | 1 GPU × 2 時間以内，6 並列 | 3〜4 | 600 円 |
| 全体ビルド，公理，Comparator，blueprint 抽出（N5，N7） | session | 2 | 600 円 |

実績からの見込みは合計 1,500〜2,500 円（第 I 部は約 965 円）．最悪でも 600 円 × 8 回 = 4,800 円．

## II-7. 決定事項（2026-11-20 承認．推奨どおり）

1. **範囲．** 投稿版の忠実な形式化，`theory.md` の修正版（graph を含む end-to-end），`theory-simple.md` の
   最小模型の 3 つをすべて対象にする（推奨）．
2. **学習率の定理．** 明示的な定数つきの定理に置き換える（有限クラス → 被覆つき → Lipschitz・倍加次元）．
   $\Psi_d(N)$（Dudley の連鎖）は FoML の移植が要るので任意とし，N5 の後に判断する（推奨）．
3. **高位層の定義．** 「証明書の言語（DAG + 局所スクリプト + $\mathrm{Unf}$）」と「メモ化つき検証器系」の 2 つを
   定義し，N1 で定義と文を確認していただく（推奨）．
4. **改良の優先順位．** (a) top-$k$ 変換の改良（論点 1，2，7），(b) 証明書の比が解析に由来することの確定
   （論点 9，10），(c) 予算つきの分離（論点 11），(d) 制限した flat クラスに対する下界．
   N6 は (b)(c) を先に行い，(d) は結果を見て判断する（推奨）．
5. **RIKYU の費用．** 第 I 部の取り決め（最悪ケース 600 円以内の投入は確認不要）を，第 II 部の session と
   worker の両方に適用する．累計が 5,000 円を超えそうなら相談する．
6. **公開．** 第 II 部は未発表の改訂を含むので，方針が決まるまで公開リポジトリと blueprint には出さない
   （`publish-*.sh` を実行しない）．
7. **原稿への書き戻し．** 確定した指摘は `ToDraft.md` 第 II 部に置く．原稿リポジトリの `05brushup/` は別の作業が
   使っているので，こちらからは書き込まない．


## II-8. NeurIPS 2026 の decision への対応（2026-11-20 追加）

`rebuttal/neurips2026decision.pdf`（Reject．「方向は良いが，主張の範囲の見直しと再構成が必要」）を読んだ．
第 II 部は未出版なので，主結果と仮定を大きく変えてよい．投稿版の忠実な形式化（II-1 の表）は土台として残し，
**分離の本体を次の 2 つの定理に作り直す**．どちらも上界どうしの比較ではなく，下界を伴う．

- **予算の分離（再利用）．** メモ化つきの検証器系と元の系の最短証明長の差から，
  $L^*_{\mathrm{memo}}\le T<L^*_{\mathrm{flat}}$ の予算では元の系のどの方策も成功確率 0（論点 11）．学習者の内部で
  状態を同一視したりパラメータを共有したりしても，検証器の呼び出し回数は減らないので破れない．
- **標本数の分離（文脈からの切り離し）．** 同じブロックが異なる文脈（他の未解決ゴール）の下で繰り返し現れる族
  （ブロックの型 $n$ 種，1 定理に $m$ ブロック，行動 $K$ 種，教師の正解は型だけで決まる）を考える．
  完全一致でしか共有しない学習者（状態ごとに別々に学ぶ．投稿版の「各コピーを別々に学ぶ flat 学習者」を
  定式化したもの）は，未見の全体状態では当て推量しかできないので，探索予算 $B$ でも
  $\mathrm{SP}\le N/n^m+B/K$．同じ学習者をブロック局所の状態に適用すると失敗確率は $m(1-1/n)^{Nm}$ 以下．
  必要標本数は $\gtrsim n^m$ 対 $\lesssim (n/m)\log(m/\delta)$ で，$m$ について指数的に分かれる．

| decision の指摘 | 対応 | 形式化する定理 |
|---|---|---|
| 1. graph 予測器を end-to-end の閾値に入れる | 入れる．graph の選択を「1 軌跡に 1 回の決定」として同じ補題で扱う（論点 7）．分解が文から読めない場合に優位が消える条件も式で示す．観測された graph の版を先に述べる | graph 込みの上界と十分標本数，graph 予測つきの文脈分離 |
| 2. 分離の主張の範囲，指定した flat クラスへの下界 | 証明書の比は「上界の比」として述べ直し，最小模型では解析に由来することを示す（論点 9）．下界は上の 2 定理 | 直接の PAC 上界（$L$ なし），予算の分離，標本数の分離 |
| 3. 現実的な flat 共有の下で残るか | 3 つに分けて答える．完全一致の重複除去: 文脈が違えば効かず，標本数の分離が残る．明示的な DAG なしのメモ化探索: 完全なコピーでは予算の差も消える（メモ化系そのもの）．意味的な正規化（ブロック局所の状態への写像）: 階層側と同じになる | 上の 2 定理と，重複除去の補題（論点 10） |
| 探索予算と $k$・深さ・分岐の関係（Assumption 2） | 探索完全性を全探索について証明し，呼び出し回数を数える．下界には予算 $B$ と行動数 $K$ が $B/K$ として入る | 探索完全性の具体版，標本数の分離 |
| $L_{\mathrm{flat}}$ が指数的だと $\eta_{\mathrm{flat}}$ も指数的に小さい必要 | 対数損失の形（論点 2）と決定的教師では $\eta$ が不要 | top-$k$ 変換の改良 |
| 誤った DAG だと flat より悪くなりうる（査読者 p6jf） | 予算を半分ずつ使う fallback で「悪くならない」保証 | fallback の補題 |
| flat の学習則が MLE に限られる（同） | 上界は任意の方策に，下界は完全一致型のすべての学習則に適用される | 同上 |
| 成功条件づけがデータ収集のコストを隠す | 条件なしの下界（$\alpha_{\mathrm{teach}}$ 倍）を述べる．収集コスト自体は扱わない | 条件なし版 |
| 記法が重い．単純な核を先に | 最小模型（観測された証明書，有限クラス）を主にし，潜在 graph・事後分布・幾何的な学習率は付録の扱いにする | 最小模型 |
| 4. 実データでの裏づけ | 形式化の対象外（`05brushup` と実験リポジトリの担当）．形式化は測るべき量（最短証明長の比，文脈の数）を確定させる | — |

これに伴う変更:

- モジュールを追加する: `Hier/Setting/GoalSystem.lean`（ゴールの系，後ろ向きの系，メモ化系），
  `Hier/BudgetSeparation.lean`，`Hier/ContextSeparation.lean`，`Hier/MinimalModel.lean`，`Hier/Fallback.lean`．
- 優先順位を入れ替える: N2（変換と成功保証）と並行して，旧 N6 の「予算の分離」「標本数の分離」「直接の PAC 上界」を
  先に行う．潜在 graph の事後分布，幾何的な学習率，Doob 変換，`theory.md` Thm 8–9 は後回し（N4 以降）．
- 標本数の分離は，まず一様分布・決定的教師・完全一致型の学習者で証明する．一般の分布（衝突確率
  $\sum_xP(x)^2$）と，置換について同変な学習者への拡張は任意．
