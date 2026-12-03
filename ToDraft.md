# ToDraft — 原稿へ書き戻す修正・一般化

底本: `../draft-ATP-Provability-Separation/03icml2026camera/{body,appendix}.tex`（commit `002ac7d`）．
状態の凡例: **確定**（Lean の証明で確認済み）／**文で確定**（Lean の文に反映済み，証明は進行中）／**予備**（精読のみ）．
2026-11-19 時点で A，B，C，D の全項目が Lean の証明まで完了している（表の「文で確定」は「確定」と読む）．

## A. 証明の誤り・不備

| # | 箇所 | 内容 | 修正 | 状態 |
|---|---|---|---|---|
| A1 | `thm:app-occupancy` の証明 | $\mathbb P(X_{s-1}\notin\mathsf G)=\mathbb P(T_{\mathsf G}\ge s)$ を使っているが，$\mathsf G$ が吸収的でなければ偽（一度解けた後に $\mathsf G$ を出る軌道がある）． | $D_t=V_t^*-V_t^{\hat\pi}$ が $\mathsf G$ 上で $0$ であることを使い，和を初到達時刻で止める（`regret_pointwise`）．定理の文は変わらない． | 文で確定 |
| A2 | `lem:app-coverage` | 「十分小さい $r$」でしか質量下界を仮定していないのに，被覆スケール $\eta/4,\eta/2$ で使っている．$N_t$ が小さいと適用できない． | 下界が $0<r\le r_0$ で成り立つとし，$\eta_t\le 2r_0$ を仮定に加える． | 文で確定 |
| A3 | `lem:app-coverage` | 「普遍定数 $C_{\mathrm{cov}}$ を十分大きく」とあるが値が示されていない． | $C_{\mathrm{cov}}=4$ で足りる（$d_t>0$ のみ仮定）． | 文で確定 |
| A4 | `thm:app-margin` | 証明が与える定数は $C_\Delta$（$2\varepsilon\cdot C_\Delta(2\varepsilon)^\beta=C_\Delta(2\varepsilon)^{\beta+1}$）．文の $2C_\Delta$ は 2 倍緩い． | $C_\Delta$ に直す（$2C_\Delta$ 版は系）． | 文で確定 |
| A5 | `prop:overflow` | $V_B^\pi\ge V_{B,\le W}^\pi-\delta_W$ は $\delta_W$ なしで自明（打ち切りは成功軌道を減らすだけ）． | 意味のある向きは $V_{B,\le W}^\pi\ge V_B^\pi-\delta_W$．両向きを述べる． | 文で確定 |

| A6 | `thm:app-regression` の証明 | 「ネット事象」と「ラベル集中事象」の 2 つを交わらせているが，$|h(Z_i)-Q(Z_i)|\le\|h-Q\|_{L_\infty(\mathcal C)}$ と Lipschitz 性の適用にはクエリ点が $\mathcal C_t$ に入ることが必要． | 第 3 の事象「すべてのクエリ点が $\mathcal C_t$ に入る」（$q_t(\mathcal C_t^c)=0$ より確率 1）を明示する．定数は変わらない． | 確定 |
| A7 | `thm:app-regression` の証明 | 「クエリ点で条件づけた Hoeffding」は事象 $\{|\bar Y-Q(Z)|>\alpha\}$ の可測性を要するが，$Q$ は（可測とは限らない）$\mathcal C_t$ 上で Lipschitz としか仮定されていない． | $Q|_{\mathcal C_t}$ を全体へ Lipschitz 拡張（McShane）して可測にし，$\{Z\notin\mathcal C_t\}$ を零集合として捨てる．仮定の追加は不要． | 確定 |
| A8 | `thm:app-occupancy` の証明 | Bellman の上限は $\mathcal A$ 全体で取るのに対し，一歩補題が制御するのは候補集合 $\mathcal C_t$ 内の行動だけ．両者をつなぐのが候補保持条件であることが証明中で明示されていない． | 「貪欲性 + 誤差評価 + 候補保持 ⇒ すべての行動 $a\in\mathcal A$ について $Q_t^*(x,a)-Q_t^*(x,\hat\pi_t(x))\le 2\varepsilon_t$」を補題として立てる（`onestep_regret_le`）． | 確定 |
| A9 | `prop:app-bellman` の証明 | $\xi$-最適行動と「最適な継続方策」を使うが，最適方策の存在と $V^*=\sup_\pi V^\pi$ を前提にしており循環ぎみ． | $V_t^*$ を到達可能性の指示関数として定義すれば場合分けだけで示せる．$\sup_\pi$ との一致と最適方策の存在は別の定理（`vstar_eq_iSup_vpi`，`exists_optimal_policy`）．$\mathcal A=\emptyset$ の扱い（後者には $\mathcal A\neq\emptyset$ が必要）も明示する． | 確定 |

## B. 仮定の明確化（文として書かれていない前提）

| # | 箇所 | 内容 | 状態 |
|---|---|---|---|
| B1 | `ass:main` (4) | 「$m_t$ 個の条件つき独立なラベル」の正確な意味: クエリ点からラベルベクトルへの Markov 核 $K_t$ で，各 $z\in\mathcal C_t$ について座標が $K_t(z)$ の下で独立・$[0,1]$ 値・平均 $Q(z)$．サンプルの法則は $(q_t\otimes K_t)^{\otimes N_t}$． | 文で確定 |
| B2 | `ass:main` (5) | minimax 回帰の argmin は一般には存在しない．$\xi_t$-近似最小化元で述べる（本文 remark と整合，$\xi_t$ が $\varepsilon_t$ に加わる）． | 文で確定 |
| B3 | `thm:main` | 「確率 $1-\sum\delta_t$ 以上で」: 推定量のサンプルへの可測な依存を仮定しないため，「悪い事象の外測度が $\sum\delta_t$ 以下で，その外ではすべての近似最小化元とすべての貪欲方策について不等式が成立」という形にする．深さ間の独立性は不要． | 文で確定 |
| B4 | `thm:main` | 貪欲方策 $\hat\pi_t$ の可測性（argmax の可測選択）が必要．$F$，$\mathsf G$ の可測性，$\{\mathrm{Prov}_B\}$ の可測性も必要（後者は $\mathcal A$ が可算，または $\mathcal A$ コンパクト・$F$ 連続・$\mathsf G$ 閉なら成立）． | 文で確定 |
| B5 | `ass:main` (1) | 「relevant state」の定義: $q_0$-a.e. の初期状態について，解ける前に訪れる状態 $X_{s-1}$（$T_{\mathsf G}\ge s$）と残り地平 $t=B-s+1$． | 文で確定 |
| B6 | `thm:app-margin` | $\Delta_t$ の定義: 候補集合上の最良値と「それより真に小さい値の上限」との差（真に劣る候補がなければ $+\infty$）．「同点なら $0$」という読み方よりも条件が弱く，定理は強くなる． | 文で確定 |
| B7 | `ass:main` (1) | $\mathcal C_t$ のコンパクト性は回帰・被覆の議論には不要（質量下界から全有界性が従う）．貪欲 argmax の存在にのみ使う． | 文で確定 |
| B9 | `thm:app-margin` | $\varepsilon_t\ge 0$ が必要（$u=2\varepsilon_t\ge 0$ でマージン条件を使う）．有効な深さモデルでは自動的に成り立つ（`eps_nonneg_of_valid`）．また $\{\Delta_t\le u\}$ の可測性は仮定しなくてよい（可測包で置き換える）． | 確定 |
| B8 | 本文 Sec. 2 | $V_B^*:=\sup_\pi V_B^\pi$ の方策クラス．決定的 Markov 方策の上限として成立し（`vstar_eq_iSup_vpi`），ランダム化 Markov 方策でも超えない（`vrand_le_vstar`）． | 文で確定 |

## C. 決定的設定に固有の退化（論文の主張は正しいが，より強いことが言える）

遷移が決定的で $V^*$ が最適値なので $Q_t^*\in\{0,1\}$．その帰結:

| # | 内容 | 状態 |
|---|---|---|
| C1 | **誤差 $1/2$ 未満なら厳密に最適.** $\varepsilon_t<1/2$ なら貪欲選択は $Q_t^*$ の順位を変えないので，その深さのリグレットは $0$．全深さで $\varepsilon_t<1/2$ なら $\mathrm{SP}_B^{\hat\pi}(q_0)=\mathrm{SP}_B^*(q_0)$（`exact_recovery`，論文にない結果）．主定理の線形項 $2\sum_s\mathbb P(T\ge s)\varepsilon_{B-s+1}$ は $\sum_s\mathbb P(T\ge s)\mathbf 1[\varepsilon_{B-s+1}\ge 1/2]$ に改善される． | 文で確定 |
| C2 | **マージン条件は常に成立.** $\Delta_t\in\{1,\infty\}$ なので，任意の $\beta\ge 0$ について $C_\Delta=1$ でマージン条件が成り立つ．C1 はその $\beta\to\infty$ 極限（`marginCondition_qstar`，`prop:margin-automatic`）． | 確定 |
| C3 | **rollout-noise 項は不要.** 2 値ラベルで $\mathbb E[Y\mid X,A]=Q_t^*\in\{0,1\}$ なら $Y=Q_t^*$ a.s.．Hoeffding 項 $2\sqrt{\log(4N_t/\delta_t)/(2m_t)}$ は（正しいが）$0$ に置き換えられ，$m_t=1$ で足りる（`IsLabelKernel.ae_eq_of_binary`，`uniform_regression_noiseless`）．失敗確率の配分が 3 事象から 2 事象に減るので，対数項も $\log(4N_t/\delta_t)$ から $\log(2N_t/\delta_t)$ になる．C1 と合わせた主定理の強化版が `main_theorem_exact`（`thm:main-exact`）． | 確定 |
| C4 | **Lipschitz 性は分離条件.** $\{0,1\}$ 値の $Q_t^*$ が $\mathcal C_t$ 上 $L_{Q,t}$-Lipschitz であることは，成功領域と失敗領域が $1/L_{Q,t}$ 以上離れていることと同値（`lipschitzOnWith_binary_iff`，`prop:lipschitz-binary`）． | 確定 |
| C5 | **Bellman 最大化元の存在にコンパクト性は不要.** $\{0,1\}$ 値なので $\mathcal A\neq\emptyset$ なら常に上限は達成される（`exists_bellman_maximizer`）． | 文で確定 |

これらの退化は，ラベルが「最適方策の下での成功」ではなく確率的な rollout 方策の成功（$Q^{\mu}_t\in[0,1]$）である場合や遷移が確率的な場合には起きない．回帰層（`thm:app-regression`）は一般の目標関数 $Q:\mathcal C\to[0,1]$ について形式化してあるので，その場合にもそのまま使える．

## D. 論文を超える一般化（Lean で証明済み，原稿に加える候補）

C の退化を避けるには，目標を $Q_t^*$ から「データを生成する方策の行動価値」に替えればよい．Lean ではリグレット解析を一般の参照値 $W$ について書き直し，主定理をその特殊化として得た（`LeanStatProve/Regret/General.lean`，`Rollout.lean`）．

| # | 内容 | 状態 |
|---|---|---|
| D1 | **参照値 $W$ に対する占有測度つき下界**（`value_bound`，`thm:value-bound`）．$W_t\le 1$（$\mathsf G$ 上），$W_0\le 0$（$\mathsf G$ の外）で，relevant state 上で $\hat\pi_t$ が $\widehat Q_t$ の貪欲行動，$|\widehat Q_t-Q^W_t|\le\varepsilon_t$（$Q^W_t(x,a):=W_{t-1}(F(x,a))$），かつ $W_t(x)\le\max_{a\in\mathcal C_t(x)}Q_t^W(x,a)+\eta_t$ なら $\mathrm{SP}_B^{\hat\pi}(q_0)\ge\mathbb E_{q_0}[W_B]-\sum_s\mathbb P(T_{\mathsf G}\ge s)(2\varepsilon_{B-s+1}+\eta_{B-s+1})$．$W=V^*$ が論文の `thm:app-occupancy`． | 確定 |
| D2 | **$\eta_t$-最適な候補保持**（`occupancy_bound_approx_retention`，`thm:occupancy-eta`）．Assumption 1 の後の remark（候補集合が最適行動を $\eta_t$ の誤差で含む場合）を定理にしたもの．ただし決定的設定では $Q_t^*\in\{0,1\}$ なので $\eta_t<1$ は厳密な保持と同じで，意味があるのは D1 の一般形． | 確定 |
| D3 | **参照値に対する高速レート**（`value_bound_margin`，`thm:value-bound-margin`）．$Q^W$ のギャップに対するマージン条件の下で $\mathrm{SP}_B^{\hat\pi}\ge\mathbb E[W_B]-C_\Delta\sum_s\mathbb P(T_{\mathsf G}\ge s)(2\varepsilon_{B-s+1})^{\beta+1}$．$Q^\mu_t\in[0,1]$ ではマージン条件は自明でなくなる（C2 と対照的）． | 確定 |
| D4 | **近似方策改善**（`policy_improvement_bound`，`thm:rollout-occupancy`）．ランダム化 Markov 方策 $\mu$ の値 $V^\mu_t$ を参照値にとると，$\mu_t(\cdot\mid x)$ が候補行動に集中していれば $\eta_t=0$ で D1 が使え，$\mathrm{SP}_B^{\hat\pi}(q_0)\ge\mathrm{SP}_B^{\mu}(q_0)-2\sum_s\mathbb P^{\hat\pi}(T_{\mathsf G}\ge s)\varepsilon_{B-s+1}$．候補保持（Bellman 最適行動が候補に入る）という検証しにくい仮定が，「候補集合が $\mu$ の台を含む」という構成的に満たせる仮定に置き換わる． | 確定 |
| D5 | **rollout ラベルでの主定理**（`main_theorem_rollout`，`thm:main-rollout`）．Assumption 1 の目標を $Q^\mu_t\in[0,1]$（ラベルは $\mu$ の実際の rollout の成否でよい）に替えると，確率 $1-\sum_t\delta_t$ 以上で $\mathrm{SP}_B^{\hat\pi}(q_0)\ge\mathrm{SP}_B^{\mu}(q_0)-2\sum_s\mathbb P^{\hat\pi}(T_{\mathsf G}\ge s)\varepsilon_{B-s+1}$．ここでは rollout-noise 項が本当に必要になり，論文の $\varepsilon_t$ の 3 項がすべて意味を持つ．論文の主定理はオラクルラベル（$\mu$ が最適方策）の場合に当たる． | 確定 |

原稿への提案: (i) 主定理を D5 の形（「学習した証明器は rollout 方策を下回らない」）で述べ，$Q_t^*$ 版を系とする．(ii) $Q_t^*$ 版については C1–C3 により「$\varepsilon^\circ_t<1/2$ なら厳密に最適」まで言えることを明記する．(iii) 反復（$\mu\leftarrow\hat\pi$）による方策反復の解析は D4 の繰り返しで得られる（未形式化）．

---

# 第 II 部 — `04neurips2026exp`（階層的な証明器）へ書き戻す修正・改良

底本: `../draft-ATP-Provability-Separation/04neurips2026exp/{body,supp-*}.tex`，`code/example-cut.tex`（commit `72e4533`）．
`rebuttal/neurips2026decision.pdf` の指摘への対応は `PLAN.md` §II-8．
状態の凡例: **確定**（Lean の証明で確認済み）／**予備**（精読のみ）．2026-11-20 時点で，下の「確定」はすべて
`sorry` なし・標準 3 公理で証明済み（RIKYU 上の `lake build` と `#print axioms` で確認）．
Lean の名前は `LeanStatProve/Hier/` 以下．

## E. 証明の誤り・不備

| # | 箇所 | 内容 | 修正 | 状態 |
|---|---|---|---|---|
| E1 | `sec:example-cut`，`ex:two-m` | 「cut-free の証明は $\pi_Y$ を $2^d$ 回複製しなければならない」は，例の sequent 計算（$\to L$ は $\Gamma$ の含意を消費しない）では成り立たない．先に $\to L$ を $\ell$ 回適用して $B$ を文脈に入れれば，cut なしで長さ $O(\ell+2^d)$ の証明がある． | 低位の系を後ろ向き（goal-directed）の系に固定する．そこでは証明が一意で，最短証明長がちょうど $2^d\ell+2^d-1$ になる（`cut_flat_reach_iff`，`cut_flat_lstar`）．「複製が強制される」のは後ろ向きの系か正規形の証明項で測る場合，と明記する． | 確定 |
| E2 | `thm:flat-geom-neurips`，`thm:hier-geom-neurips`，`thm:graph-pred-neurips`，`prop:geom-random-denom` | $O(\cdot)$，$\simeq$，「polylog を除いて」で述べられ，証明は概略．(a) ERM の目的関数の分母 $\sum_nL_n$ は方策によらないので，分母の集中（とそのための標本数の条件）は不要．(b) 軌跡は i.i.d. なので sequential な対称化は不要．(c) `thm:graph-pred-neurips` に近似誤差の項がない． | 明示的な定数つきの定理に置き換える（有限クラス: `Hier/Learning.lean`．Lipschitz クラス: `Hier/LearningCover.lean`，率は単一スケールの $N^{-1/(d+2)}$）．分母の議論を削る．原稿の $N^{-1/d}$ は連鎖で証明した（J）． | 確定 |
| E3 | `def:app-hilevel-actions`，`ex:two-m` | $\operatorname{close}(v,c)$ が局所証明書全体を 1 つの行動に含み，「候補集合は有限」という共通仮定と合わない．$L_{\mathrm{hi}},L_{\mathrm{lo}}$ が例の「数え方の規約」に依存する． | 証明書を「ブロックごとの局所スクリプト」として定義し，決定数を証明書の関数として定める（`BlockCert`，`Hier/Unfold.lean`）．意味論はメモ化つきの検証器系（`GoalSystem.memo`）． | 確定 |
| E4 | `prop:doob-conditional-sampling`，`sec:setting-flat` | 成功条件つきの 1 ステップ核は残り地平に依存する（具体例: `exists_doobTeacher_time_dependent`）．「$\mathbb P$ が誘導する核 $q(\cdot\mid s)$」は，出現測度の条件つき分布として定義する必要がある． | 補題は $\mathcal D=\mathcal D_S\otimes q$ だけを使う形で述べる（`DecisionProcess.HasLaw`）．Doob 変換そのものは `Hier/Doob.lean` で証明した． | 確定 |

## F. 仮定の明確化

| # | 箇所 | 内容 | 状態 |
|---|---|---|---|
| F1 | `ass:search-complete` | 深さ $T$ の全探索については仮定ではなく定理（`reachIn_of_run`）．代わりに検証器の呼び出しが最大 $\sum_{t\le T}k^t$ 回かかる（`card_searchPaths_le`）．flat 側は $T\ge L_{\mathrm{flat}}$ が必要で，「$T$ は十分大きい」がこのコストを隠している． | 確定 |
| F2 | `ass:margin` | $u>0$ 全体で課すなら $C\ge1$ が必要．決定的教師の top-1 では自動的に成立する． | 予備 |
| F3 | `thm:sample-neurips` | $\bar N$ は上界から作った明示的な数で，比は恒等式．「comparable constants」は $c_fa_f^{p_f}\ge\rho\,c_\tau a_\tau^{p_\tau}$ という仮定として書く．訓練標本についての信頼度と目標失敗率を別の記号にする．階層側の閾値に graph の項を入れる（`hier_sufficient_samples_graph`）． | 確定 |
| F4 | `thm:flat-neurips` ほか | top-$k$ 集合の状態に関する可測性，$q\ll\pi$（$e(\pi)<\infty$），タイブレークに依らないこと（`IsTopK`）． | 確定 |
| F5 | Standing conventions | 条件なしの初期分布では下界は $\alpha_{\mathrm{teach}}$ 倍（`success_unconditional`）． | 確定 |

## G. より強い結果（論文の主張は正しいが，改良できる）

| # | 内容 | 状態 |
|---|---|---|
| G1 | **top-$k$ 補題はマージン条件なしで指数 $1/2$．** $\Pr(A\notin T_k(\pi))\le\eta+\sqrt{2e(\pi)}$（`topk_omission_sqrt`）．超過分は $\|Q-P\|_1$ 以下，という評価による．論文の指数 $\beta/(\beta+2)$ は $\beta<2$ でこれより弱い． | 確定 |
| G2 | **マージン条件の下での指数は $(\beta+1)/(\beta+2)$．** $\Pr(A\notin T_k(\pi))\le\eta+c'(C,\beta)e(\pi)^{(\beta+1)/(\beta+2)}$（`topk_omission_margin_sharp`）．十分標本数の指数 $1/(p\gamma)$ が小さくなる． | 確定 |
| G3 | **対数損失から直接．** $\Pr(A\notin T_k(\pi))\log(k+1)\le R(\pi)=\bar H+e(\pi)$（`topk_omission_logloss`）．マージン条件は不要で，$k$ への依存が出る．決定的教師なら $\eta=0$ かつ指数 1（`topk_omission_deterministic`）． | 確定 |
| G4 | **graph は 1 軌跡に 1 回の決定として同じ補題で扱える．** `ass:graph-learning` の被覆への変換を仮定しなくてよい（`hier_success_logloss`）． | 確定 |
| G5 | **fallback つきの証明器は悪くならない**（`fallback_fail_le`）．誤った graph でも，予算を半分ずつ使えば flat 以下にはならない． | 確定 |

## H. 分離の主張の作り直し（decision への対応）

| # | 内容 | 状態 |
|---|---|---|
| H1 | **証明書の比は分離の根拠にならない．** 最小模型（`rebuttal/theory-simple.md` §7.2）では，PAC 論法を「軌跡に脱落がある」という損失に直接使うと閾値は $\log(|H|/\alpha)/\delta$ で，証明書の長さによらない（`certificate_direct`）．決定ごとの率に長さを掛け戻す経路（`certificate_via_rate`）だけが $\ell$ 倍になる． | 確定 |
| H2 | **予算の分離.** メモ化つきの検証器系は元の系と同じものを証明するが（`memo_reach_of_flat_reach`，`flat_provable_of_memo_reach`），cut の族では $\ell+2d\le T<2^d\ell+2^d-1$ の予算で，元の系のどの方策も成功確率 0，メモ化系は成功する（`budget_separation`）．学習者の内部の共有では破れない下界． | 確定 |
| H3 | **標本数の分離．** ブロックが異なる文脈で繰り返し現れる族で，完全一致でしか共有しない flat 学習者は $\mathrm{SP}\le N/n^m+B/K$（`flat_exact_lower_bound`），同じ学習者をブロック局所の状態に適用すると失敗確率 $\le m(1-1/n)^{Nm}$（`hier_exact_upper_bound`）．必要標本数は $(1-\delta-B/K)n^m$ 以上と $(n/m)\log(m/\delta)$ 以下（`context_separation`）． | 確定 |

| H4 | **下界は「状態の置換について同変な」flat 学習者まで広がる．** 学習者が flat の状態を名前のない記号として扱う（置換と可換）なら，未見の状態でのリストは状態に依らない（`equivariant_blind`）．このとき，均等な規則表を固定しても，訓練データ全体に依存する学習者について $\mathrm{SP}\le N/n^m+B/K$（`equivariant_lower_bound`）．ブロック局所の学習者はこの同変性を持たない: 階層化とは，この対称性を破る事前知識を入れることである． | 確定 |
| H5 | **graph 予測の価格．** 分解が文から読めない場合，有限クラス $\mathcal G$ の graph 予測器を無矛盾に選ぶと誤りは $t+\lvert\mathcal G\rvert(1-t)^N$ 以下（`graph_pick_error_le`）．階層側の閾値は $\max\{(3/\delta)\log(3\lvert\mathcal G\rvert/\delta),\ (n/m)\log(3m/\delta)\}$，flat 側は $(1-\delta-B/K)n^m$（`graph_priced_separation`）．優位が残るのは $\log\lvert\mathcal G\rvert\ll\delta n^m$ のとき．すべての写像からなるクラスでは残らない． | 確定 |
| H6 | **一般の分布．** ブロックの型が分布 $p$ に従うとき，$n^m$ の役割を衝突確率の逆数 $(\sum_jp_j^2)^{-m}=e^{mH_2(p)}$ が果たす（`context_separation_general`，`flat_exact_threshold_renyi`）．一様分布が flat にとって最も厳しい．ブロック局所の失敗確率は欠損質量 $\sum_jp_j(1-p_j)^{Nm}$ の $m$ 倍以下で，分布によらず $N\ge n/\delta$ で足りる． | 確定 |
| H7 | **下界のテンプレート（`theory.md` Thm 8–9，Prop 7）．** 独立なゲートの下界は等号が達成される（`tensor_success_le`，`tensor_success_attained`）．閾値の比を実際の閾値の比にするには，flat の失敗確率の下界と階層の上界だけがあればよい（`matching_ratio`）．模倣は標本側の差を消すが，cut の族では再生の長さは $2^d\ell+2^d-1$ 以上のまま（`cut_simulation_budget`）． | 確定 |

### 階層型は flat に対して分離するのか（2026-11-20 の整理）

分離は起きる．ただし「どんな flat に対してか」を指定しないと定理にならない．

- **表現力の意味では起きない．** 内部で自由に計算・記憶できる flat 方策は，階層型の証明器を内部で模倣できる
  （`theory.md` Prop 7）．したがって「すべての flat に対する標本数の下界」は原理的に作れない．
- **階層型が効く理由は 2 つ**で，どちらも下界つきで証明した．(1) インタフェース: 検証器に再利用の手がなければ，
  flat はどう学習しても長い証明を実行するしかない（H2）．(2) 帰納バイアス: 部分ゴールを文脈から切り離して見ることで，
  同じブロックが別の文脈でも同じ学習問題になる．全体の状態を入力にし，文脈をまたぐ共有が保証されない学習者には，
  標本数が指数的に分かれる（H3）．
- **現実の読み方．** 全状態を見る方策は (2) のバイアスを自動的には持たないので，階層化が効く．flat 側が局所性を
  学習済みなら差は縮むが，それは「階層を内部に持っている」ということである．
- 否定されたのは，投稿版の根拠だった「上界から作った閾値の比」だけである（H1）．
- 下界の対象は「完全一致でしか共有しない学習者」（H3）から「状態の置換について同変な学習者」（H4）まで広げた．
  階層側（ブロック局所）の学習者は，この同変性を破る事前知識を持つ学習者として特徴づけられる．

## I. 形式化で分かった細部

| # | 内容 | 状態 |
|---|---|---|
| I1 | top-$k$ 補題の定数 $c(C,\beta)$ は，証明の最適化 $u=(4e/(\beta C))^{1/(\beta+2)}$ と等号で一致する（原稿の定数は正しい）．改良版の定数は $c'(C,\beta)=2^{(\beta+1)/(\beta+2)}C^{1/(\beta+2)}[(2/\beta)^{\beta/(\beta+2)}+(\beta/2)^{2/(\beta+2)}]$（`cMarginSharp`）． | 確定 |
| I2 | 3 つの脱落の評価は，点ごとの評価 $X(s)\le c_0+c_1\mathrm{KL}(s)+c_2\mathbf 1\{\Delta(s)\le u\}$ を積分して自由なパラメータを最適化するだけで得られる．積分についての Jensen・Cauchy–Schwarz・Markov は不要（`omissionProb_le_affine`）． | 確定 |
| I3 | `ceFin_eq_entFin_add_klFin`（$\mathrm{CE}=H+\mathrm{KL}$）と `massOutside_sub_le_l1` は，確率ベクトルであること（和が 1）を使わない． | 確定 |
| I4 | 実現可能な PAC 上界では $t\ge 0$ も $H\ne\emptyset$ も不要．`thm:sample-neurips` の比では $c_f,a_f>0$ は comparable の仮定から従う． | 確定 |
| I5 | 学習率の明示的な定数: 確率 $1-\alpha$ 以上で，$\xi$-近似の経験最小化元は $\mathbb E\ell_{\hat h}\le\min_h\mathbb E\ell_h+2b\sqrt{\log(2\lvert H\rvert/\alpha)/(2N)}+\xi$．$b$ は軌跡単位の損失の上界（$b=B\cdot L_{\max}$）．損失は a.e. で有界・a.e. 可測で足りる． | 確定 |
| I6 | 事後分布のずれの補題には $\nu\ll p$ が必要．平均版には KL の可積分性が必要． | 確定 |
| I7 | 高位の証明書の決定数の規約: 原稿の $L_{\mathrm{hi}}+L_{\mathrm{lo}}=(d+1)+\ell$ は「ブロック数 + 末端ブロックの低位の決定数」．階層的な表現の記号をすべて数えると $\ell+3d$（低位 $\ell+d$，呼び出し $2d$）．メモ化系の証明長は $\ell+2d$．どの規約でも比は指数的． | 確定 |
| I9 | `prop:doob-conditional-sampling` の証明は，中間状態で $h_{T-t}(s_t)=0$ となる場合を扱っていない（望遠鏡の積がその状態で割り算をする）．直前の因子が 0 になるので結論は正しい．1 文を足せばよい（`pathProb_base_le_successToGo`）．成功条件つきの核 $q_r^\star$ が残り地平 $r$ に依存する 3 状態の例がある（`exists_doobTeacher_time_dependent`）ので，本文の時間に依らない記法 $q_{\mathrm{flat}}$ などには注意書きが要る． | 確定 |
| I10 | 幾何的なクラスの学習率（`erm_excess_risk_le_lipschitz`）が実際に使うのは，表現された状態空間の 1 つのスケールでの有限ネットと，損失が表現の Lipschitz 関数で $[0,b]$ 値であることだけ．コンパクト性と倍加次元はネットの大きさを通してしか入らない．$L\ge 0$ の仮定は必要（負の $L$ では偽）．方策の対数損失への適用には，確率の下限から $L$ と $b$ を導く一歩が別に要る． | 確定 |
| I8 | 展開の枠の補題（スタックの下に別のゴールを置いても実行結果は変わらない）は，実行が失敗しない場合に限り成り立つ． | 確定 |

原稿への提案（予備）: (i) 主結果を H2・H3 の 2 つの分離（下界つき）にし，`thm:sample-neurips` は「上界から作った閾値の比較」として位置づけ直す．(ii) 成功保証は対数損失の形（G3，G4）を主にし，マージン条件つきの形は G2 の指数で述べる．(iii) 最小模型（観測された証明書，有限クラス）を本文に，潜在 graph・事後分布・幾何的な学習率は付録に．(iv) flat 側の呼び名を「完全一致でしか共有しない（occurrence-level）学習者」「メモ化なしの検証器系」と明示する．

## 原稿への反映（2026-11-20）

上の E〜I を反映した改訂版を原稿リポジトリの `06separation/`（main は `main-separation.tex`，28 ページ，本文 9 ページ）に
作成した．`04neurips2026exp/` と `code/example-cut.tex` は変更していない．変更の一覧と著者の判断が要る点は
`06separation/README.md`，実験の計画は `06separation/experiments.md`．

| 項目 | 改訂版での扱い |
|---|---|
| E1 | 付録 F（`supp-budget.tex`）: 低位の系を後ろ向きの系に固定．通常の sequent 計算では長さ $O(\ell+2^d)$ の cut-free 証明があることを明記 |
| E2，I5，I10 | 付録 D（`supp-learning.tex`）: 明示的な定数つきの命題に置き換え．分母の集中と sequential な対称化を削除．単一スケールと連鎖を区別 |
| E3，I7，I8 | 付録 H（`supp-blocks.tex`）: ブロック証明書（局所スクリプトと呼び出し）．数え方の規約は付録 F.3 |
| E4，I9 | §3.1（教師核 = 出現測度の条件つき分布），付録 I（`supp-doob.tex`）: 残り地平への依存の例，$h=0$ の場合 |
| F1 | Thm 1（探索完全性は定理，コスト $\sum_{t\le T}k^t$） |
| F2 | 付録 B の remark |
| F3，H1 | §4: 比は命題に格下げ．最小模型の命題（長さの因子は解析の経路による） |
| F4 | 付録 B.1（可測性，$q\ll\pi$，タイブレーク） |
| F5，G5 | 付録 C.3（条件なしの分布，fallback） |
| G1–G3，I1–I3 | Lem 1（3 形）．旧指数 $\beta/(\beta+2)$ は付録 B で言及 |
| G4 | Thm 3（graph は 1 回の決定） |
| H2 | §5（Thm 4・5） |
| H3，H4 | §6.1（Thm 6・7）．同変性と「対称性を破る事前知識」の議論 |
| H5 | §6.2（Thm 8） |
| H6 | §6.3（Thm 9） |
| H7 | 命題 5（模倣），付録 E（matching，独立なゲート） |
| I4，I6 | 付録 D・E の仮定に反映 |

改訂版で新たに書いたが Lean に無いもの: remark，明示的な上界から読み取った漸近的な率，付録 F.3 の sequent 計算の議論
（`supp-lean.tex` に明記）．連鎖の率（`prop:erm-chaining`）は下の J．

## J. 連鎖による学習率（lean-rademacher の利用）

`lean-rademacher`（FoML）の Dudley の entropy 積分・対称化・McDiarmid を使う．FoML は Lean v4.32.0 だったので，
ブランチ `v4.35.0` を切って移植した（コミット `91fa9bc`，GitHub に push 済み．本ライブラリは git 依存で参照）．
原稿の命題は「あらゆるスケール $x$ で sup ノルムの被覆が $\exp((A/x)^d)$ 個以下」という仮定で述べた．

| # | 内容 | 状態 |
|---|---|---|
| J1 | **連鎖の率．** $\lvert\ell_h\rvert\le b$，各 $\ell_h$ は可測，あらゆる $x\in(0,b]$ で sup ノルムの $x$-被覆（中心は任意の関数）が $\exp((A/x)^d)$ 個以下，$d>2$，$N>(4A/b)^d$ とする．確率 $1-\alpha$ 以上で $\sup_h\lvert\widehat R_N(h)-R(h)\rvert\le(16+\frac{96}{d-2})A\,N^{-1/d}+\bigl(12b\sqrt{\log 2}+3b\sqrt{2\log(2/\alpha)}\bigr)/\sqrt N$．$\xi$-近似の経験最小化元の超過リスクはその 2 倍 $+\xi$ 以下（`uniform_deviation_chaining`，`erm_excess_risk_le_chaining`）．原稿の命題 `prop:erm-chaining` の定数と一致． | 確定 |
| J2 | 仮説クラスに位相や可分性の仮定は要らない．被覆から sup ノルムで稠密な可算部分族が取れ，FoML の定理はその列（離散位相の $\mathbb N$）に適用して一様近似で全体に移す．外部被覆から内部被覆（中心がクラスの元，開球）への変換で $A$ が $2A$ になる． | 確定 |
| J3 | **Lipschitz クラスでは対数因子が残る．** `exists_lipschitz_cover` の格子被覆の entropy は $(2LD/x)^{d_0}\log(4b/x)$ 程度で，多項式 entropy の仮定を満たすのは $d>d_0$ のときだけ．したがって得られるのは「$d>\max\{d_0,2\}$ なる任意の $d$ で $N^{-1/d}$」（`erm_excess_risk_le_lipschitz_chaining`）．ちょうど $d_0$ にするには，入れ子のネットに沿った多重スケールの被覆（増分を 1 点あたり $O(1)$ 通りで符号化）が要る．未形式化． | 確定（指数ちょうどは未着手） |
| J4 | FoML の移植で文が変わったのは 1 か所: Mathlib から PMF としての `PMF.uniformOfFintype` が無くなったので，FoML に `uniformPMF` を置き，`signVecPMF` と `ProbabilityTheory.measure_eq` をそれで書き直した． | 確定 |

## K. 実験（S0・S1・R1）から原稿に書き戻す点（2026-11-20）

実験のコードと結果は原稿リポジトリの `06separation/exp/`（`README.md` に数値）．

| # | 内容 | 原稿での扱い |
|---|---|---|
| K1 | **S1: 全状態を入力にする MLP・Transformer は，規則表の族でブロック局所の学習者と同じ標本数で学習する**（文脈指数 $\alpha\approx-0.1$．完全一致と状態ごとの埋め込みだけが $\alpha\approx1$）．注目位置を印で与えると 4〜6 倍要るが，$m$ には依存しない | 標本数の分離（Thm 6・7）は「状態の表現についての分離」と明記する．「flat 証明器は指数的に多くの標本を要する」と読める文を abstract・導入・結論から除く．§6 の「escapes the bound」の段落に実験結果を引く |
| K2 | S0: 一様分布では両定理ともほぼ等号（flat の実測は下界の 2.7〜4.2 倍，ブロック局所は十分条件の 0.6〜0.9 倍） | 付録の図 |
| K3 | S0: Zipf 分布では下界 $e^{mH_2}$ は成り立つがきつくない（高い成功率に要る数はまれな定理が決める） | Thm 9 のあとの文「replaced by the inverse collision probability」に「下界として」と限定を入れる |
| K4 | S0: 最小模型で，実際に要る証明書の数は長さ $\ell$ によらず，union bound の経路だけが $\ell$ 倍になる（37 対 $76\ell$） | §4 の命題の図示（付録） |
| K5 | **R1: 実コーパス（Mathlib，Navier–Stokes）のタクティクの状態はもともと 1 ゴール**（複数ゴールは 0.33%，0.07%）．暗記型の検索では，結論だけに正規化しても 78% 以上のテスト状態が未見 | 規則表の族を「実際の証明器のモデル」として書かない．§6 の動機づけ（"the same block occurs in many different contexts"）は族の性質として述べ，実データでは文脈は他のゴールではなく局所文脈（仮定と名前）にあること，文字どおりの再出現は少ないことを限界の節に書く |
| K6 | **S2: 分解が隠れている族では，差は $m$ の多項式で開く．** 階層側（Thm 8 の学習者）は鍵を 1〜8 個の文で特定し，必要標本数は $m$ とともに減る（$m^{-0.7}$〜$m^{-0.9}$）．flat なネットワークは $n^m$ には従わない（最大 2,337 対 下界 $9\times10^8$）が，階層側にも追いつかない: MLP は $m^{1.5}$〜$m^{1.7}$（$m=5$ で 44〜73 倍），Transformer は符号が位置によらなければ $m$ にほぼよらず（2〜8 倍），位置ごとの換字があると $m^{0.5}$〜$m^{0.7}$（$m=5$ で 8〜22 倍）．Thm 8 の十分条件 $\frac3\delta\log\frac{3\lvert\mathcal G\rvert}\delta$ はこのクラスでは 2 桁ゆるい（文 1 個が鍵を $mc$ か所で検査する） | §7 に段落と図，付録に表．§8 と abstract で「不透明な表現には指数的，状態を読む学習者には多項式的な分離」と書く |
| K7 | B1: cut の族を LLM 証明器 3 種に解かせると，再利用なしで検証できた証明（134 個）はすべてちょうど $2^d(\ell+1)-1$ 手で，出力 4,096 トークンでは flat の証明が 256 手以上の例は 0/54（再利用ありは 18/54）．失敗は再利用ありも含めて 5 件を除きすべて出力上限での打ち切り．864 試行（1 回目は制限時間で 507 試行．2026-11-21 に続きを取って完了） | 付録に例示として 1 節（表と図）．鋭い閾値は示していないことを明記．第 3 版で 864 試行の数値に差し替えた |

### K の原稿への反映（2026-11-21）

著者の判断（2026-11-21）: **標本数の分離は主要な学びとして残す．** 学習理論の関心は標本数にあるので，指数的でなく
多項式同士（あるいは定数倍）の分離であっても主結果に位置づける．予算の分離と並べて 2 本立てのままにし，
標本数の分離には対象（状態の表現）を明記する．段階 D の実験（S2 を絞った形，B1）も実行した（K6，K7）．

改訂版の第 2 版（原稿リポジトリ `06separation/`，コミット `9179066`・`cc6a278`，37 ページ）での扱い:

| 項目 | 第 2 版での扱い |
|---|---|
| K1 | 題名の副題を “Separations in Verifier Calls and in Sample Size” に変更．abstract・§1・§6・§8・Limitations・付録 K.1 で「状態の表現についての分離」と明記し，「flat なアーキテクチャは指数的に多くの標本を要する」と読める文を除いた．§1 に段落 “Which learners are in the class?”，§7 “Experiments” を新設，§6 の「escapes the bound」の段落から実験を引いた |
| K2，K4 | 付録 “Experiments: Details and Further Results” の図（理論曲線，最小模型） |
| K3 | Thm 9 のあとに「下界として」「偏った分布ではきつくない」を追記 |
| K5 | §6.1 に「族は証明コーパスのモデルではない」，§7 “Two Lean corpora”，§8 “Limits”，Limitations，付録 J.4 |
| K6 | §7 “A hidden decomposition”（図），付録の表．§8 に段落 “What the sample separation says, and to whom”（不透明な表現: 指数的．分解を学習する表現: $m$ の多項式倍．印つき: 定数倍．定位置: 差なし） |
| K7 | 付録 “The cut family and language-model provers” |

残っている判断（`06separation/README.md`「第 2 版」）のうち，2026-11-21 の利用者の回答で決まったもの: 本文の長さは投稿先が
決まるまで気にしない．B1 は残りの試行を取る（完了．K7 を更新した）．多項式の分離は定理にする（下の L）．第 I 部
（A〜D，`03icml2026camera` への書き戻し）は当座は不要．残っているのは 2 番目のコーパスの引用だけ．

## L. 表現の階層: 多項式の分離を定理にする（2026-11-21）

S1・S2 の実験で，状態を読む flat 学習者と階層側の差は指数ではなく多項式で出た（K1，K6）．これを定理にした．
Lean は `Hier/Setting/Representation`（定義）と `Hier/RepresentationSeparation`（42 定理，`sorry` なし，標準 3 公理，
Comparator 5 定理）．

設定: 状態の**表現** $\varphi$（flat 状態の関数）を固定する．表現の上の学習者は，訓練の組 $(\varphi(z),a)$ と問い合わせ
$\varphi(z)$ だけを見て，$\varphi$ の値の置換について同変（値を不透明なトークンとして扱う）．$\varphi=\mathrm{id}$ が Thm 6(ii)．

| # | 内容 | 原稿での扱い |
|---|---|---|
| L1 | **一般の下界**（`rep_equivariant_lower_bound`）: 均等な規則表について $\mathrm{SP}\le\Pr(\varphi(x)\text{ が訓練状態の表現に現れる})+B/K$．Thm 6(ii) の証明の「初期状態が訓練に現れる」を「初期状態の表現が訓練に現れる」に替えるだけ | 付録 G.5 の Proposition（`prop:rep-lower`） |
| L2 | **窓**（`window_separation`）: 先頭 $c$ 個のゴールの窓 $W_c$（$1\le c\le m$）の上の同変な学習者は $N(m-c+1)\ge(1-\delta-B/K)\,n^c$ を要し，暗記型学習者は $N\ge n^c\log\frac m\delta$ で足りる．必要標本数は $n$ の $c$ 次の多項式で，$c$ は表現が切り分けないゴールの数．$c=m$ が Thm 6，$c=1$ が Thm 7 | §6.4 の Theorem 10（`thm:window`）．$c<c'$ の比較は多項式同士の分離（$n^c$ 対 $n^{c'}$）で，指数的な分離は $c$ が $m$ とともに増える場合 |
| L3 | **位置の共有**（`position_sharing_separation`）: 位置つきの窓 $W^{\mathrm{pos}}_c=(\lvert z\rvert,W_c(z))$ では $N\ge(1-\delta-B/K)\,n^c$ が必要．$c=1$ では，（位置，注目ブロック）を見る学習者は $n$ 個程度，注目ブロックだけを見て位置をまたいで共有する学習者は $\frac nm\log\frac m\delta$ 個で足りる．差は $m$ 倍（対数を除く）で，両側とも対数を除いてきつい | §6.4 の Corollary 1（`cor:position-sharing`）．$m$ についての多項式の分離．S2 で測った差がこれに当たる |
| L4 | **厳密式**（`posWindow_one_mem_success`）: （位置，注目ブロック）の暗記型学習者の成功確率はちょうど $(1-(1-1/n)^N)^m$．成功率 0.9 の閾値は $\log(1-0.9^{1/m})/\log(1-1/n)$（$n=16$: 36〜60，$n=64$: 146〜246） | 付録 G.5 の式，S2 の図の一点鎖線と付録の表の行．$m\ge2$ で Transformer はこの 0.5〜1.3 倍（符号が共通），1.2〜3.0 倍（位置ごとの換字），MLP は 2.7〜10 倍 |
| L5 | 暗記型学習者は，問い合わせた値に記録された行動が一致しているときだけそれを返す（食い違えば空リスト）と定義した．任意のデータでリスト長 $\le1$ になり，同変な学習者のクラス（$B=1$）に入る．表現が先頭のゴールを決めれば，成功 ⇔ 証明の全状態の表現が訓練に現れる（`repLearnerSucc_memLearner_iff`） | 付録 L の “Differences” (vii) |
| L6 | $2\le c<m$ では窓の上下界に $(m-c+1)\log\frac m\delta$ の開きが残る．上界は同じ位置の窓しか数えていない．互いに素な $\lfloor m/c\rfloor$ 個の窓を数えれば $m$ への依存は改善できる（未証明） | 付録 G.5 の注意．$n$ の次数 $c$ は上下で一致している |

原稿（第 3 版）での変更は原稿リポジトリの `06separation/README.md`「第 3 版」．定理番号は変えていない（Thm 8 = graph の価格，
Thm 9 = 一般の分布，新しい定理は Thm 10 と Cor 1）．
