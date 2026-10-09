# 最新PDFのTheorem 1・2を証明するためのフィードバック

## 1. 基準と結論

今回の基準原稿は、最新添付 `main (3).pdf` です。21ページで、タイトルは *No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels* です。

PDFのSHA-256は `9a1dd2d94e8b6fdf31a9c1073a3e967e9fed25a81308749589e4af66bea011ef`。

完成対象は6ページのTheorem 1、8ページのTheorem 2、およびその数学的意味を支えるAppendix A・Bです。具体的な数値ベンチマークの形式化は今回の条件に含めません。

最優先の作業は、式(B5)の原稿固有のtail関数を既存の一般UVライブラリへ接続し、一般のr(x)に対して独立BD境界問題の存在・一意性・共分散同定を結合することです。Theorem 2の結論からBD同定を外す変更は、このPDFへの対応にはなりません。

GitHub側は `IKEDAKAZUKI/Inflation`、`formalize/unified-manuscript`、コミット `216f75e5451e9dc735e04358d14f23c464180568` を再確認しました。主要ソースの型と証明を確認しています。このレビュー環境にはLeanとlakeがなく、新規ビルド・カーネル再検査は行っていません。GitHubへのpush、CI起動、原稿の変更も行っていません。

## 2. PDFに対応する厳密な完成条件

Theorem 1は、物理的な一モードGaussianチャネルについて、τ=detX≤0から実際のentanglement-breaking性を導く命題です。τ=0を含みます。[PDF p.6]

Theorem 2は次の内容を含みます。[PDF p.8, Eqs.(45)–(47)]

| 項目 | 必要な内容 |
|---|---|
| 動力学 | 元のシンプレクティック系と同じraw生成子 |
| 結合 | 一般のr(x)→r∞≠0 |
| 誤差 | 式(B5)のεUVと式(B14)のmultiplier仮定 |
| 周期 | T=2π/|r∞|、準備スケールx0の対数に対する周期 |
| チャネル | 固定された同じ環境のτとdetYの定量的周期差 |
| 正則層 | detYの代わりにy=√detYを使う評価 |
| 状態 | 任意のεin→0を満たす共分散族の定量的収束 |
| 同定 | 極限がunique coupled Bunch–Davies covarianceであること |
| 定数 | C、Cσが準備スケールx0に依存しないこと |

共分散族Σin(x0)とチャネルを定義する固定環境σEは独立のデータです。両者は同じpropagatorを共有します。Σinの環境ブロックが固定σEに常に等しいという条件を追加すると、非真空の固定環境についてΣin→I4/2と両立しなくなります。この余分な準備条件を付けないでください。

「symplectic dynamics」に含めるODEの正則性は明文化する必要があります。既存Leanの局所可積分生成子、局所絶対連続な解、a.e.のODEという枠組みが利用できます。これは原稿の暗黙の解析的設定を明示する工程です。係数を一律C¹へ制限する必要はありません。

## 3. 既存の証明を維持してよい部分

`Mukanov/Bosonic/ActualPhaseConjugatingEB.lean` の `actual_phase_conjugating_eb` と `original_nonpositive_response_all_reference_separable` は、実際のチャネルと全参照・全入力の分離可能性を結んでいます。rank-zeroと非零rank-oneのτ=0境界も扱います。Theorem 1はこの型を独立仕様へ接続してください。

`Mukanov/Persistent/L1UVCompletion.lean` の `uv_L1_global_state_channel` は、一般UV仮定から同じ大域基本行列を構成し、定量的共分散収束と固定環境の周期差評価を結論します。同ファイルの `uv_L1_normalized_global_unique` は、独立な正規化解の一意性に使えます。

`Mukanov/Persistent/UVStateChannelCompletion.lean` の `raw_channel_periodic_of_tail` は、局所自由回転を除いた比較と、同じ一環境モードについてのdetY・yの評価を持ちます。証明を新しく作り直すより、PDFの最終型へ接続することを優先してください。

これらは今回読んだソースの構造に関する評価です。新しいPDF対応の集約定理がコンパイル済みという意味ではありません。

## 4. 第一の重要課題　式(B5)を正確に接続する

原稿では

\[
P(z)=\lim_{R\to\infty}\int_z^R K_{\rm osc}^{\rm rot}(u)\,du,
\quad
\epsilon_{\rm osc}(t)=\sup_{z\ge t}\|P(z)\|_2
\]

と定義します。εremとεturnも、明示された非負被積分関数のtail積分です。[PDF p.15, Eqs.(B5),(B13)]

現在の `UVKernelData` では三つのεがデータフィールドで、`UVHypotheses` はそれらに上界条件を課しています。この一般化は有用です。ただし原稿の式(45)へ戻すには、exact tailsで具体化する接続定理、またはライブラリの上界をPDFのtailの定数倍で抑える定理が必要です。

例えば `εPDF≤εlibrary` と `error≤C εlibrary` だけでは、`error≤C' εPDF` は得られません。この方向を監査してください。

上限集合の非空性、有界性、tailの非負性と単調性を扱い、εUV→0から各成分の収束を導きます。条件収束する振動積分は有限区間積分の極限として扱います。非可積分時に0となるmathlibのBochner積分で、広義積分を置き換えないでください。

## 5. 第二の重要課題　一般のr(x)に対する独立BD同定

最新PDFのTheorem 2は一般のr(x)を許し、同じ定理の中でBD共分散へ同定します。一方、Appendix BのBD説明は、Eq.(38)の明示的MS生成子の正周波数モードから始まります。[PDF p.8およびp.17, Eqs.(B32)–(B38)]

一般版では、複素4×2モードMについて、元のraw ODEと

\[
[U_0(x)U_{\rm BS}(x)]^{-1}M(x)\to F_+
\]

を条件とする独立の境界述語を定義します。この述語の中に、M=WF+やσBD=WWᵀ/2を前提として入れないでください。

構成済みWからM=WF+で存在を証明し、任意の独立候補をmodeRealificationで実数化します。実数化した候補はWと同じODEと正規化を満たすので、既存の `uv_L1_normalized_global_unique` を適用できます。その後 `modes_reconstruct` でM=WF+を導き、

\[
\operatorname{Re}(MM^\dagger)=\tfrac12WW^T
\]

を結論します。これが原稿のunique coupled BD covarianceの意味を閉じます。

現在の `PositiveFrequencyBoundary` は各点での微分を使うので、一般UVの局所絶対連続・a.e. ODEに対応する版を用意すると整合します。同等の一般版が既にあれば、それを最終入口へ抽出してください。今回確認した入口だけから、リポジトリ全体に当該定理が存在しないとは断定していません。

## 6. 式(47)の直接的な評価

Q(t)=U0(t)UBS(t)、H_t=F(t)^{-1}とします。Qの直交性によって

\[
Q(t)^T\Sigma(t)Q(t)=I_4/2+\Delta_t,
\qquad\|\Delta_t\|_2\le\epsilon_{\rm in}(t).
\]

同じWとSについて

\[
\sigma(x,t)=W(x)H_t(I_4/2+\Delta_t)H_t^TW(x)^T.
\]

BD同定後、H_tの逆行列誤差を使うと

\[
\|\sigma(x,t)-\sigma_{\rm BD}(x)\|_2
\le\|W(x)\|_2^2
\left[\tfrac12\|H_t-I\|_2(\|H_t\|_2+1)+\|H_t\|_2^2\epsilon_{\rm in}(t)\right].
\]

十分大きいtで‖H_t‖≤2、‖H_t−I‖≤D(εosc+εrem)とすれば式(47)になります。ここに具体的なベンチマーク値は不要です。共分散収束が今回の対象なので、任意密度演算子のtrace-norm収束を追加の完了条件にする必要もありません。[PDF p.16, Eqs.(B20)–(B26)]

## 7. 式(45)では、回転を除いた行列の符号反転を比較する

原稿の周期はT=2π/|r∞|です。t+=te^Tについて

\[
|\Theta(t_+)-\Theta(t)-\pi\operatorname{sgn}(r_\infty)|
\le\tfrac12\epsilon_{\rm turn}(t).
\]

一周期でbeam splitter回転は−I4に近づきます。[PDF p.16, Eq.(B24)]

比較すべき行列は

\[
\mathcal S_x(t)=S(x,t)U_0(t)=W(x)F(t)^{-1}U_{\rm BS}(t)^{-1}.
\]

この行列について、\(\mathcal S_x(t_+)+\mathcal S_x(t)\) のノルムを小さくします。raw propagator自身の周期性を仮定しないでください。自由回転はUV極限でも残り得ます。

2×2行列ではdet(−A)=detAなので、符号反転からτの周期差評価へ移れます。さらに同じ固定一モード環境について

\[
\det Y=\det\sigma_E(1-\tau)^2,
\qquad y=\sqrt{\det\sigma_E}|1-\tau|
\]

を使えば、detYとyも評価できます。[PDF pp.6,16, Eqs.(32),(B24)]

非等方なσEを固定すると、入力環境の自由回転でYそのものが変わることがあります。必要な不変量と、行列Yの等式を区別してください。既存の `raw_channel_periodic_of_tail` はこの不変量の経路を利用しています。

## 8. 付随する解析的主張と作業範囲

Eq.(48)の厳密輸送は、同じモードMについてS(x,t)M(t)=M(x)を示せば共分散へ降ります。

Eq.(49)と(B39)–(B42)の非定数軌道は、定数結合MS系の解析的な系です。F→Iからある有限xでd(x)<1/2を選び、二つの応答極限を分離します。PDF自身がd(10)の数値保証を要求していません。[PDF p.17]

Theorem 2の一般的な漸近周期性から、全ての最終xでの非収束を結論しないでください。非定数性はこの追加の解析的存在命題で扱います。

Appendix Bのcompact-parameter uniformityまで完了と報告する場合には、tailの一様収束と有限区間の生成子ノルムの共通積分上界を具体化する必要があります。コンパクト集合であることだけでは、任意のパラメータ依存生成子の一様有界性は従いません。番号付きTheorem 2の固定背景・固定最終xでの結論を、今回の主要な完了条件にします。

Schwartz共通定義域、位相を固定したSchrödinger生成作用素、大域的な背景幾何、QSIのHankel関数は、今回の二定理のための必須追加作業にしません。既存の実際のGaussianチャネルとWeyl則の意味は維持してください。

## 9. 完了判定と納品の形

推奨する実装順序は、exact-tail adapter、一般UVの独立BD同定、同じ対象を使ったTheorem 2の完全な型、Theorem 1を含む限定した監査入口です。

最終仕様では、原稿の仮定から結論が出ることを確認します。結論を含むPropを前提として受け取る型、未証明の収束評価を呼び出し側に要求する型、異なるWを状態とチャネルに割り当てる型では完了としません。

PDFのハッシュ・ページ・式番号、証明対象の完全な型、使用したコミット、Lean/mathlibのpin、ビルド結果、公理依存を記録してください。既存v47のローカル成功と、新しいPDF対応定理の検証結果を区別します。

Theorem 1・2の完了と、論文全体の完了は別のフラグにします。今回の目的は最新PDFの二定理を証明することです。

詳細な解析的証明と定数評価は `PROOF_BLUEPRINT_EN.md` に、次の実装担当者への指示は `NEXT_IMPLEMENTATION_PROMPT_JA.md` に収録しました。

## 参照した資料

- 最新添付PDF `main (3).pdf`。6ページのTheorem 1、8ページのTheorem 2、14–17ページのAppendix A・B。
- 上記コミットの `UVStateChannel.lean`、`L1UVCompletion.lean`、`UVStateChannelCompletion.lean`、`PositiveFrequency.lean`、`ActualPhaseConjugatingEB.lean`。
- Lean公式リファレンス “Validating a Lean Proof”。証明の検査と形式命題の意味の検査の区別に使用。
- Mathlib公式文書 `Mathlib.MeasureTheory.Integral.Bochner.Basic`。非可積分関数に対するtotalized integralの仕様確認に使用。
