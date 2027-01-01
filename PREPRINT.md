# Sharp power bounds for random maxima and Gaussian likelihoods

[Open the research preprint (PDF, 421 pages)](PowerBounds.pdf)

**This is a working manuscript. Lean formalization is incomplete.** The manuscript is dated 30 December 2026. The public copy carries a notice above the original title. Pages 1–416 retain their original numbering. Links on pp. 1 and 355 point to the supplement.

## Correction and verification

The product on page 355 is 2.21184 × 10²⁰, above the stated 10¹⁸ bound. The replacement on pp. 417–418 uses a single complex disk to handle all ties simultaneously. A separate inverse-Hessian test and its computation are on pp. 419–421. The PDF marks the superseded paragraph.

The [three-label replay](three-label-replay.zip) includes the five-page LaTeX supplement, two external numerical computations and a self-contained Lean project for the table. Its SHA-256 digest is `174bfa77fd98ad8d7be20c13fd1caa3c6cbc9a74d7126be29ce5032a8aa636fd`. Lean checks the recorded cell margins. This archive by itself does not prove that the integrals give its entries. A [separate Lean proof](Fill15Final.lean) now settles the two-value question with a new grid. It verifies both the [real error bounds](Tile15Complete.lean) and the [analytic extension](Mid15Closed.lean). The archived numerical tables have not been identified with that new grid.

The paper studies random maxima, Gaussian selection and extremal distributions at fixed Rényi entropy. Its claims include computer-assisted arguments using interval arithmetic. The PDF records the state of the manuscript when written. Some supporting calculations and scripts described there are outside this repository.

## What the Lean code establishes

On page 330, [Theorem 180](Fill15Paper.lean) now has a complete statement in Lean. The proof uses the stronger [local result](Fill15Final.lean). The separate [diagonal assertion on page 352](Diagonal17Conclusion.lean) now has a complete proof via a new 20,539-site grid. Use the [standalone replay](make_diagonal17.py) described in the [README](README.md) for this computation.

The [angular certificate](Cert8Closed.lean) now covers 11,904 node tests. The [associated results](Cert8Application.lean) include the two-level conclusion for `PriceSolution` with α ≥ 1.23 and at least four positive coordinates. See the [verification record](FORMALIZATION.md) for the distinction between this grid and the supplementary calculations on pages 417–421.

Use the [current table of verified statements](README.md) to match manuscript numbers to Lean declarations. The formal hypotheses and conclusions are in those declarations. A check of a special case, a reduction or a necessary condition covers only that statement. A successful build of the repository does not certify every assertion in the PDF.

The manuscript retains its proposed proofs for scrutiny. See [the current Lean status](FORMALIZATION.md) for the scope of the checked results.

The manuscript discloses AI assistance from OpenAI Codex. It has not undergone independent peer review. No claim of publication priority or journal acceptance is made. Corrections with page numbers and explicit mathematical objections are welcome.

## 阅读说明

[角向证书及合并定理](FORMALIZATION.md)已通过 Lean 核验。上述 11,904 项属于角向网格，与第 417–421 页的三标签补充计算分别统计。

第 355 页标记的乘积估计有误，第 417–418 页给出替代证明，第 419–421 页给出独立的二阶变分检验。旧补充包中的 Lean 代码只检查了整数表的不等式，独立的新网格已验证积分误差和表格之间的关系。

这是供讨论的研究预印本，尚未完成全篇 Lean 形式化。论文中的形式化进度反映写作时的情况。请以[仓库首页的核对表](README.md)和具体 Lean 声明为准。部分论证依赖区间算术，文中提到的辅助计算及脚本未全部随附。[第 180 项](Fill15Paper.lean)的两项结论已通过 Lean。[第 198 项](Diagonal17Conclusion.lean)仅凭驻点和单个对角条件排除三标签的结论已由独立的新网格证明，复核命令见[仓库首页](README.md)。本文使用了 OpenAI Codex，未经独立同行评审，也未确认首创性。

The SHA-256 digest of the public PDF is `4cc819896a7a2dc40607a9f0ed548c61f1efec06ceb74157da221d0acf4f7e0c`.
