# Lean 形式化进度与角向残差核验

本次完成角向网格的 **11,904 项残差** 和合并定理 [`Selection.cert8_closed`](Cert8Closed.lean)。[论文](PowerBounds.pdf)仍为部分形式化的研究预印本。仓库首页的 [14 项论文对照表](README.md)另行统计。每个数值格点都服务于同一组证明，不能按论文定理计数。

## 本次结果

| 核验对象 | 已通过 | Lean 入口 |
| --- | ---: | --- |
| 角向节点残差 | 31 × 384 = 11,904 | [`cert8_all_residuals`](Cert8Residuals.lean) |
| 合并后的归一化系数下界 | 31 × 8,193 = 253,983 | [`cert8_closed`](Cert8Closed.lean) |
| 闭区间 [−3, 3] 上的网格检验 | 全区间 | [`cert8_grid_final`](Cert8Application.lean) |
| 有至少四个正坐标的 `PriceSolution` | α ≥ 1.23 | [`PriceSolution.cert8_at_most_two`](Cert8Application.lean) |

最后一项的结论是不同正概率值的数量至多为二。支撑数可以大于二。这里保留 `PriceSolution` 假设。第 180 项的低阶三点支撑情形和第 198 项的完整对角判据仍需进一步形式化。第 417–421 页的另一套数值计算见[更正说明](PREPRINT.md)。

## 如何核对证明

1. [第 0 列](Cert8FirstColumn.lean)使用单独的证明。第 1–383 列分别来自 [Cert8Node001.lean](Cert8Node001.lean) 至 [Cert8Node383.lean](Cert8Node383.lean)。列号从 0 起算，文件名的数字补足三位。每列有 55 个面板计算和 31 项标量检查。
2. [Cert8Fixed.lean](Cert8Fixed.lean) 中的 `cert8_evaluator` 将整数区间检验转成实数不等式。[Cert8TightNode](Cert8Original.lean) 断言每个角度上 `gridFixedTable` 与 `zoneCosFit` 的绝对差至多为 $10^{-35}$。[Cert8Residuals.lean](Cert8Residuals.lean) 将全部节点汇总为可直接引用的 `Selection.cert8_all_residuals : Cert8Tight`。
3. [合并定理](Cert8Closed.lean)通过 `cert8_coefficients_from_tail` 引入第 0 列及其余 383 列，得到 [zoneCoeff31](ZoneSelected.lean)。按 [ZoneRow](ZoneIndices.lean) 的定义，行号 0–30、系数下标 0–8192 的每个归一化系数都至少为 $10^{-18}$。
4. 第 32 行由 [ZoneReduced.lean](ZoneReduced.lean) 中的 `zone_actual_last` 解析处理。[两个应用](Cert8Application.lean)由此覆盖完整网格，并给出上述受限两值结论。

## 下载和重建

- [独立复算包](cert8-replay.zip)含 724 个 Lean 源文件、工具链与 Lake 配置、说明、公理记录和 SHA-256 清单。单独解压到空目录。复算包以合并定理和两条应用为终点。仓库另提供汇总引理 `cert8_all_residuals` 和可读数据表。
- [逐项残差区间](Cert8Residuals.tsv)为制表符分隔的文本，共 11,904 条数据。请保留长整数的全部位数，避免电子表格自动舍入。
- [公理依赖](Cert8Audit.tsv)列出本次核对的最终声明。声明均位于 `Selection` 命名空间。

仓库根目录保留原来的默认目标 `Audit`，另设 `Angular` 目标。使用 Lean 4.16.0 和 [lakefile.toml](lakefile.toml) 固定的 mathlib 版本。在干净的仓库副本中运行以下命令。完整编译计算量较大，应根据可用内存控制并发。

```sh
lake update
lake exe cache get
lake build Angular
lake env lean -DwarningAsError=true Cert8Closed.lean
lake env lean -DwarningAsError=true Cert8Residuals.lean
lake env lean -DwarningAsError=true Cert8Application.lean
```

若只使用独立复算包，按包内说明运行 `lake build`。不要将复算包中的配置覆盖到仓库根目录。

## 数据表对应的量

令 $i=0,\ldots,30$，$j=0,\ldots,383$，$\theta_j=(2j+1)\pi/768$。第 $j$ 列第 $i$ 行的带符号残差取网格值减去余弦拟合值，方向与 [Cert8TightNode](Cert8Original.lean) 一致。

表中列依次为列号 `column_j`、行号 `row_i`、整数下端点 `lower_times_10pow100` 和整数上端点 `upper_times_10pow100`。端点乘以 $10^{-100}$ 即为实数区间。具体地，设网格值和有理近似的整数区间分别为 $[l,r]$ 和 $[x,z]$，导出的区间是 $[l-z-1,r-x+1]$。两端各放宽一个单位，覆盖 [cert8_rational](Cert8Rational.lean) 给出的 $10^{-110}$ 余弦拟合近似误差。

[导出程序](export_cert8.py)使用 Python 3.11 或更高版本的标准库。它重算各列的面板数据，与 Lean 源码逐项比对，并检查表格能否逐字节复现。表中的具体端点属于外部导出结果。Lean 直接从源码证明统一上界，证明过程不读取 TSV 或 Python 输出。

```sh
python -B export_cert8.py
```

## 核验方式与边界

第 0、1 列沿用已核验的基线。第 2–325 列在主设备编译，第 326–383 列在同一所有者控制的第二台 Windows x64 设备编译。主设备重新生成这 58 列源码，重放 1,798 项整数检查，比对输入、工具链和文件摘要，导入编译结果并核对定理类型与公理依赖。最后在主设备编译合并定理和应用声明。第二台机器完成的 58 列没有在主设备重复编译。

这是一次分批核验。全项目空目录重建仍在进行。未发布私有编译对象、交接包、设备路径或个人日志。只需公开源码和固定外部依赖即可独立重建。

| 文件 | SHA-256 |
| --- | --- |
| `Cert8Closed.lean` | `8824cfe22ea1e21569992e16fcb88c7383870d4493411c8f57d1bdb2712deffe` |
| `Cert8Residuals.tsv` | `0e21a43f1674256878f8c2c7fccbc667c0b7bd786c9527ee107636678f82124a` |
| `cert8-replay.zip` | `7e604705d47d4f9fd7550c5c66d6ac9cf84f6560efef4351f107de2aa18dfc5a` |
