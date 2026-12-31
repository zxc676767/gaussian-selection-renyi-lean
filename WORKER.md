# 在第二台 Windows x64 设备核验积分残差

[下载分片工具包](https://github.com/zxc676767/gaussian-selection-renyi-lean/raw/main/cert8-worker.zip) · [论文与核验范围](PREPRINT.md)

**任务已完成，无需继续助算。** [查看全部角向证书和复算方式](FORMALIZATION.md)。以下保留原分片操作说明，供复现实验使用。

辅助设备计算第 326 至 383 列，含两端，从 383 倒序运行，每列核验 55 个面板等式和 31 项真实残差。58 列共有 1,798 项残差。没有单列可以单独证明最终合并定理。

工具包固定于 v0.10 的数值输入，使用 Lean 4.16.0 与 mathlib 修订 `a6276f4c6097675b1cf5ebd49b1146b735f38c02`。它带有 332 个所需的基础模块和第 1 列对照源文件。此独立计算不需要从仓库根目录构建整个研究项目。

## 给 Antigravity 的任务

在你控制的 Windows x64 设备上，把以下说明交给 Antigravity 或在 PowerShell 中运行。首次需要 Git、Elan、Python 3.11 或更高版本及可下载 Lean 与 mathlib 缓存的网络。工具仅需 Python 标准库。首次编译依赖和全部列可能要运行数小时。保持机器唤醒，保留工作目录。

将上方 ZIP 下载到一个新文件夹。在该文件夹打开 PowerShell，核对 SHA-256，解压后做预检。

~~~powershell
$ErrorActionPreference = 'Stop'
$hash = (Get-FileHash -LiteralPath .\cert8-worker.zip -Algorithm SHA256).Hash
if ($hash -ne '55b35e42a8183d7925d106d147fc9f9ca8e92a1d8f70aa093b17dbefedfcc03c') { throw 'ZIP checksum mismatch' }
Expand-Archive -LiteralPath .\cert8-worker.zip -DestinationPath .\worker
Set-Location .\worker
python -B cert8_shard.py generate --first 383 --last 383
if ($LASTEXITCODE) { throw 'Preflight failed' }
lake update
if ($LASTEXITCODE) { throw 'Lake update failed' }
lake exe cache get
if ($LASTEXITCODE) { throw 'Cache download failed' }
lake env lean --version
~~~

确认显示 Lean 4.16.0 和 Windows x64。运行下列命令。已完成的列会先检查文件摘要，中断后在同一个 worker 目录重跑这条命令即可。内存不足时将 `--jobs 2` 改为 `--jobs 1`。首次编译从依赖开始，暂时没有列号是正常现象。不要在同一个 state 上启动两个任务。

~~~powershell
lake env python -B cert8_shard.py run --work state --first 326 --last 383 --descending --jobs 2
~~~

如果只想先试一列，在末尾加 `--limit 1`。在 58 列全通过后，或需要先交付已经完成的部分时，执行下列命令。每次导出使用新的 ZIP 文件名，保留原有 state。检查编译日志中是否有异常，报告实际通过的列号。

~~~powershell
python -B cert8_shard.py pack --work state --first 326 --last 383 --out results.zip --trusted-device-output handoff-private.zip
if ($LASTEXITCODE) { throw 'Export failed' }
python -B cert8_shard.py check --file results.zip
if ($LASTEXITCODE) { throw 'Report check failed' }
Get-FileHash -LiteralPath .\results.zip,.\handoff-private.zip -Algorithm SHA256
~~~

## 私下交回结果

只通过你控制的私有渠道把这两个 ZIP 和两个 SHA-256 摘要交回主设备。不要提交到 GitHub、公开网盘或 issue，不要发送登录凭据。无需共享整套 mathlib、系统路径或个人运行日志。

* `results.zip` 供接收端重新生成源码、比对整数和摘要。单独收到此包无法确认远端 Lean 编译成功。
* `handoff-private.zip` 包含已编译对象。只在同一所有者明确确认来源可信、环境匹配、摘要相符后才可考虑复用。未知来源一律在本机从源码重跑。摘要本身不能证明来源可信。
* 主设备还须复核每列声明和公理依赖，跳过已有列，完成所有列及联合定理。各设备成果按列号取并集，不重复计数。

## Verification scope

This source kit is a separate computational aid. It contains no incoming build objects or credentials. Its output is a checkpoint for one slice of the angular grid. The repository's formal results are listed in the [main README](README.md). The source archive has SHA-256 `55b35e42a8183d7925d106d147fc9f9ca8e92a1d8f70aa093b17dbefedfcc03c`.
