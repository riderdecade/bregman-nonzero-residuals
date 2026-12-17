# 两点式非精确 Bregman 近端梯度法中的非零残差

**Open Problems in Operations Research 目录中的问题 `W4408928070_p0`** ·
由 Lei Yang 与 Kim-Chuan Toh 提出 · 使用 lean 4 与 Mathlib 形式化

[English](README.md)

| 链接 | 指向 |
| --- | --- |
| **原论文** | L. Yang, K.-C. Toh, *Inexact Bregman Proximal Gradient Method and its Inertial Variant with Absolute and Partial Relative Stopping Criteria*，[arXiv:2109.05690](https://arxiv.org/abs/2109.05690) |
| **原问题（第 3 节，第 5 版第 9 页）** | [arxiv.org/pdf/2109.05690v5#page=9](https://arxiv.org/pdf/2109.05690v5#page=9) |
| 期刊版本 | *Mathematics of Operations Research*，[doi:10.1287/moor.2023.0328](https://doi.org/10.1287/moor.2023.0328)（出版社网站对自动访问返回 HTTP 403，未能核实） |
| 问题目录条目 | [AI-in-Math-OR/open-problems-in-or](https://github.com/AI-in-Math-OR/open-problems-in-or) 中的 `W4408928070_p0`（[JSON 记录](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4408928070_p0.json)） |
| 相关工作 | [arXiv:2406.04646](https://arxiv.org/abs/2406.04646)（Yang, Hu, Toh：带两类相对停止准则的非精确 Bregman 近端 DC 算法）· [arXiv:2611.22361](https://arxiv.org/abs/2611.22361)（Fan, Tang, Yang：带绝对与相对停止准则的复合多目标非精确近端梯度法） |
| 本仓库中的论文 | [paper/paper.pdf](paper/paper.pdf) |

> **原问题。** 在分析“部分相对停止准则”时，作者要求包含式中的误差项 $`\Delta_k`$ 为零，并写道：
> *"it would be interesting to explore whether the requirement $`\Delta_k=0`$ can be removed
> in our methods, which we will leave for future research."*
> —— Yang 与 Toh，第 3 节，第 5 版第 9 页（问题目录的记录把该要求转写为 $`\lVert\Delta_k\rVert=0`$）

| | 本仓库证明的答案 | lean 定理 |
| --- | --- | --- |
| 算法 1（非精确 Bregman 近端梯度法）的相对准则能否允许非零残差而仍保持目标值收敛？ | **能：对带残差惩罚项的修改后准则 (R1)，且 $`\sigma>0`$** | [`main_algorithm1_convergence_and_nonzero_steps`](BregmanResidual/Results.lean) |
| 算法 2（惯性变体）呢？ | **能：对修改后准则 (R2)，$`\sigma>0`$** | [`main_algorithm2_convergence_and_nonzero_steps`](BregmanResidual/Results.lean) |
| 算法 1 的两个序列是否仍收敛？ | **在 B1 至 B4、$`t_k`$ 有界、最优值可达时成立** | [`main_algorithm1_two_sequences_converge`](BregmanResidual/Results.lean) |
| 非零残差的证书是否真的会被接受？ | **是：只要精确子问题的极小点不同于基点，每一步都存在** | 前两个定理的第二个合取项 |

> [!IMPORTANT]
> **哪些已经检查，哪些没有。**
>
> - <strong>计算机已检查：</strong>在库中写出的定义与假设下，定理成立，由 lean 机械验证；
>   定理只使用三个标准公理。
> - <strong>还没有任何人检查：</strong>形式化的假设是否与 Yang 和 Toh 的假设一致。这些假设
>   （A1 至 A5、B1 至 B4、C、动量序列条件、参数范围）**没有逐行与原文对照**，
>   也没有人类专家审查过形式化的陈述。
> - **准则是修改过的。**(R1) 与 (R2) 在原准则上加了一个带增长半径的残差惩罚项。残差为零时它们恰好就是原准则。
>   定理并不说明“原准则允许任意非零残差且不加惩罚”仍然成立。
> - **算法 1 只处理 $`\sigma>0`$。**（$`\sigma=0`$ 时新准则迫使残差为零。）
>   字面的 $`\sigma=0`$、零残差准则只对算法 2 形式化。
> - <strong>候选点是存在性陈述。</strong>我们证明被接受的非零残差证书*存在*；
>   不涉及内层求解器如何找到它们，也不涉及代价。
> - <strong>不主张优先权。</strong>没有做文献优先权检查；已有允许非零误差项的相关工作（见上）。

## 问题是什么

### 直观描述

在 $`Q=\overline{\mathrm{dom}\,\varphi}`$ 上极小化 $`F=P+f`$，其中 $`P,f`$ 为正常闭凸函数，
$`f`$ 相对于 Legendre 型核 $`\varphi`$ 光滑，Bregman 近端梯度步
$`\min_x P(x)+\langle\nabla f(x_k),x-x_k\rangle+\lambda D_\varphi(x,x_k)`$ 只被非精确地求解。
Yang 与 Toh 的非精确方法用*两个点*来证明近似解：携带 $`P`$ 的 $`\delta_k`$-次梯度的点
$`t_{k+1}`$，和报告出的核点 $`x_{k+1}`$。*残差*

```math
\Delta_k=g_k+\nabla f(x_k)+\lambda\bigl(\nabla\varphi(x_{k+1})-\nabla\varphi(x_k)\bigr),\quad g_k\in\partial_{\delta_k}P(t_{k+1}),
```

衡量包含式偏离精确成立的程度。原文的部分相对准则要求 $`\Delta_k=0`$。问题是：
允许 $`\Delta_k\ne0`$ 的准则能否保持收敛结论。

### 精确定义

**原准则 (ReSC)**

$`\Delta_k=0`$ 且 $`\delta_k/\lambda+D_\varphi(t_{k+1},x_{k+1})\le\sigma D_\varphi(t_{k+1},x_k)`$

**算法 1 (R1)**

令 $`R_k=\max\{k+1,\lVert t_k\rVert\}`$。

```math
\frac{\delta_k}{\lambda}+D_\varphi(t_{k+1},x_{k+1})+\frac{(\lVert t_{k+1}\rVert+R_k)\lVert\Delta_k\rVert}{\lambda}\le\sigma D_\varphi(t_{k+1},x_k)
```

**算法 2 (R2)**

```math
D_\varphi(t_{k+1},z_{k+1})+\frac{\theta_k^{1-\gamma}}{\lambda}\Bigl[\delta_k+(\lVert t_{k+1}\rVert+k+1)\lVert\Delta_k\rVert\Bigr]\le\sigma D_\varphi(t_{k+1},z_k)
```

**参数**

算法 1：$`\lambda>L`$，$`0<\sigma<(\lambda-L)/\lambda`$。算法 2：$`\lambda>0`$，$`\sigma>0`$ 且 $`\lambda-\tau L-\lambda\sigma\ge0`$（$`\sigma=0`$、$`\Delta_k=0`$ 另有定理）

完整定义以及与形式化对象的对照见 [docs/problem.md](docs/problem.md)（英文）。

## 自行验证

需要 [elan](https://github.com/leanprover/elan)（它会自动安装固定版本的 lean）、`git`、`bash`
以及数 GB 的磁盘空间。

```sh
git clone https://github.com/riderdecade/bregman-nonzero-residuals.git bregman-nonzero-residuals
cd bregman-nonzero-residuals
bash scripts/verify.sh
```

脚本会下载预编译的 Mathlib，然后

1. 检查源码中没有 `sorry`、新增公理或 `native_decide`；
2. 构建所有模块；
3. 检查主要定理与内部定理存在，并且只使用标准公理 `propext`、`Classical.choice`、`Quot.sound`；
4. 从空环境出发，在 lean 内核中重放证明。

最后输出 `verification PASSED`。没有 `bash` 时直接运行第 2 至 4 步：

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## 要信任结果需要读什么

lean 检查证明；它无法检查陈述是否说了你以为它说的内容。陈述都在
[`Results.lean`](BregmanResidual/Results.lean)；它们用到的定义在：

| 文件 | 内容 |
| --- | --- |
| [`FullRelativeSourceA1.lean`](BregmanResidual/FullRelativeSourceA1.lean) | A1（`SourceLegendreA1`） |
| [`FullRelativeSourceA1A5Package.lean`](BregmanResidual/FullRelativeSourceA1A5Package.lean) | A2 至 A4（`SourceProblemA1A4`）、算法 1 沿运行轨迹的 A5 |
| [`FullRelativeSourceAlgorithm2Package.lean`](BregmanResidual/FullRelativeSourceAlgorithm2Package.lean) | 算法 2 沿运行轨迹的 A5 |
| [`FullRelativeInertialStep.lean`](BregmanResidual/FullRelativeInertialStep.lean) | 假设 C（`RestrictedInertialSmoothnessOn`） |
| [`FullRelativeAssumptionABridge.lean`](BregmanResidual/FullRelativeAssumptionABridge.lean) | $`\delta`$-次梯度、受限相对光滑性（定义 2.1） |
| [`FullRelativeBTransfer.lean`](BregmanResidual/FullRelativeBTransfer.lean) | B3 与 B4 |
| [`FullRelativeGeometry.lean`](BregmanResidual/FullRelativeGeometry.lean) | Bregman 距离 |

假设的讨论见 [docs/problem.md](docs/problem.md)。

## 主要定理

主要定理（命名空间 `BregmanResidual`，文件 [`Results.lean`](BregmanResidual/Results.lean)）：

| 定理 | 内容 |
| --- | --- |
| `main_algorithm1_convergence_and_nonzero_steps` | 算法 1，准则 (R1)：三种原文情形下目标值收敛；每步存在非零候选 |
| `main_algorithm2_convergence_and_nonzero_steps` | 算法 2，准则 (R2)：目标值收敛；每步存在非零候选 |
| `main_algorithm1_two_sequences_converge` | 算法 1：在 B1 至 B4 下 $`x_k`$ 与 $`t_k`$ 收敛到同一最优点 |
| `main_algorithm2_zero_relative_convergence` | 算法 2，原准则 $`\sigma=0`$、$`\Delta_k=0`$ |
| `main_algorithm1_zero_residual_retained` | 被原准则接受的证书也通过 (R1) |
| `main_algorithm2_zero_residual_retained` | 被原准则接受的证书也通过 (R2) |
| `main_algorithm1_averaged_attained_rate` | 算法 1：最优值可达时平均点 $`O(1/n)`$ 速率 |
| `main_algorithm2_attained_rate` | 算法 2：最优值可达时 $`O((k+1)^{-\gamma})`$ 速率 |

其余底层定理（命名空间 `FullRelative`，包括末次迭代速率、聚点最优性、A5 唯一性、
非零候选的内插构造、零残差保留）的完整列表见英文 [README.md](README.md)。
证明如何展开见 [docs/proof-overview.md](docs/proof-overview.md)（英文），论文见
[paper/paper.pdf](paper/paper.pdf)。

## 与原问题的关系

| | Yang 与 Toh，第 3 节 | 本仓库 |
| --- | --- | --- |
| 设定 | 有限维欧氏空间，满足 A1 的核 $`\varphi`$，$`P,f`$ 正常闭凸，A2 至 A5，$`X`$ 上的受限相对光滑性 | 相同，写成扩展实值（`EReal`）形式，A5 沿运行轨迹要求 |
| 算法 | iBPGM（算法 1）、惯性变体（算法 2）、绝对与部分相对准则 | 算法 1 与算法 2，使用相对准则 (R1)、(R2) |
| 残差 | 相对准则中为零 | 允许非零，以增长半径在左端计入惩罚 |
| 结论 | 目标值收敛、速率、序列收敛（定理 3.2、3.3、4.2） | 在相同假设下对 (R1)、(R2) 得到同样结论；算法 1 仅 $`\sigma>0`$ |

## 尚未建立的内容

- 形式化假设与原文一致（没有逐行对照）。
- 专家对定义和证明的审查。
- $`\sigma=0`$ 的算法 1。
- 不带惩罚项、允许任意非零残差的原准则是否收敛。
- 任何关于内层求解器、计算代价或实际效率的陈述。允许的残差随迭代次数增长而收紧，
  所以实际效率取决于求解器。
- 相对于已有或同期文献的优先权。
- 没有访问期刊版本；使用的是 arXiv 第 5 版。

## 仓库结构

```text
BregmanResidual/
  Results.lean              八个主要定理
  FullRelativeGeometry, Basic, Telescoping, Cesaro      Bregman 恒等式、单步估计、尾部求和
  FullRelativeAssumptionABridge, ConvexSupport, Domain  有限定义域上的原文假设
  FullRelativeAveraged, LastIterate, Weighted*, SmallSigma*, AverageRate   算法 1 的目标值与速率
  FullRelativeIterates, BTransfer, SequenceConvergence, ClosedObjective    B 条件下算法 1 的序列
  FullRelativeMomentum*, Inertial*, SourceAlgorithm2    算法 2
  FullRelativeExactSubproblem, GradientContinuity, Nonzero*, A5*   精确候选、非零残差
  FullRelativeEReal*        扩展实值模型
  FullRelativeSource*       打包后的定理
  FullRelativeCertificate, ZeroRetention   一个精确的有理数例子、零残差保留
paper/                      论文
docs/                       问题陈述与证明概述
scripts/                    验证脚本
```

## 参考文献

- L. Yang, K.-C. Toh, *Inexact Bregman proximal gradient method and its inertial
  variant with absolute and partial relative stopping criteria*, Mathematics of
  Operations Research，doi:[10.1287/moor.2023.0328](https://doi.org/10.1287/moor.2023.0328)；
  arXiv:[2109.05690](https://arxiv.org/abs/2109.05690)。
- L. Yang, J. Hu, K.-C. Toh, *An inexact Bregman proximal difference-of-convex
  algorithm with two types of relative stopping criteria*，
  arXiv:[2406.04646](https://arxiv.org/abs/2406.04646)。
- Z. Fan, L. Tang, X. Yang, *An inexact proximal gradient method for composite
  multiobjective optimization with absolute and relative stopping criteria*，
  arXiv:[2611.22361](https://arxiv.org/abs/2611.22361)。
- Open Problems in Operations Research 目录，条目 `W4408928070_p0`，
  <https://github.com/AI-in-Math-OR/open-problems-in-or>。

## 关于

本形式化在 AI 协助下完成。欢迎指正与审查，见 [CONTRIBUTING.md](CONTRIBUTING.md)。
引用信息：[CITATION.cff](CITATION.cff)。代码许可：[Apache 2.0](LICENSE)。

[`paper/paper.pdf`](paper/paper.pdf) 中的论文使用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
