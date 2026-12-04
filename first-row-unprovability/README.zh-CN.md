# $Z_2$ 不能证明 Laver 表的首行周期无界 · [English](README.md)

记 $p_m$ 为具有 $2^m$ 个元素的普通二元 Laver 表中，元素 $1$ 所在行的周期。即使允许对任意公式使用理解公理，全二阶算术 $Z_2$ 也不能证明首行周期无界，即

$$
Z_2 \nvdash \forall k\in\mathbb N\;\exists m\ge 1\quad p_m\ge 2^k.
$$

Lean 定理断言，上面这个算术句在 $Z_2$ 中没有 Hilbert 推导。句中把周期写成首行第一次取零值的正列号。证明用到普通有限 Laver 表和 Bashicu 矩阵（BMS），无需大基数公理。[详细证明（英文）](proof.md) · [最终 Lean 定理](lean/OrdinaryPeriodUnprovable.lean#L89) · [算术句与通常首行周期的对应](lean/PeriodCertificate.lean#L191)

## 矛盾从哪里来

假如有一份证明，它就会给出一个固定的 BMS 矩阵，用来控制在有限表里搜索周期的过程。从这个矩阵出发，受控下降能走多少步，由有限表本身给出严格上界。然而对同一次搜索，把起始输入取得足够大，就至少要走到这个上界。[从证明得到矩阵](lean/Z2Controlled.lean#L47) · [由有限表得到长度上界](lean/AtlasUpper.lean#L36) · [有限搜索的构造](lean/FiniteSearch.lean)

有限表估计的思路来自 `@test_alpha0` 的 BLP 构造，以及大数研究者对 BLP 中 BMS 结构的分析。证明用到了 Adam P. Goucher 分析 $Z_2$ 证明论序数时构造的编译器，以及 Rachel Hunter 关于 BMS 良序性的工作。[BLP 论文](https://arxiv.org/abs/2501.06733) · [BLP 指数塔下界](../laver_table_lower_bounds/01-blp-tower.zh-CN.md) · [Goucher 的说明](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#answers) · [Hunter 的论文](https://arxiv.org/abs/2307.04606)

## 复核 Lean 证明

安装 Python 3.9 或更新版本，并通过 Elan 提供 Lean 4.33.1。在本仓库根目录运行

~~~sh
cd first-row-unprovability/lean
python check.py
~~~

首次运行时，脚本取得固定版本的 mathlib 依赖和 Goucher 的源码压缩包，校验压缩包的 SHA-256，再与仓库中的有限表源码一起编译。脚本打印最终定理的公理依赖，并用 `leanchecker` 重放八个模块。最终定理只用到 `propext`、`Classical.choice` 和 `Quot.sound`。若本地已有匹配的依赖，可以用 `python check.py --help` 查看离线复核参数。[复核脚本](lean/check.py) · [固定版本的编译器](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) · [编译器见证的选取](lean/controlled_sources.py)

编译器与有限表证明各有一份 BMS 实现。两条 Lean 引理分别证明两边的数值展开函数都等于同一个定义，从而保证两项长度估计针对同一串矩阵。[编译器一侧](lean/Fidelity.lean) · [有限表一侧](lean/AtlasFidelity.lean) · [共用的展开定义](lean/BM4Shared.lean) · [源码致谢](lean/BM4Source-NOTICE) · [核验记录](lean/verification.txt)
