# 七阶区间多项式族鲁棒严格正实综合形式化证明（`septic-spr-proof`）

> [!NOTE]
> 后续开发与维护已迁至 [RobustSPR](https://github.com/dgjszy/RobustSPR)（私有仓库，需访问权限）。

本项目是**七阶 Hurwitz 稳定区间多项式族鲁棒严格正实（SPR）综合定理**的独立 Lean 4.30.0 / mathlib 形式化证明仓库。

## 主定理

公开定理位于 [`Lean/Main.lean`](Lean/Main.lean)：

```lean
theorem SPR.N7.robustSPR : SPR.N7.RobustSPRStatement
```

其中 `SPR.N7.RobustSPRStatement` 即 `SPR.General.P 7`：对任意首一七阶实区间多项式箱（允许任意系数区间退化为单点 $l_j = u_j$），只要全箱每个成员均严格 Hurwitz 稳定，则存在同一个实际次数恰为 $7$ 的实多项式分子 $b(s)$，使得对箱中所有成员 $a$ 及所有实频率 $\omega \in \mathbb{R}$ 均有 $\operatorname{Re}[b(\mathrm{i}\omega)/a(\mathrm{i}\omega)] > 0$。

## 构建与公理审计

Lean 锁定为 `v4.30.0`（`lean-toolchain`），mathlib 锁定为 `v4.30.0`（`lake-manifest.json`）。在仓库根目录执行：

```sh
lake exe cache get
lake build
lake env lean Lean/Audit.lean
```

`Lean/Audit.lean` 对 `SPR.N7.robustSPR` 及全部导入的 `SPR` 定理执行传递公理审计，确认仅依赖标准三条公理（`propext`、`Classical.choice`、`Quot.sound`），不含 `sorry`、`admit` 或外部求解器依赖。

## 目录结构

- `Lean/Main.lean`：公开主定理 `SPR.N7.robustSPR` 及其最终组装
- `Lean/SPR.lean`：公共库入口（`import Main`）
- `Lean/Audit.lean`：构建期传递公理审计
- `Lean/SPR/N7/`：七阶核心证明模块及[模块导读](Lean/SPR/N7/README.md)
- `Lean/SPR/General/`、`Lean/SPR/Common/`、`Lean/SPR/Segment/`、`Lean/SPR/N6/`、`Lean/SPR/Polytope/`、`Lean/DegreeNecessity/`：`SPR.N7` 依赖的公共支撑模块
