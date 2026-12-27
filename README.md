# Septic Interval Polynomial SPR Synthesis (`septic-spr-proof`)

> [!NOTE]
> Development and maintenance have moved to [RobustSPR](https://github.com/dgjszy/RobustSPR) (private, access required).

A self-contained Lean 4.30.0 / mathlib formalization of **robust strictly positive real (SPR) synthesis for seventh-order Hurwitz-stable interval polynomial families**.

## Main Theorem

In [`Lean/Main.lean`](Lean/Main.lean):

```lean
theorem SPR.N7.robustSPR : SPR.N7.RobustSPRStatement
```

Here `SPR.N7.RobustSPRStatement` is `SPR.General.P 7`: for every monic seventh-order real interval polynomial box
\[
  \mathcal{K} = \left\{ s^7 + \sum_{j=0}^{6} a_j s^j : l_j \le a_j \le u_j,\ 0 \le j \le 6 \right\}
\]
(allowing arbitrary degenerate intervals $l_j = u_j$) whose members are all strictly Hurwitz stable, there exists a single real polynomial $b(s)$ of exact degree $7$ such that
\[
  \operatorname{Re}\frac{b(\mathrm{i}\omega)}{a(\mathrm{i}\omega)} > 0
  \qquad (\forall\,a \in \mathcal{K},\ \forall\,\omega \in \mathbb{R}).
\]

## Build and Audit

Lean is pinned to `v4.30.0` (`lean-toolchain`) and mathlib to `v4.30.0` (`lake-manifest.json`). From the repository root:

```sh
lake exe cache get
lake build
lake env lean Lean/Audit.lean
```

`Lean/Audit.lean` verifies `SPR.N7.robustSPR` and transitively audits all imported `SPR` theorems, confirming that only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used, with no `sorry`, `admit`, custom axioms, or external solver calls.

## Layout

- `Lean/Main.lean`: public statement and final assembly of `SPR.N7.robustSPR`
- `Lean/SPR.lean`: public library entry (`import Main`)
- `Lean/Audit.lean`: build-time transitive axiom audit
- `Lean/SPR/N7/`: seventh-order proof modules and [module guide](Lean/SPR/N7/README.md)
- `Lean/SPR/General/`, `Lean/SPR/Common/`, `Lean/SPR/Segment/`, `Lean/SPR/N6/`, `Lean/SPR/Polytope/`, `Lean/DegreeNecessity/`: shared supporting lemmas imported by `SPR.N7`
