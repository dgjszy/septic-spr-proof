import SPR.N7.SinglePoleFixedConjugate
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The compact midpoint family at a fixed conjugate point

The width is a unit simplex coefficient vector and the contact
ratio lies on a fixed closed segment. The explicit residual
and price coefficients make both strict-charge normalizations
closed constraints on this family.
-/

namespace SPR.N7

open Set

/-- The fixed real data for the two midpoint motions. -/
structure MidpointMotionContext where
  τ : ℝ
  v : ℝ
  x : ℝ
  xmin : ℝ
  xmax : ℝ
  charge : ℝ
  top : ℝ

namespace MidpointMotionContext

variable (P : MidpointMotionContext)

/-- The contact gap at one stays fixed throughout the family. -/
noncomputable def contactGap : ℝ := (1 - P.v) * (1 - P.τ)

/-- The sum of the moving contact roots. -/
noncomputable def contactSum (z : ℝ) : ℝ := P.v + P.τ + z

/-- The product of the moving contact roots. -/
noncomputable def contactProduct (z : ℝ) : ℝ := P.v * P.τ + z

/-- The ordinary coefficients of the early quadratic divided
out by the double-contact pair. -/
noncomputable def earlyCoefficients (z : ℝ) (w : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  let σ := (1 / 2 : ℝ) + P.v
  let i₂ := w 3
  let i₁ := w 2 + (2 * P.contactSum z - σ) * w 3
  let i₀ := (1 - P.v) / (2 * P.contactGap ^ 2) - i₁ - i₂
  (i₀, i₁, i₂)

/-- The ordinary coefficients of the quadratic divided out by
the surviving contact at one, using the spectral powers 0, 3, 4. -/
noncomputable def lateCoefficients (z : ℝ) (w : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  let s := P.contactSum z
  let p := P.contactProduct z
  let σ := (1 / 2 : ℝ) + P.v
  let g := P.v / 2
  let (i₀, i₁, i₂) := P.earlyCoefficients z w
  let h₂ := i₀ - 2 * s * i₁ + (s ^ 2 + 2 * p) * i₂ - (w 1 - σ * w 2 + g * w 3)
  let h₁ := 2 * h₂ - 2 * s * i₀ + (s ^ 2 + 2 * p) * i₁ - 2 * s * p * i₂ -
    (w 0 - σ * w 1 + g * w 2)
  (p ^ 2 * i₀, h₁, h₂)

/-- The quadratic lower residual associated to the ordinary width. -/
noncomputable def lateRead (z : ℝ) (w : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  let (h₀, h₁, h₂) := P.lateCoefficients z w
  h₀ + h₁ * t + h₂ * t ^ 2

/-- The early quadratic residual associated to the ordinary width. -/
noncomputable def earlyRead (z : ℝ) (w : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  let (i₀, i₁, i₂) := P.earlyCoefficients z w
  i₀ + i₁ * t + i₂ * t ^ 2

/-- The exact price numerator evaluated at the fixed negative test point. -/
noncomputable def testRead (z : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  let A := P.contactGap
  let x := P.x
  let G := singlePoleContactFamily P.τ P.v z x
  let T := x * (x - 1 / 2) * (x - P.v)
  (A * (G * P.earlyRead z w x) - T * (1 - A * w 3 + A * w 3 * x)) / (1 - x)

/-- The derivative compatibility after the early value was fixed. -/
noncomputable def compatibility (z : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  let A := P.contactGap
  let s := P.contactSum z
  let I₁ := (1 - P.v) / (2 * A ^ 2)
  let Ider := (P.earlyCoefficients z w).2.1 + 2 * (P.earlyCoefficients z w).2.2
  let T₁ := (1 - P.v) / 2
  let Tder := T₁ + (3 / 2 - P.v)
  2 * A * (2 - s) * I₁ + A ^ 2 * Ider -
    (Tder + T₁ * (w 1 + 2 * w 2 + 3 * w 3))

/-- All the closed constraints used to minimize the contact ratio.
The strict charge and cubic-width requirements are expressed
relative to the same late residual value. -/
def feasible : Set (ℝ × (Fin 4 → ℝ)) :=
  (Icc P.xmin P.xmax ×ˢ stdSimplex ℝ (Fin 4)) ∩
    {a | P.compatibility a.1 a.2 = 0} ∩
    {a | ∀ t, 0 ≤ P.lateRead a.1 a.2 t} ∩
    {a | P.testRead a.1 a.2 ≤ P.charge * P.lateRead a.1 a.2 P.v} ∩
    {a | P.top * P.lateRead a.1 a.2 P.v ≤ a.2 3}

/-- The midpoint feasible family has a compact coefficient
description and its minimum is attained when nonempty. -/
theorem exists_minimum (hne : P.feasible.Nonempty) :
    ∃ p ∈ P.feasible, ∀ q ∈ P.feasible, p.1 ≤ q.1 := by
  have hC : Continuous (fun p : ℝ × (Fin 4 → ℝ) ↦ P.compatibility p.1 p.2) := by
    unfold compatibility earlyCoefficients contactSum
    fun_prop
  have hL (t : ℝ) : Continuous (fun p : ℝ × (Fin 4 → ℝ) ↦ P.lateRead p.1 p.2 t) := by
    unfold lateRead lateCoefficients earlyCoefficients contactSum contactProduct
    fun_prop
  have hT : Continuous (fun p : ℝ × (Fin 4 → ℝ) ↦ P.testRead p.1 p.2) := by
    unfold testRead earlyRead earlyCoefficients singlePoleContactFamily contactSum
    fun_prop
  have hfC : IsClosed {p : ℝ × (Fin 4 → ℝ) | P.compatibility p.1 p.2 = 0} :=
    isClosed_eq hC continuous_const
  have hfL : IsClosed {p : ℝ × (Fin 4 → ℝ) | ∀ t, 0 ≤ P.lateRead p.1 p.2 t} := by
    have h : {p : ℝ × (Fin 4 → ℝ) | ∀ t, 0 ≤ P.lateRead p.1 p.2 t} =
        ⋂ t : ℝ, {p | 0 ≤ P.lateRead p.1 p.2 t} := by ext p; simp
    rw [h]
    exact isClosed_iInter fun t ↦ isClosed_le continuous_const (hL t)
  have hfT : IsClosed {p : ℝ × (Fin 4 → ℝ) |
      P.testRead p.1 p.2 ≤ P.charge * P.lateRead p.1 p.2 P.v} :=
    isClosed_le hT (continuous_const.mul (hL P.v))
  have hfU : IsClosed {p : ℝ × (Fin 4 → ℝ) |
      P.top * P.lateRead p.1 p.2 P.v ≤ p.2 3} :=
    isClosed_le (continuous_const.mul (hL P.v)) ((continuous_apply _).comp continuous_snd)
  have hc : IsCompact P.feasible := by
    unfold feasible
    exact ((((isCompact_Icc.prod (isCompact_stdSimplex ℝ (Fin 4))).inter_right hfC).inter_right hfL).inter_right hfT).inter_right hfU
  exact hc.exists_isMinOn hne continuous_fst.continuousOn

end MidpointMotionContext

end SPR.N7
