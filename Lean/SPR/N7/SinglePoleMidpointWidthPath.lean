import SPR.N7.SinglePoleMidpointCompact

/-!
# The affine width segment at one contact geometry

The normalization and compatibility stay affine at fixed
geometry. Both relative bounds are also affine constraints
on the same ordinary width vector.
-/

namespace SPR.N7

open Finset

/-- The ordinary width segment between the source and the endpoint
width. The parameter ranges over the closed unit interval. -/
def midpointWidthBlend (w W : Fin 4 → ℝ) (r : ℝ) (j : Fin 4) : ℝ :=
  (1 - r) * w j + r * W j

/-- The segment keeps the ordinary widths in the closed simplex. -/
theorem midpointWidthBlend_simplex {w W : Fin 4 → ℝ} {r : ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hW : W ∈ stdSimplex ℝ (Fin 4))
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) : midpointWidthBlend w W r ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨?_, ?_⟩
  · intro j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (hw.1 j)) (mul_nonneg hr (hW.1 j))
  · simp only [midpointWidthBlend, sum_add_distrib, ← mul_sum, hw.2, hW.2, mul_one,
      sub_add_cancel]

/-- At fixed contact geometry all three compact readouts
are affine in the ordinary width coordinates. -/
theorem MidpointMotionContext.width_linearity (P : MidpointMotionContext)
    (z : ℝ) (w W : Fin 4 → ℝ) (r : ℝ) :
    let U := midpointWidthBlend w W r
    P.compatibility z U = (1 - r) * P.compatibility z w + r * P.compatibility z W ∧
      P.testRead z U = (1 - r) * P.testRead z w + r * P.testRead z W ∧
      ∀ t, P.lateRead z U t = (1 - r) * P.lateRead z w t + r * P.lateRead z W t := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [compatibility, earlyCoefficients, midpointWidthBlend]
    ring
  · simp only [testRead, earlyRead, earlyCoefficients, midpointWidthBlend]
    ring
  · intro t
    simp only [lateRead, lateCoefficients, earlyCoefficients, midpointWidthBlend]
    ring

/-- Each coefficient of the lower quadratic is continuous along
the fixed geometry width path. -/
theorem MidpointMotionContext.continuous_width_path (P : MidpointMotionContext)
    (z : ℝ) (w W : Fin 4 → ℝ) :
    let q (r : ℝ) := P.lateCoefficients z (midpointWidthBlend w W r)
    Continuous (fun r ↦ (q r).1) ∧ Continuous (fun r ↦ (q r).2.1) ∧
      Continuous (fun r ↦ (q r).2.2) := by
  simp only [lateCoefficients, earlyCoefficients, midpointWidthBlend]
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

end SPR.N7
