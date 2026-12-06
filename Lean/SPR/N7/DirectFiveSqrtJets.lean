import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
# Square-root derivatives on the positive axis

The saturated comparison can use ordinary real derivatives. The three
successive derivatives of the common square-root factor are rational
expressions in the same positive root.
-/

namespace SPR.N7

/-- The root factor after shifting the origin by the smaller outer constant. -/
noncomputable def outerSqrt (δ r : ℝ) : ℝ := Real.sqrt (r * (r + δ))

/-- The first derivative of the positive root factor. -/
noncomputable def outerSqrtFirst (δ r : ℝ) : ℝ := (2 * r + δ) / (2 * outerSqrt δ r)

/-- The second derivative of the positive root factor. -/
noncomputable def outerSqrtSecond (δ r : ℝ) : ℝ := -(δ ^ 2) / (4 * outerSqrt δ r ^ 3)

/-- The third derivative of the positive root factor. -/
noncomputable def outerSqrtThird (δ r : ℝ) : ℝ :=
  3 * δ ^ 2 * (2 * r + δ) / (8 * outerSqrt δ r ^ 5)

private theorem outerSqrt_pos {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) : 0 < outerSqrt δ r :=
  Real.sqrt_pos.mpr (mul_pos hr (add_pos_of_pos_of_nonneg hr hδ))

/-- The first derivative through the positive square root. -/
theorem hasDerivAt_outerSqrt {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    HasDerivAt (outerSqrt δ) (outerSqrtFirst δ r) r := by
  have hD : 0 < r * (r + δ) := mul_pos hr (add_pos_of_pos_of_nonneg hr hδ)
  have h : HasDerivAt (fun t : ℝ ↦ t * (t + δ)) (2 * r + δ) r := by
    convert (hasDerivAt_id r).mul ((hasDerivAt_id r).add_const δ) using 1
    simp
    ring
  have hs := (Real.hasDerivAt_sqrt hD.ne').comp r h
  change HasDerivAt (outerSqrt δ) (1 / (2 * outerSqrt δ r) * (2 * r + δ)) r at hs
  simpa only [outerSqrtFirst, one_div, one_mul, mul_comm, div_eq_mul_inv] using hs

/-- Differentiating the first derivative gives the negative square
of the outer-shift difference divided by the cube of the root. -/
theorem hasDerivAt_outerSqrtFirst {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    HasDerivAt (outerSqrtFirst δ) (outerSqrtSecond δ r) r := by
  have hR := outerSqrt_pos hδ hr
  have hsq : outerSqrt δ r ^ 2 = r * (r + δ) :=
    Real.sq_sqrt (mul_nonneg hr.le (add_nonneg hr.le hδ))
  have hn₀ : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul 2
  have hn : HasDerivAt (fun t : ℝ ↦ 2 * t + δ) 2 r := HasDerivAt.add_const δ hn₀
  have hd := (hasDerivAt_outerSqrt hδ hr).const_mul 2
  have hh := hn.div hd (mul_pos (by norm_num : (0 : ℝ) < 2) hR).ne'
  change HasDerivAt (outerSqrtFirst δ)
    ((2 * (2 * outerSqrt δ r) - (2 * r + δ) * (2 * outerSqrtFirst δ r)) /
      (2 * outerSqrt δ r) ^ 2) r at hh
  convert hh using 1
  symm
  calc
    _ = (4 * outerSqrt δ r ^ 2 - (2 * r + δ) ^ 2) / (4 * outerSqrt δ r ^ 3) := by
      unfold outerSqrtFirst
      field_simp [hR.ne']
      ring
    _ = outerSqrtSecond δ r := by
      unfold outerSqrtSecond
      rw [hsq]
      congr 1
      ring

/-- The third derivative has a nonnegative numerator and positive
denominator throughout the positive frequency chart. -/
theorem hasDerivAt_outerSqrtSecond {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) :
    HasDerivAt (outerSqrtSecond δ) (outerSqrtThird δ r) r := by
  have hR := outerSqrt_pos hδ hr
  have hh := (hasDerivAt_const r (-(δ ^ 2))).div
    (((hasDerivAt_outerSqrt hδ hr).pow 3).const_mul 4)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hR 3)).ne'
  change HasDerivAt (outerSqrtSecond δ)
    ((0 * (4 * outerSqrt δ r ^ 3) -
      -(δ ^ 2) * (4 * (3 * outerSqrt δ r ^ (3 - 1) * outerSqrtFirst δ r))) /
      (4 * outerSqrt δ r ^ 3) ^ 2) r at hh
  convert hh using 1
  unfold outerSqrtThird outerSqrtFirst
  norm_num only [Nat.reduceSub]
  field_simp [hR.ne']
  ring

end SPR.N7
