import SPR.N7.DirectHeadPrice
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# The positive parameter of the normalized square-root curve

For the residual `t^2 + 4`, the positive parameter realizes
the square-root value as `q + q⁻¹`. Reflection leaves the real
coordinate fixed and changes the square-root sign.
-/

namespace SPR.N7

/-- The positive inverse of the head coordinate. -/
noncomputable def positiveHeadParameter (t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + 4)) / 2

/-- The other coordinate of the normalized square-root curve. -/
noncomputable def headMagnitude (q : ℝ) : ℝ := q + q⁻¹

/-- The inverse parameter is strictly positive at every real point. -/
theorem positiveHeadParameter_pos (t : ℝ) : 0 < positiveHeadParameter t := by
  have hs : 0 ≤ t ^ 2 + 4 := by positivity
  have hq : |t| < Real.sqrt (t ^ 2 + 4) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hs]
    linarith
  unfold positiveHeadParameter
  exact div_pos (by linarith only [hq, neg_le_abs t]) (by norm_num)

/-- The positive parameter recovers the actual real coordinate. -/
theorem headCoordinate_positiveHeadParameter (t : ℝ) :
    headCoordinate (positiveHeadParameter t) = t := by
  let q := positiveHeadParameter t
  have hq : 0 < q := positiveHeadParameter_pos t
  have hs : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hform : q ^ 2 - t * q = 1 := by
    unfold q positiveHeadParameter
    nlinarith only [hs]
  change headCoordinate q = t
  unfold headCoordinate
  field_simp [hq.ne']
  linarith only [hform]

/-- The positive part of the hyperbolic coordinate preserves all
strict orderings. -/
theorem positiveHeadParameter_strictMono : StrictMono positiveHeadParameter := by
  intro s t hst
  by_contra! h
  have hs := positiveHeadParameter_pos s
  have ht := positiveHeadParameter_pos t
  have hi := (inv_le_inv₀ hs ht).mpr h
  rw [← headCoordinate_positiveHeadParameter s, ← headCoordinate_positiveHeadParameter t] at hst
  unfold headCoordinate at hst
  linarith only [h, hi, hst]

/-- At positive parameter, the other coordinate is exactly the positive
square root of the normalized quadratic. -/
theorem headMagnitude_eq_sqrt {q : ℝ} (hq : 0 < q) :
    headMagnitude q = Real.sqrt (headCoordinate q ^ 2 + 4) := by
  have hpos : 0 < headMagnitude q := add_pos hq (inv_pos.mpr hq)
  apply (sq_eq_sq₀ hpos.le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  unfold headMagnitude headCoordinate
  field_simp [hq.ne']
  ring

/-- Reflection preserves the real coordinate and negates the signed
square-root value. -/
theorem head_reflection (q : ℝ) :
    headCoordinate (-q⁻¹) = headCoordinate q ∧
      headMagnitude (-q⁻¹) = -headMagnitude q := by
  simp only [headCoordinate, headMagnitude, inv_neg, inv_inv, sub_neg_eq_add]
  constructor <;> ring

end SPR.N7
