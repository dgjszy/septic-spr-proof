import Mathlib.Tactic

/-!
# Scalar identities for transport with the head test fixed

At a fixed physical test point, the full C06 head slack becomes affine
in the common width gain. The parameter equation for the second root
scale is also affine. These identities retain the entire lower-spectrum
cost in the strict head comparison.
-/

namespace SPR.N7

/-- At a fixed value of the ratio of the cubic to the outer factor, the
complete head slack has the affine form in C10. -/
theorem direct_five_fixed_head_slack {k p f v D G A₀ A₁ V₀ V₁ cubicCoeff : ℝ}
    (hp : p ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (ha₀ : A₀ ≠ 0) (ha₁ : A₁ ≠ 0) :
    (1 + k * cubicCoeff) * (v - f) - k * V₁ / A₁ -
        (D * G ^ 2 - f * (p * D) * V₀) / ((f * (p * D) / k) * A₀) =
      (v - f) + k * (cubicCoeff * (v - f) - V₁ / A₁ + V₀ / A₀ -
        G ^ 2 / (f * A₀ * p)) := by
  field_simp [hp, hf, hD, ha₀, ha₁]
  ring

/-- An affine slack on the gain segment is bounded below by the lesser
of its two endpoint values. This includes zero and constant width effects. -/
theorem direct_five_affine_slack_bound {k k₀ c m : ℝ} (hk : 0 ≤ k) (hk₀ : k ≤ k₀) :
    min c (c + k₀ * m) ≤ c + k * m := by
  by_cases hm : 0 ≤ m
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hk hm))
  · exact (min_le_right _ _).trans
      (add_le_add_right (mul_le_mul_of_nonpos_right hk₀ (le_of_not_ge hm)) _)

/-- The fixed-head parameter equation gives an explicit value of the
outer shift whenever its affine coefficient is nonzero. -/
theorem direct_five_fixed_head_parameter {P₀ P₁ β p D₀ f : ℝ}
    (h : P₀ + β * P₁ = p * (D₀ * (f + β))) (hne : P₁ - p * D₀ ≠ 0) :
    β = (p * D₀ * f - P₀) / (P₁ - p * D₀) := by
  apply (eq_div_iff hne).mpr
  linear_combination h

/-- Eliminating the shift velocity on the fixed-head branch leaves exactly
the factor `t - f` in the relative first variation. -/
theorem direct_five_fixed_head_variation {w f t β kw kb : ℝ}
    (hwt : w ≠ t) (hwf : w ≠ f) (htβ : t + β ≠ 0) (hkb : kb ≠ 0) :
    kw / (w - t) - ((f + β) * kw / ((w - f) * kb)) * kb / (t + β) =
      kw * (w + β) * (t - f) / ((w - t) * (w - f) * (t + β)) := by
  field_simp [sub_ne_zero.mpr hwt, sub_ne_zero.mpr hwf, htβ, hkb]
  ring

end SPR.N7
