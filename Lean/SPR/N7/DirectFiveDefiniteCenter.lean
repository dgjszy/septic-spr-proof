import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The positive real center forced by the origin head price

A positive-definite residual centered on the nonpositive axis has
decreasing ratio between the square-root value and the frequency.
The two early same-sign terms then contradict the negative head sum.
-/

namespace SPR.N7

/-- A positive normalization and a negative origin head sum force
the center of the positive-definite quadratic to be positive. -/
theorem direct_definite_center_pos {c₁ c₂ c₃ z ε a₁ a₂ a₃ : ℝ}
    (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃)
    (hε : 0 < ε) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hnormal : let φ (t : ℝ) := Real.sqrt ((t - z) ^ 2 + ε ^ 2)
      0 < a₁ * φ c₁ + a₂ * φ c₂ + a₃ * φ c₃)
    (hcost : let φ (t : ℝ) := Real.sqrt ((t - z) ^ 2 + ε ^ 2)
      a₁ * (φ c₁) ^ 2 / c₁ + a₂ * (φ c₂) ^ 2 / c₂ + a₃ * (φ c₃) ^ 2 / c₃ < 0) :
    0 < z := by
  by_contra! hz
  let φ (t : ℝ) := Real.sqrt ((t - z) ^ 2 + ε ^ 2)
  have hPos (t : ℝ) : 0 < φ t :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hRatioSq {x : ℝ} (hx : 0 < x) :
      (φ x / x) ^ 2 = 1 + (-2 * z) / x + (z ^ 2 + ε ^ 2) / x ^ 2 := by
    have hsq : (φ x) ^ 2 = (x - z) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_pow, hsq]
    field_simp [hx.ne']
    ring
  have hRatio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      φ y / y ≤ φ x / x := by
    have hy := hx.trans_le hxy
    apply (sq_le_sq₀ (div_pos (hPos y) hy).le (div_pos (hPos x) hx).le).mp
    rw [hRatioSq hy, hRatioSq hx]
    have h₁ := div_le_div_of_nonneg_left (show 0 ≤ -2 * z by linarith) hx hxy
    have h₂ := div_le_div_of_nonneg_left (show 0 ≤ z ^ 2 + ε ^ 2 by positivity)
      (sq_pos_of_pos hx) ((sq_le_sq₀ hx.le hy.le).mpr hxy)
    linarith only [h₁, h₂]
  have hc₂ := hc₁.trans h₁₂
  have hc₃ := hc₂.trans h₂₃
  have h₁ := mul_le_mul_of_nonneg_right (hRatio hc₁ (h₁₂.trans h₂₃).le)
    (mul_nonneg ha₁ (hPos c₁).le)
  have h₂ := mul_le_mul_of_nonneg_right (hRatio hc₂ h₂₃.le)
    (mul_nonneg ha₂ (hPos c₂).le)
  have hsum : 0 < (φ c₃ / c₃) * (a₁ * φ c₁ + a₂ * φ c₂ + a₃ * φ c₃) :=
    mul_pos (div_pos (hPos c₃) hc₃) hnormal
  change a₁ * (φ c₁) ^ 2 / c₁ + a₂ * (φ c₂) ^ 2 / c₂ + a₃ * (φ c₃) ^ 2 / c₃ < 0 at hcost
  have hle : (φ c₃ / c₃) * (a₁ * φ c₁ + a₂ * φ c₂ + a₃ * φ c₃) ≤
      a₁ * (φ c₁) ^ 2 / c₁ + a₂ * (φ c₂) ^ 2 / c₂ + a₃ * (φ c₃) ^ 2 / c₃ := by
    calc
      _ = (φ c₃ / c₃) * (a₁ * φ c₁) + (φ c₃ / c₃) * (a₂ * φ c₂) +
          (φ c₃ / c₃) * (a₃ * φ c₃) := by ring
      _ ≤ (φ c₁ / c₁) * (a₁ * φ c₁) + (φ c₂ / c₂) * (a₂ * φ c₂) +
          (φ c₃ / c₃) * (a₃ * φ c₃) := add_le_add (add_le_add h₁ h₂) le_rfl
      _ = _ := by ring
  exact hcost.not_gt (hsum.trans_le hle)

end SPR.N7
