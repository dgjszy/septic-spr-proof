import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The actual two early roots and the direct terminal price

The three positive square-root factors are bounded separately
by the exact rational factors of the direct certificate. The
same early product then gives the strict terminal quotient bound.
-/

namespace SPR.N7

/-- The square-root lower bound used in the direct polynomial. -/
theorem directEnd_early_root_lower {B₀ k H Dc Dh B : ℝ}
    (hB₀ : (2 / 15 : ℝ) ≤ B₀) (hB₁ : B₀ ≤ 1)
    (hk : 0 < k) (hH : 0 ≤ H) (hDc : 0 < Dc) (hDh : 0 < Dh)
    (hB : 0 ≤ B) (hBsq : B ^ 2 = B₀ * (k * (k + H)) / (Dc * Dh)) :
    k * (2 * (4 + 11 * B₀) * (9 * k + 5 * H)) /
      (15 * (Dc + Dh) * (9 * k + H)) ≤ B := by
  have hBpos : 0 < B₀ := (by norm_num : 0 < (2 / 15 : ℝ)).trans_le hB₀
  have hX : 0 < k * (k + H) := mul_pos hk (add_pos_of_pos_of_nonneg hk hH)
  have hDb := mul_pos hDc hDh
  have hsum := add_pos hDc hDh
  have hK : 0 < 9 * k + H := by positivity
  have hK' : 0 < 9 * k + 5 * H := by positivity
  have hsB : (4 + 11 * B₀) / 15 ≤ √B₀ := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hBpos.le]
    have hp := mul_nonneg (sub_nonneg.mpr hB₁)
      (show 0 ≤ 121 * B₀ - 16 by linarith only [hB₀])
    nlinarith only [hp]
  have hsK : k * (9 * k + 5 * H) / (9 * k + H) ≤ √(k * (k + H)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hX.le, div_pow]
    apply (div_le_iff₀ (pow_pos hK 2)).mpr
    nlinarith only [mul_nonneg (mul_nonneg hk.le hH) (sq_nonneg (3 * k - H))]
  have hsD : √(Dc * Dh) ≤ (Dc + Dh) / 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hDb.le]
    nlinarith only [sq_nonneg (Dc - Dh)]
  have hs : B = √B₀ * √(k * (k + H)) / √(Dc * Dh) := by
    apply (sq_eq_sq₀ hB (by positivity)).mp
    rw [hBsq, div_pow, mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hX.le,
      Real.sq_sqrt hDb.le]
  have hP := mul_le_mul hsB hsK (by positivity : 0 ≤ k * (9 * k + 5 * H) / (9 * k + H))
    (Real.sqrt_nonneg B₀)
  have hL : 0 ≤ (4 + 11 * B₀) / 15 * (k * (9 * k + 5 * H) / (9 * k + H)) := by positivity
  rw [hs]
  calc
    _ = ((4 + 11 * B₀) / 15 * (k * (9 * k + 5 * H) / (9 * k + H))) / ((Dc + Dh) / 2) := by
      field_simp [hsum.ne', hK.ne'] <;> ring
    _ ≤ ((4 + 11 * B₀) / 15 * (k * (9 * k + 5 * H) / (9 * k + H))) / √(Dc * Dh) :=
      div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr hDb) hsD
    _ ≤ _ := div_le_div_of_nonneg_right hP (Real.sqrt_nonneg _)

/-- The exact earlier root product converts to the strict
comparison for the same late quotient numerator. -/
theorem lastWordTerminal_early_numerator {l B U R L E : ℝ}
    (hl : 0 < l) (hB : 0 ≤ B) (hR : 0 < R)
    (hU : (1 + l) * (1 + B) ^ 2 < U)
    (hL : L = R / U) (hE : R / (1 + l) = 1 + B ^ 2 + E) :
    2 * B - E < (1 - L) * (1 + B) ^ 2 := by
  have h₁ : 0 < 1 + l := add_pos zero_lt_one hl
  have h₂ : 0 < (1 + B) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hB)
  have hU₀ := (mul_pos h₁ h₂).trans hU
  have hQ : L * (1 + B) ^ 2 < R / (1 + l) := by
    rw [hL, div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hU₀ h₁).mpr
    exact (show R * (1 + B) ^ 2 * (1 + l) < R * U from
      by simpa only [mul_assoc, mul_comm (1 + l)] using mul_lt_mul_of_pos_left hU hR)
  rw [hE] at hQ
  nlinarith only [hQ]

end SPR.N7
