import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The cubic part of the saturated square-root factor

The third derivative bound in the positive-shift comparison reduces
to a single polynomial inequality with nonnegative coefficients.
-/

namespace SPR.N7

/-- The cubic part of the square-root factor has third derivative at
least six, in its explicit scalar form. -/
theorem direct_sqrt_cubic_third_bound {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) :
    6 ≤ 3 * r ^ 2 * (16 * r ^ 3 + 40 * r ^ 2 * δ + 30 * r * δ ^ 2 + 5 * δ ^ 3) /
      (8 * (Real.sqrt (r * (r + δ))) ^ 5) := by
  let R := Real.sqrt (r * (r + δ))
  let N := 16 * r ^ 3 + 40 * r ^ 2 * δ + 30 * r * δ ^ 2 + 5 * δ ^ 3
  change 6 ≤ 3 * r ^ 2 * N / (8 * R ^ 5)
  have hD : 0 < r * (r + δ) := mul_pos hr (add_pos_of_pos_of_nonneg hr hδ)
  have hR : 0 < R := Real.sqrt_pos.2 hD
  have hsq : R ^ 2 = r * (r + δ) := Real.sq_sqrt hD.le
  have h10 : R ^ (5 * 2) = r ^ 5 * (r + δ) ^ 5 := by
    rw [show (5 * 2 : ℕ) = 2 * 5 by decide, pow_mul, hsq, mul_pow]
  have hden : (16 * R ^ 5) ^ 2 = 256 * (r ^ 5 * (r + δ) ^ 5) := by
    rw [mul_pow, ← pow_mul, h10]
    norm_num
  have hgap : (r ^ 2 * N) ^ 2 - (16 * R ^ 5) ^ 2 =
      r ^ 4 * (20 * r ^ 2 * δ ^ 4 + 44 * r * δ ^ 5 + 25 * δ ^ 6) := by
    rw [hden]
    unfold N
    ring
  have hn : 0 ≤ N := by
    unfold N
    positivity
  have hsign : 0 ≤ r ^ 4 * (20 * r ^ 2 * δ ^ 4 + 44 * r * δ ^ 5 + 25 * δ ^ 6) := by
    positivity
  have hle : 16 * R ^ 5 ≤ r ^ 2 * N := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (sq_nonneg _) hn)).mp
    exact sub_nonneg.mp (hgap ▸ hsign)
  apply (le_div_iff₀ (by positivity : 0 < 8 * R ^ 5)).mpr
  linarith only [hle]

end SPR.N7
