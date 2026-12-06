import SPR.N7.SinglePoleGeometryShift

/-!
# The ordinary width coefficients in the contact separation direction

Only the constant coefficient decreases when the contact ratio
decreases. The linear and quadratic coefficients increase weakly,
and the positive cubic coefficient is kept exactly.
-/

namespace SPR.N7

open Polynomial

/-- The fixed-early-spectrum polynomial has only three changing
ordinary coefficients. -/
theorem singlePole_geometry_width_coeff {U : ℝ[X]} (D z h : ℝ) :
    let W := U + C (2 * h) * (1 - X) * (C D + C z * X)
    W.coeff 0 = U.coeff 0 + 2 * h * D ∧
      W.coeff 1 = U.coeff 1 + 2 * h * (z - D) ∧
      W.coeff 2 = U.coeff 2 - 2 * h * z ∧
      ∀ i ≥ 3, W.coeff i = U.coeff i := by
  have he : C (2 * h) * (1 - X) * (C D + C z * X) =
      C (2 * h * D) + C (2 * h * (z - D)) * X - C (2 * h * z) * X ^ 2 := by
    simp only [map_mul, map_sub]
    ring
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num <;> ring
  · intro i hi
    have hDeg : (C (2 * h * D) + C (2 * h * (z - D)) * X -
        C (2 * h * z) * X ^ 2).natDegree ≤ 2 := by compute_degree
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hDeg.trans_lt (by omega : 2 < i)), add_zero]

/-- A small decrease preserves all ordinary width coefficients
if the original constant coefficient is positive. -/
theorem singlePole_geometry_width_nonneg {U : ℝ[X]} {D z h : ℝ}
    (hn : ∀ i, 0 ≤ U.coeff i) (hz : 0 ≤ z) (hzD : z ≤ D) (hh : h ≤ 0)
    (h₀ : 0 ≤ U.coeff 0 + 2 * h * D) :
    ∀ i, 0 ≤ (U + C (2 * h) * (1 - X) * (C D + C z * X)).coeff i := by
  obtain ⟨he₀, he₁, he₂, he⟩ := singlePole_geometry_width_coeff (U := U) D z h
  intro i
  match i with
  | 0 => rw [he₀]; exact h₀
  | 1 =>
    rw [he₁]
    exact add_nonneg (hn 1) (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh) (sub_nonpos.mpr hzD))
  | 2 =>
    rw [he₂]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh) hz).trans (hn 2))
  | i + 3 =>
    rw [he _ (by omega)]
    exact hn _

end SPR.N7
