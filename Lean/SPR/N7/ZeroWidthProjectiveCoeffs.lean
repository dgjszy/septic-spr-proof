import SPR.N7.ZeroWidthProjective
import SPR.N7.SinglePoleMotionChart

/-!
# Coefficients of the two projectively homogenized inputs

At the physical zero-width face, the constant, linear and
quadratic coefficients of the original ordinary width are
read separately. The two quadratic spectra use evaluations
at the original physical reference poles as their data.
-/

namespace SPR.N7

open Polynomial

/-- Expand the quadratic using the positive physical multiplier. -/
theorem zeroWidthProjectiveQuadratic_form {B : ℝ} (hB : 0 < B) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2) :
    zeroWidthProjectiveQuadratic B P =
      C (P.coeff 0) * (X + C B) ^ 2 + C (P.coeff 1) * X * (X + C B) +
        C (P.coeff 2) * X ^ 2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro z hz
  simp only [Set.mem_setOf_eq]
  have hJ : 0 < z + B := add_pos_of_nonneg_of_pos hz hB
  rw [zeroWidthProjectiveQuadratic_eval hB hz hP, motionQuadratic_eval hP]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_pow]
  field_simp [hJ.ne'] <;> ring

/-- The three coefficients of the homogeneous quadratic. -/
theorem zeroWidthProjectiveQuadratic_coeffs {B : ℝ} (hB : 0 < B) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2) :
    (zeroWidthProjectiveQuadratic B P).natDegree ≤ 2 ∧
      (zeroWidthProjectiveQuadratic B P).coeff 0 = B ^ 2 * P.eval 0 ∧
      (zeroWidthProjectiveQuadratic B P).coeff 1 = 2 * B * P.coeff 0 + B * P.coeff 1 ∧
      (zeroWidthProjectiveQuadratic B P).coeff 2 = P.eval 1 := by
  rw [zeroWidthProjectiveQuadratic_form hB hP]
  have hp : (X + C B) ^ 2 = X ^ 2 + C (2 * B) * X + C (B ^ 2) := by
    simp only [map_mul, map_ofNat, map_pow]
    ring
  have ht : X * (X + C B) = X ^ 2 + C B * X := by ring
  rw [mul_assoc, ht, hp]
  refine ⟨by compute_degree, ?_, ?_, ?_⟩
  all_goals
    simp only [mul_add, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
    norm_num
  · rw [coeff_zero_eq_eval_zero]
    ring
  · ring
  · have h := motionQuadratic_eval hP 1
    norm_num at h
    linear_combination -h

/-- The homogeneous ordinary cubic keeps the four physical
coefficients in the binomial basis built from (X+B). -/
theorem zeroWidthProjectiveWidth_form {B : ℝ} (hB : 0 < B) {P : ℝ[X]}
    (hP : P.natDegree ≤ 3) :
    zeroWidthProjectiveWidth B P =
      C (P.coeff 0) * (X + C B) ^ 3 + C (P.coeff 1) * X * (X + C B) ^ 2 +
      C (P.coeff 2) * X ^ 2 * (X + C B) + C (P.coeff 3) * X ^ 3 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro z hz
  simp only [Set.mem_setOf_eq]
  have hJ : 0 < z + B := add_pos_of_nonneg_of_pos hz hB
  rw [zeroWidthProjectiveWidth_eval hB hz hP,
    eval_eq_sum_range' (show P.natDegree < 4 by omega)]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_pow, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
  field_simp [hJ.ne'] <;> ring

/-- At zero constant ordinary width, the next two coefficients
give the identities needed in the original physical budgets. -/
theorem zeroWidthProjectiveWidth_coeffs {B : ℝ} (hB : 0 < B) {P : ℝ[X]}
    (hd : P.natDegree ≤ 3) (h₀ : P.coeff 0 = 0) :
    (zeroWidthProjectiveWidth B P).coeff 0 = 0 ∧
      (zeroWidthProjectiveWidth B P).coeff 1 = B ^ 2 * P.coeff 1 ∧
      (zeroWidthProjectiveWidth B P).coeff 2 = B * (2 * P.coeff 1 + P.coeff 2) := by
  rw [zeroWidthProjectiveWidth_form hB hd, h₀]
  have hₚ : (X + C B) ^ 2 = X ^ 2 + C (2 * B) * X + C (B ^ 2) := by
    simp only [map_mul, map_ofNat, map_pow]
    ring
  rw [hₚ]
  simp only [map_zero, zero_mul, zero_add, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_mul, coeff_X_pow_mul', coeff_X_pow, coeff_C, coeff_X]
  norm_num <;> constructor <;> ring

end SPR.N7
