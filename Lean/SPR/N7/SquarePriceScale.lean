import SPR.N7.EndProjectiveNormalization
import SPR.N7.SinglePolePriceNumerator

/-!
# The common scaling of the real-square reference poles

The last reference pole becomes one. The surviving contact
moves to its reciprocal, and the early spectrum and ordinary
width each have an exact positive coefficient scale.
-/

namespace SPR.N7

open Polynomial

/-- Scaling the last reference pole to one gives the exact
normalized spectrum, with the common contact-ratio scale. -/
theorem squarePrice_scale_spectrum {u v k : ℝ} {H I G U : ℝ[X]}
    (hv : 0 < v) (hk : 0 < k)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U = G ^ 2 * I) :
    let H' := growthRescale v 1 H
    let G' := growthRescale v (1 / (v * k)) G
    let I' := growthRescale v (k ^ 2) I
    let U' := growthRescale v v U
    (C (1 / v) - X) ^ 2 * H' + singlePoleReference (u / v) 1 * U' = G' ^ 2 * I' := by
  let H' := growthRescale v 1 H
  let G' := growthRescale v (1 / (v * k)) G
  let I' := growthRescale v (k ^ 2) I
  let U' := growthRescale v v U
  change (C (1 / v) - X) ^ 2 * H' + singlePoleReference (u / v) 1 * U' = G' ^ 2 * I'
  apply Polynomial.funext
  intro t
  let h := H.eval (v * t)
  let i := I.eval (v * t)
  let g := G.eval (v * t)
  let w := U.eval (v * t)
  have hs := congrArg (eval (v * t)) hS
  simp only [singlePoleReference, eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_one, eval_X]
    at hs
  change (1 - v * t) ^ 2 * h + v * t * (v * t - u) * (v * t - v) * w = g ^ 2 * i at hs
  simp only [H', G', I', U', growthRescale_eval, singlePoleReference, eval_add, eval_mul,
    eval_pow, eval_sub, eval_C, eval_one, eval_X, one_mul]
  change (1 / v - t) ^ 2 * h + t * (t - u / v) * (t - 1) * (v * w) =
    (1 / (v * k) * g) ^ 2 * (k ^ 2 * i)
  field_simp [hv.ne', hk.ne']
  linear_combination hs

/-- The same frequency and output scaling preserves coefficient
nonnegativity, strict positivity, and every zero coefficient. -/
theorem squarePrice_scale_coefficients {v k : ℝ} (hv : 0 < v) (hk : 0 < k)
    (P : ℝ[X]) (n : ℕ) :
    (0 ≤ (growthRescale v k P).coeff n ↔ 0 ≤ P.coeff n) ∧
      (0 < (growthRescale v k P).coeff n ↔ 0 < P.coeff n) ∧
      ((growthRescale v k P).coeff n = 0 ↔ P.coeff n = 0) := by
  rw [growthRescale_coeff]
  have h : 0 < k * v ^ n := mul_pos hk (pow_pos hv n)
  rw [← mul_assoc]
  exact ⟨mul_nonneg_iff_of_pos_left h, mul_pos_iff_of_pos_left h,
    mul_eq_zero_iff_left h.ne'⟩

end SPR.N7
