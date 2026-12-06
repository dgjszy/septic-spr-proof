import SPR.N7.TwoExchangePrice

/-!
# The strict linear coefficient at an intermediate positive square

The quotient of the sum of the two contact cubics by the last
reference factor has strictly negative linear coefficient. This
uses the constant and linear coefficients together.
-/

namespace SPR.N7

open Polynomial

private theorem sourceTriple_derivative_at_zero (x y z : ℝ) :
    (sourceTriple x y z).derivative.eval 0 = -(x * y + x * z + y * z) := by
  simp [sourceTriple, derivative_mul, derivative_sub]
  ring

/-- Dividing the sum of the two contact cubics by the common last
reference factor leaves a strictly negative linear coefficient. -/
theorem direct_middle_square_linear_coeff {u v w a b x c : ℝ} {B : ℝ[X]}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (huc : u < c) (hxc : x < c)
    (hB : sourceTriple u v w + sourceTriple x a b = (C c - X) * B) :
    B.coeff 1 < 0 := by
  have hc := hu.trans huc
  have h₀ : u * v * w + x * a * b = c * B.eval 0 := by
    have h := congrArg (eval 0) hB
    simpa only [eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_zero, sourceTriple_eval] using h
  have hB' : B.derivative.eval 0 = B.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  let s := u * v + u * w + v * w + (x * a + x * b + a * b)
  have h₁ : -s = -B.eval 0 + c * B.coeff 1 := by
    have h := congrArg (fun P : ℝ[X] ↦ P.derivative.eval 0) hB
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
      eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_neg, eval_one, zero_sub, sub_zero,
      sourceTriple_derivative_at_zero, hB'] at h
    unfold s
    linear_combination h
  have h₀lt : u * v * w + x * a * b < c * s := by
    have hU := mul_lt_mul_of_pos_right huc (mul_pos hv hw)
    have hL := mul_lt_mul_of_pos_right hxc (mul_pos ha hb)
    have h₁ := mul_nonneg hc.le (mul_nonneg hu.le hv.le)
    have h₂ := mul_nonneg hc.le (mul_nonneg hu.le hw.le)
    have h₃ := mul_nonneg hc.le (mul_nonneg hx.le ha.le)
    have h₄ := mul_nonneg hc.le (mul_nonneg hx.le hb.le)
    unfold s
    linarith only [hU, hL, h₁, h₂, h₃, h₄]
  have hB₀ : B.eval 0 < s := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hc.le
    rw [← h₀] at hh
    exact h₀lt.not_ge hh
  have hneg : c * B.coeff 1 < 0 := by linarith only [hB₀, h₁]
  by_contra! hpos
  exact (mul_nonneg hc.le hpos).not_gt hneg

end SPR.N7
