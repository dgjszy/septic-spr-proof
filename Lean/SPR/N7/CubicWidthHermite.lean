import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Hermite differences for an ordinary cubic width

The reverse image of an independent septic interval has at most four
ordinary odd-width coefficients. The cubic term contributes exactly
its coefficient times `2 * a + b` to the second Hermite difference.
-/

namespace SPR.N7

open Polynomial

/-- Evaluate a cubic-or-lower width using its four ordinary coefficients. -/
theorem eval_width_degree_three {V : ℝ[X]} (hd : V.natDegree ≤ 3) (x : ℝ) :
    V.eval x = V.coeff 0 + V.coeff 1 * x + V.coeff 2 * x ^ 2 + V.coeff 3 * x ^ 3 := by
  rw [eval_eq_sum_range' (n := 4) (by omega)]
  norm_num [Finset.sum_range_succ]

/-- Evaluate the derivative of a cubic-or-lower ordinary width. -/
theorem eval_cubicWidth_derivative {V : ℝ[X]} (hd : V.natDegree ≤ 3) (x : ℝ) :
    V.derivative.eval x = V.coeff 1 + 2 * V.coeff 2 * x + 3 * V.coeff 3 * x ^ 2 := by
  have hh := V.natDegree_derivative_le
  rw [eval_eq_sum_range' (n := 3) (by omega)]
  norm_num [Finset.sum_range_succ, coeff_derivative]
  ring

/-- The cubic ordinary width has nonnegative derivative at each nonnegative point. -/
theorem cubicWidth_derivative_nonneg {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hV : ∀ i, 0 ≤ V.coeff i) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ V.derivative.eval x := by
  rw [eval_cubicWidth_derivative hd]
  have h₁ := hV 1
  have h₂ := hV 2
  have h₃ := hV 3
  positivity

/-- Exact second Hermite remainder with multiplicity two at the earlier contact. -/
theorem cubicWidth_hermite_remainder {V : ℝ[X]} (hd : V.natDegree ≤ 3) (a b : ℝ) :
    V.eval b - V.eval a - (b - a) * V.derivative.eval a =
      (V.coeff 2 + V.coeff 3 * (2 * a + b)) * (b - a) ^ 2 := by
  rw [eval_width_degree_three hd b, eval_width_degree_three hd a, eval_cubicWidth_derivative hd]
  ring

/-- At a point beyond the two middle roots, the ordinary cubic width
pays at least its second Hermite difference at the two early contacts. -/
theorem cubicWidth_hermite_le_late_price {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hV : ∀ i, 0 ≤ V.coeff i) {a b u v z : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbu : b < u) (hbv : b < v) (huz : u < z) (hvz : v < z) :
    (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 ≤
      V.eval z / ((z - u) * (z - v)) := by
  rw [cubicWidth_hermite_remainder hd, mul_div_cancel_right₀ _ (sq_pos_of_pos (sub_pos.mpr hab)).ne']
  have hb := ha.trans_lt hab
  have hz := (hb.trans hbu).trans huz
  have hzb := hbu.trans huz
  have hgap : 0 < (z - u) * (z - v) := mul_pos (sub_pos.mpr huz) (sub_pos.mpr hvz)
  have hsmall : (z - u) * (z - v) ≤ (z - b) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (sub_le_sub_left hbu.le _) (sub_le_sub_left hbv.le _)
      (sub_pos.mpr hvz).le (sub_pos.mpr hzb).le
  have hlarge : (z - b) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (sub_pos.mpr hzb).le (sub_le_self _ hb.le) 2
  have hcubic : (2 * a + b) * ((z - u) * (z - v)) ≤ z ^ 3 := by
    have h₁ := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * a + b)
    have h₂ := mul_le_mul_of_nonneg_right (by linarith only [hab] : 2 * a + b ≤ 3 * b)
      (sq_nonneg (z - b))
    have h₃ : 3 * b * (z - b) ^ 2 ≤ z ^ 3 := by
      have he : z ^ 3 - 3 * b * (z - b) ^ 2 = (z - b) ^ 3 + 3 * b ^ 2 * (z - b) + b ^ 3 := by
        ring
      apply sub_nonneg.mp
      rw [he]
      positivity
    exact h₁.trans (h₂.trans h₃)
  apply (le_div_iff₀ hgap).mpr
  rw [eval_width_degree_three hd]
  have hquad := mul_le_mul_of_nonneg_left (hsmall.trans hlarge) (hV 2)
  have hcub := mul_le_mul_of_nonneg_left hcubic (hV 3)
  nlinarith only [hV 0, mul_nonneg (hV 1) hz.le, hquad, hcub]

end SPR.N7
