import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The three shapes of the reduced quadratic residual

Completing the square leaves a strictly positive quadratic or two
real roots. Nonnegativity on the positive axis then admits a positive
root only as a double root.
-/

namespace SPR.N7

open Polynomial

/-- A monic quadratic nonnegative on the closed positive axis is
strictly positive on the real line, a positive double root, or a
product of two factors with nonpositive real roots. -/
theorem half_axis_monic_quadratic_cases {H : ℝ[X]} (hm : H.Monic) (hd : H.natDegree = 2)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ H.eval t) :
    (∃ z ε : ℝ, 0 < ε ∧ H = (X - C z) ^ 2 + C (ε ^ 2)) ∨
      (∃ x : ℝ, 0 < x ∧ H = (X - C x) ^ 2) ∨
      ∃ d e : ℝ, 0 ≤ e ∧ e ≤ d ∧ H = (X + C d) * (X + C e) := by
  have h₂ : H.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  have hform : H = C (H.coeff 0) + C (H.coeff 1) * X + X ^ 2 := by
    conv_lhs => rw [H.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, h₂]
  let z := -H.coeff 1 / 2
  let q := H.coeff 0 - z ^ 2
  have heval (t : ℝ) : H.eval t = (t - z) ^ 2 + q := by
    rw [hform]
    simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow]
    unfold q z
    ring
  by_cases hq : 0 < q
  · left
    refine ⟨z, Real.sqrt q, Real.sqrt_pos.mpr hq, ?_⟩
    apply Polynomial.funext
    intro t
    rw [heval, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C, Real.sq_sqrt hq.le]
  · right
    let r := Real.sqrt (-q)
    let x := z - r
    let y := z + r
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr₂ : r ^ 2 = -q := Real.sq_sqrt (neg_nonneg.mpr (le_of_not_gt hq))
    have hxy : x ≤ y := by dsimp only [x, y]; linarith
    have he : H = (X - C x) * (X - C y) := by
      apply Polynomial.funext
      intro t
      rw [heval]
      simp only [eval_mul, eval_sub, eval_X, eval_C, x, y]
      linear_combination hr₂
    by_cases hy : y ≤ 0
    · right
      refine ⟨-x, -y, neg_nonneg.mpr hy, neg_le_neg hxy, ?_⟩
      rw [he, map_neg, map_neg, sub_eq_add_neg, sub_eq_add_neg]
    left
    have hy' : 0 < y := lt_of_not_ge hy
    have hex : x = y := by
      apply le_antisymm hxy
      by_contra! hyx
      let t := (max 0 x + y) / 2
      have hm : max 0 x < y := max_lt hy' hyx
      have hmt : max 0 x < t := by
        unfold t
        linarith only [hm]
      have ht₀ : 0 < t := (le_max_left (0 : ℝ) x).trans_lt hmt
      have hxt : x < t := (le_max_right (0 : ℝ) x).trans_lt hmt
      have hty : t < y := by unfold t; linarith
      have h := hn t ht₀.le
      rw [he, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at h
      exact h.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr hxt) (sub_neg.mpr hty))
    exact ⟨y, hy', by rw [he, hex, pow_two]⟩

end SPR.N7
