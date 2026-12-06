import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# The true ordinary odd width and its logarithmic order

At each positive point the logarithmic order is bounded by the
ordinary degree, with the actual nonnegative coefficients and
all coefficient degeneracies retained.
-/

namespace SPR.N7

open Polynomial

/-- The nonnegative ordinary coefficients make the derivative nonnegative
and bound its normalized value by the actual degree upper bound. -/
theorem lastWord_odd_width_order {W : ℝ[X]} {m : ℕ} {t : ℝ}
    (hW : ∀ i, 0 ≤ W.coeff i) (hd : W.natDegree ≤ m) (ht : 0 < t) (hv : 0 < W.eval t) :
    0 ≤ t * W.derivative.eval t / W.eval t ∧ t * W.derivative.eval t / W.eval t ≤ m := by
  have hDer : 0 ≤ W.derivative.eval t := by
    rw [derivative_eval, Polynomial.sum]
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (hW i) (Nat.cast_nonneg _))
      (pow_nonneg ht.le _))
  refine ⟨div_nonneg (mul_nonneg ht.le hDer) hv.le, (div_le_iff₀ hv).mpr ?_⟩
  rw [derivative_eval, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have him : i ≤ m := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd
  cases i with
  | zero => simpa using mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (hW 0)
  | succ i =>
    simp only [Nat.succ_sub_one, pow_succ']
    calc
      t * (W.coeff (i + 1) * ((i + 1 : ℕ) : ℝ) * t ^ i) =
          ((i + 1 : ℕ) : ℝ) * (W.coeff (i + 1) * (t * t ^ i)) := by ring
      _ ≤ (m : ℝ) * (W.coeff (i + 1) * (t * t ^ i)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr him)
          (mul_nonneg (hW _) (mul_nonneg ht.le (pow_nonneg ht.le _)))

end SPR.N7
