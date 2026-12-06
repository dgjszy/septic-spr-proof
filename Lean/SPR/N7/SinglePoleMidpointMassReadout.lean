import SPR.N7.SinglePoleMidpointEarlyMass
import SPR.N7.SinglePoleMidpointReadout

/-!
# Evaluating the mass change on the actual residuals

The same spectral polynomial gives both the early moment
and the late quadratic value at each pole. The transformation
from early to late uses a strictly positive squared ratio.
-/

namespace SPR.N7

open Polynomial Finset

/-- Read the early mass directly from an exact midpoint spectrum. -/
theorem midpoint_early_mass_spectrum {l m v t : ℝ} {H I U : ℝ[X]} (w : Fin 4 → ℝ)
    (hlm : l < m) (hm : m < 1) (hs : ∑ j, w j = 1)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hw : ∀ j : Fin 4, w j = U.coeff j.val) (hnorm : U.eval 1 = 1)
    (hS : (1 - X) ^ 2 * H + singlePoleReference (1 / 2) v * U = singlePoleContactPair l m ^ 2 * I) :
    let L := 1 - l
    let M := 1 - m
    ((L * M) ^ 2) * I.eval t =
      (1 - t) * (∑ j, w j * midpointWidthLateNum L M j) -
        (v - t) * (∑ j, w j * midpointWidthEarlyNum L M (1 - t) j) := by
  let a := (1 - l) * (1 - m)
  have ha : 0 < a := mul_pos (sub_pos.mpr (hlm.trans hm)) (sub_pos.mpr hm)
  have he := congrArg (eval (1 : ℝ)) hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one,
    singlePoleReference, singlePoleContactPair, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add, one_mul, mul_one, hnorm] at he
  change (1 - 1 / 2) * (1 - v) = a ^ 2 * I.eval 1 at he
  have hI₁ : I.eval 1 = (1 - v) / (2 * a ^ 2) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha.ne'))).mpr
    linear_combination -2 * he
  obtain ⟨hi₂, hi₁⟩ := singlePole_residual_high_coefficients hH hI hU hS
  have h₂ : w 2 = U.coeff 2 := hw 2
  have h₃ : w 3 = U.coeff 3 := hw 3
  rw [← h₂, ← h₃] at hi₁
  rw [← h₃] at hi₂
  exact midpoint_early_mass_reading w ha.ne' hs hI hI₁ hi₁ hi₂

/-- Two spectral identities give the same positive multiplier
from the early pole readings to their lower values. -/
theorem singlePole_eval_residual_transport {u l m v t s : ℝ}
    {H I U H' I' U' : ℝ[X]}
    (ht : t = 0 ∨ t = u ∨ t = v) (h₁ : t < 1)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I)
    (hS' : (1 - X) ^ 2 * H' + singlePoleReference u v * U' = singlePoleContactPair l m ^ 2 * I') :
    (s * I'.eval t ≤ I.eval t → s * H'.eval t ≤ H.eval t) ∧
      (s * I'.eval t = I.eval t → s * H'.eval t = H.eval t) := by
  let g := (t - l) * (t - m)
  let a := (1 - t) ^ 2
  have hr : t * (t - u) * (t - v) = 0 := by
    rcases ht with rfl | rfl | rfl <;> simp
  have h (H I U : ℝ[X])
      (hs : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I) :
      a * H.eval t = g ^ 2 * I.eval t := by
    have he := congrArg (eval t) hs
    simpa only [singlePoleContactPair, singlePoleReference, eval_add, eval_mul, eval_pow,
      eval_sub, eval_one, eval_X, eval_C, hr, zero_mul, add_zero] using he
  have hp : 0 < a := sq_pos_of_pos (sub_pos.mpr h₁)
  have hH := h H I U hS
  have hH' := h H' I' U' hS'
  have hleft : a * (s * H'.eval t) = g ^ 2 * (s * I'.eval t) := by
    calc
      _ = s * (a * H'.eval t) := by ring
      _ = s * (g ^ 2 * I'.eval t) := by rw [hH']
      _ = _ := by ring
  constructor
  · intro hi
    apply (mul_le_mul_iff_of_pos_left hp).mp
    rw [hleft, hH]
    exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
  · intro hi
    apply mul_left_cancel₀ hp.ne'
    rw [hleft, hH, hi]

end SPR.N7
