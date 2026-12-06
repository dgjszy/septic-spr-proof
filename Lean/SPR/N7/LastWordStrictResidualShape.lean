import SPR.N7.SinglePoleMotionChart

/-!
# The lower residue is a nonnegative real quadratic

The true latter-pole ratio forces a negative linear
coefficient. Its vertex lies on the physical positive
half-axis, where the original weak spectrum gives its sign.
-/

namespace SPR.N7

open Polynomial

/-- The strict divided residual comparison and half-axis
nonnegativity put the residual in the full quadratic cone. -/
theorem lastWord_residual_shape_of_late_ratio {q w : ℝ} {H : ℝ[X]}
    (hq : 0 < q) (hqw : q < w) (hH : H.natDegree ≤ 2) (hH₀ : 0 < H.eval 0)
    (hH₂ : 0 < H.coeff 2) (hn : ∀ t ≥ 0, 0 ≤ H.eval t)
    (hr : H.eval q / q ^ 2 < H.eval w / w ^ 2) :
    H.coeff 1 < -H.coeff 0 * (q⁻¹ + w⁻¹) ∧ H.coeff 1 ^ 2 ≤ 4 * H.coeff 0 * H.coeff 2 := by
  have hw := hq.trans hqw
  have hc₀ : 0 < H.coeff 0 := by rwa [coeff_zero_eq_eval_zero]
  have hf : H.eval w / w ^ 2 - H.eval q / q ^ 2 =
      (w⁻¹ - q⁻¹) * (H.coeff 1 + H.coeff 0 * (q⁻¹ + w⁻¹)) := by
    rw [motionQuadratic_eval hH, motionQuadratic_eval hH]
    field_simp [hq.ne', hw.ne']
    ring
  have hp := sub_pos.mpr hr
  rw [hf] at hp
  have hd : w⁻¹ - q⁻¹ < 0 := sub_neg.mpr ((inv_lt_inv₀ hw hq).mpr hqw)
  have hlin := neg_of_mul_pos_right hp hd.le
  have hH₁ : H.coeff 1 < 0 := by
    have h := mul_pos hc₀ (add_pos (inv_pos.mpr hq) (inv_pos.mpr hw))
    linarith only [hlin, h]
  let x := -H.coeff 1 / (2 * H.coeff 2)
  have hx : 0 < x := div_pos (neg_pos.mpr hH₁) (mul_pos (by norm_num) hH₂)
  have hv := mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 4) hH₂).le (hn x hx.le)
  have he : 4 * H.coeff 2 * H.eval x = 4 * H.coeff 0 * H.coeff 2 - H.coeff 1 ^ 2 := by
    rw [motionQuadratic_eval hH]
    unfold x
    field_simp [hH₂.ne']
    ring
  have hv' : 0 ≤ 4 * H.coeff 2 * H.eval x := hv
  rw [he] at hv'
  exact ⟨by linarith only [hlin], sub_nonneg.mp hv'⟩

/-- The same discriminant and positive leading coefficient
give a square plus a nonnegative constant on all of `ℝ`. -/
theorem lastWord_residual_nonneg_real {H : ℝ[X]} (hd : H.natDegree ≤ 2)
    (h₂ : 0 < H.coeff 2) (hdisc : H.coeff 1 ^ 2 ≤ 4 * H.coeff 0 * H.coeff 2)
    (x : ℝ) : 0 ≤ H.eval x := by
  have he : 4 * H.coeff 2 * H.eval x =
      (2 * H.coeff 2 * x + H.coeff 1) ^ 2 + (4 * H.coeff 0 * H.coeff 2 - H.coeff 1 ^ 2) := by
    rw [motionQuadratic_eval hd]
    ring
  apply nonneg_of_mul_nonneg_left _ (mul_pos (by norm_num : (0 : ℝ) < 4) h₂)
  rw [mul_comm, he]
  exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hdisc)

end SPR.N7
