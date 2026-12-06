import SPR.N7.LastWordZeroConstantSigns

/-!
# Coefficient bounds for the small residual pair

The real and conjugate cases both respect the same physical origin.
Their sum and product bounds follow from the actual paired width,
including a vanishing constant in the monic quadratic.
-/

namespace SPR.N7

/-- The small branch has residual product at most the square of the
physical origin parameter and residual sum at most twice that parameter. -/
theorem zeroConstant_small_pair_bounds {h s d : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hd : 0 ≤ d) (hd₁ : d < 1) (hs : s ≤ 0)
    (hW : 2 * d * (h⁻¹ - h) ≤ s * (d - 1))
    (hprod : ∀ q > h, 0 < (q ^ 2 + s * q + d) * (1 - s * q + d * q ^ 2)) :
    d ≤ h ^ 2 ∧ -s ≤ 2 * h := by
  by_cases hreal : 4 * d ≤ s ^ 2
  · let E := √(s ^ 2 - 4 * d)
    let a := (-s - E) / 2
    let b := (-s + E) / 2
    have hE : 0 ≤ E := Real.sqrt_nonneg _
    have hE₂ : E ^ 2 = s ^ 2 - 4 * d := Real.sq_sqrt (sub_nonneg.mpr hreal)
    have hEs : E ≤ -s := (sq_le_sq₀ hE (neg_nonneg.mpr hs)).mp (by nlinarith only [hd, hE₂])
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hEs) (by norm_num)
    have hb : 0 ≤ b := div_nonneg (add_nonneg (neg_nonneg.mpr hs) hE) (by norm_num)
    have hab : a ≤ b := by unfold a b; linarith only [hE]
    have hs' : a + b = -s := by unfold a b; ring
    have hd' : a * b = d := by unfold a b; linear_combination -hE₂ / 4
    have hf (q : ℝ) : q ^ 2 + s * q + d = (q - a) * (q - b) := by
      linear_combination q * hs' - hd'
    have hbh : b ≤ h := by
      by_contra! hin
      have h := (zeroConstant_residual_products_pos hh hd hprod hin).1
      rw [hf, sub_self, mul_zero] at h
      exact h.false
    constructor
    · rw [← hd', pow_two]
      exact mul_le_mul (hab.trans hbh) hbh hb hh.le
    · rw [← hs']
      linarith only [hab, hbh]
  · have hdisc : s ^ 2 < 4 * d := lt_of_not_ge hreal
    have hd₀ : 0 < d := pos_of_mul_pos_right ((sq_nonneg s).trans_lt hdisc) (by norm_num)
    let m := √d
    have hm : 0 < m := Real.sqrt_pos.mpr hd₀
    have hm₂ : m ^ 2 = d := Real.sq_sqrt hd
    have hsm : -s < 2 * m := (sq_lt_sq₀ (neg_nonneg.mpr hs) (by positivity)).mp (by
      rw [neg_sq, mul_pow, hm₂]
      norm_num
      exact hdisc)
    have hline := hW.trans_lt (by
      have h := mul_lt_mul_of_pos_right hsm (sub_pos.mpr hd₁)
      convert h using 1 <;> ring)
    have hlim : h⁻¹ - h < m⁻¹ - m := by
      have h : 2 * m * (1 - d) = 2 * d * (m⁻¹ - m) := by
        field_simp [hm.ne']
        rw [← hm₂]
      rw [h] at hline
      exact lt_of_mul_lt_mul_left hline (by positivity)
    have hmh : m < h := by
      by_contra! hn
      have hi := (inv_le_inv₀ hm hh).mpr hn
      linarith only [hi, hn, hlim]
    exact ⟨by rw [← hm₂]; exact (sq_le_sq₀ hm.le hh.le).mpr hmh.le, by linarith only [hsm, hmh]⟩

end SPR.N7
