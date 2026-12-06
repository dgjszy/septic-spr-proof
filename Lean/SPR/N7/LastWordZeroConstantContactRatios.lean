import SPR.N7.LastWordZeroConstantLargePair
import SPR.N7.DirectResidualSheetRatio

/-!
# True contact equations of the zero-constant spectra

The ordinary width controls the denominator on both real sheets.
This supports the contact ratio even when the residual pair is real.
-/

namespace SPR.N7

/-- The two strictly later factors have product smaller than the
inverse square, so each original early contact pays the early angle. -/
theorem zeroConstant_early_angle {h s d u v w q : ℝ}
    (hh : 0 < h) (hu : h < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hQ : 0 < (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2))
    (hQ₂ : (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2) ≤ q ^ 2)
    (he : directCayley h q * directCayley u q *
      ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
        ((-directCayley v q) * (-directCayley w q)) = 1) :
    1 < directCayley h q * directCayley u q ∧ 1 < q := by
  have hu₀ := hh.trans hu
  have hhq := hu.trans huq
  have hq := hh.trans hhq
  have hR : 0 < directCayley h q := div_pos (sub_pos.mpr hhq) (by positivity)
  have hU : 0 < directCayley u q := div_pos (sub_pos.mpr huq) (by positivity)
  obtain ⟨hV, hV'⟩ := directCayley_later_bound hq hqv
  obtain ⟨hW, hW'⟩ := directCayley_later_bound hq (hqv.trans hvw)
  have hVW := mul_lt_mul hV' hW'.le hW (inv_nonneg.mpr hq.le)
  have hpair : 1 < directCayley h q * directCayley u q := by
    have hbound := mul_lt_mul_of_pos_left hVW (sq_pos_of_pos hq)
    rw [show q ^ 2 * (q⁻¹ * q⁻¹) = 1 by
      rw [← pow_two, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]] at hbound
    have hC := (mul_le_mul_of_nonneg_right hQ₂ (mul_pos hV hW).le).trans_lt hbound
    have h := mul_lt_mul_of_pos_left hC (mul_pos hR hU)
    rwa [← mul_assoc, he, mul_one] at h
  refine ⟨hpair, ?_⟩
  have hX {a : ℝ} (ha : 0 < a) : directCayley a q < q := by
    unfold directCayley
    apply (div_lt_iff₀ (by positivity : 0 < 1 + a * q)).mpr
    nlinarith only [mul_pos ha (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q))]
  have hm := mul_lt_mul (hX hh) (hX hu₀).le hU hq.le
  rw [← pow_two] at hm
  have hh := hpair.trans hm
  exact (sq_lt_sq₀ zero_le_one hq.le).mp (by simpa only [one_pow] using hh)

end SPR.N7
