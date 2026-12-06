import SPR.N7.DirectLastAffineFactors
import SPR.N7.DirectResidualFirstContact
import SPR.N7.DirectResidualSheetRatio

/-!
# A genuine affine-width first contact is beyond the residual center

The zero pair of residual sheet roots remains explicit in the
signed factor equation. The same positive early contact cannot
occur on the sheet up to one.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- A signed affine early product forces its true positive parameter above one. -/
theorem directLast_affine_first_contact_gt_one {r u v w q : ℝ}
    (hr : 0 ≤ r) (hru : r < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (he : directCayley r q * directCayley u q * q ^ 2 *
      ((-directCayley v q) * (-directCayley w q)) = 1) : 1 < q := by
  have hu := hr.trans_lt hru
  have hq := hu.trans huq
  obtain ⟨hV, hV₁⟩ := directCayley_later_bound hq hqv
  obtain ⟨hW, hW₁⟩ := directCayley_later_bound hq (hqv.trans hvw)
  have hC {a : ℝ} (h₀ : 0 ≤ a) (ha : a < q) : 0 < directCayley a q ∧ directCayley a q ≤ q := by
    unfold directCayley
    have hden : 0 < 1 + a * q := by positivity
    refine ⟨div_pos (sub_pos.mpr ha) hden, (div_le_iff₀ hden).mpr ?_⟩
    nlinarith only [h₀, mul_nonneg h₀ (sq_nonneg q)]
  have hr' := hC hr (hru.trans huq)
  have hu' := hC hu.le huq
  have hR : directCayley r q * directCayley u q * q ^ 2 ≤ q ^ 4 := by
    have he := mul_le_mul_of_nonneg_right (mul_le_mul hr'.2 hu'.2 hu'.1.le hq.le) (sq_nonneg q)
    nlinarith only [he]
  have hLate : (-directCayley v q) * (-directCayley w q) < q⁻¹ ^ 2 := by
    rw [pow_two]
    exact mul_lt_mul hV₁ hW₁.le hW (inv_pos.mpr hq).le
  have hEq : q ^ 4 * q⁻¹ ^ 2 = q ^ 2 := by
    field_simp [hq.ne']
  have ha := mul_lt_mul_of_pos_left hLate (mul_pos (mul_pos hr'.1 hu'.1) (sq_pos_of_pos hq))
  have hb := mul_le_mul_of_nonneg_right hR (sq_nonneg (q⁻¹))
  have h := ha.trans_le hb
  rw [he, hEq] at h
  exact (sq_lt_sq₀ zero_le_one hq.le).mp (by simpa only [one_pow] using h)

/-- The original affine width gives the needed strict physical
inequality between the residual center and the first lower contact. -/
theorem DirectLastNormalizedChart.affine_first_after_center {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) (hw₃ : N.width.coeff 3 = 0) :
    N.scale * N.center < Q.x 0 := by
  obtain ⟨hAmp, r, hr, hFactor⟩ := N.affine_factors hw₃
  let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / N.scale)
  let s := Q.x 0 / N.scale
  let q := lastWordCayleyCoordinate N.center s
  let h := lastWordCayleyCoordinate N.center 0
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have hh : h < u 0 := lastWordCayleyCoordinate_strictMono N.center (div_pos Q.p_pos N.scale_pos)
  have huq : u 0 < q := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right Q.p_first N.scale_pos)
  have hqv : q < u 1 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right ((Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p) N.scale_pos)
  have hvw : u 1 < u 2 := lastWordCayleyCoordinate_strictMono N.center
    (div_lt_div_of_pos_right (Q.p_order (by decide : (1 : Fin 3) < 2)) N.scale_pos)
  have hread : lastWordCayleyFrequency N.center q = s := lastWordCayleyFrequency_coordinate _ _
  have hF :
      lastWordCayleySextic N.center s (Q.x 1 / N.scale) (Q.x 4 / N.scale)
        (Q.x 5 / N.scale) (Q.x 6 / N.scale) 1 =
      C (-(1 + 1)) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
        ((X - C r) * lastWordCayleyQuadratic 0 0) := by
    rw [show lastWordCayleyQuadratic 0 0 = (X ^ 2 : ℝ[X]) by simp [lastWordCayleyQuadratic]]
    rw [mul_comm (X - C r) (X ^ 2)]
    rw [show -(1 + 1 : ℝ) = -2 by norm_num]
    exact hFactor
  have he := lastWord_factor_ratio_of_den_ne_nonnegative (k := 1) (σ := 0) (δ := 0)
    zero_lt_one ((hu 0).trans huq) (hu 0) (hu 1) (hu 2) hr.1 (by norm_num) hF true
    (by simp only [if_true, hread, sub_self, zero_mul])
  have he' : directCayley r q * directCayley (u 0) q * q ^ 2 *
      ((-directCayley (u 1) q) * (-directCayley (u 2) q)) = 1 := by
    simpa only [if_true, zero_mul, add_zero, sub_zero, div_one, neg_mul_neg] using he
  have hq := directLast_affine_first_contact_gt_one hr.1 (hr.2.trans hh) huq hqv hvw he'
  have hq₀ := zero_lt_one.trans hq
  have hRel : 0 < q - q⁻¹ := sub_pos.mpr (((inv_lt_one₀ hq₀).mpr hq).trans hq)
  have hS : N.center < s := by unfold lastWordCayleyFrequency at hread; linarith only [hread, hRel]
  exact mul_comm N.center N.scale ▸ (lt_div_iff₀ N.scale_pos).mp hS

end SPR.N7
