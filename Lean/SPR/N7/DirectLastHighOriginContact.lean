import SPR.N7.DirectLastHighOriginTilt
import SPR.N7.DirectLastHighOriginBounds

/-!
# Exclusion by the genuine early contact at a high origin

The exact six signed factors cannot have unit amplitude in the
first-height window. The exceptional larger residual tilt is paid
by two strictly smaller bounded reference factors.
-/

namespace SPR.N7

/-- The actual first ratio at a high origin contradicts the two
frequency caps obtained from the original first height. -/
theorem directLast_high_origin_contact_impossible {A h r d σ u v w q : ℝ}
    (hh : 0 < h) (hh₂ : 1 / 3 ≤ h ^ 2) (hh₃ : h ^ 2 < 13 / 17)
    (hA : 0 < A) (hAh : A * h = 1 - h ^ 2)
    (hr : 0 < r) (hrh : r < h) (hr₁ : r < 1)
    (hd : 0 < d) (hd₁ : d < 1) (hdisc : σ ^ 2 < 4 * d)
    (hhu : h < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hq : 1 < q) (hP : u * v < 13 / 2) (hR : r * d < 1 / 8) (hFee : 16 * h * (r * d) < A ^ 2)
    (hS : q - q⁻¹ < 9 / 10) (hS' : A < 1 → 8 / 13 < h ∧ q - q⁻¹ < 7 / 12)
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2))
    (hE : directCayley r q * directCayley u q * ((q ^ 2 + σ * q + d) /
      (1 - σ * q + d * q ^ 2)) * ((-directCayley v q) * (-directCayley w q)) = 1) : False := by
  let D := 1 - σ * q + d * q ^ 2
  let M := directCayley r q * ((q ^ 2 + σ * q + d) / D) / q ^ 3
  let U := q * directCayley u q
  let V := q * (-directCayley v q)
  let W := q * (-directCayley w q)
  have hu := hh.trans hhu
  have hv := hu.trans (huq.trans hqv)
  have hw := hv.trans hvw
  have hq₀ := zero_lt_one.trans hq
  have hD : 0 < D := directResidual_early_den_pos hd hdisc q
  have hM : 0 < M := by
    apply div_pos _ (pow_pos hq₀ 3)
    apply mul_pos (div_pos (sub_pos.mpr (hrh.trans (hhu.trans huq))) (by positivity))
    exact div_pos (by nlinarith only [sq_nonneg (2 * q + σ), hdisc]) hD
  have hU : 0 < U := mul_pos hq₀ (div_pos (sub_pos.mpr huq) (by positivity))
  have hLater {p : ℝ} (hp : q < p) : 0 < q * (-directCayley p q) ∧ q * (-directCayley p q) < 1 := by
    obtain ⟨h₀, h₁⟩ := directCayley_later_bound hq₀ hp
    refine ⟨mul_pos hq₀ h₀, ?_⟩
    simpa only [mul_inv_cancel₀ hq₀.ne'] using mul_lt_mul_of_pos_left h₁ hq₀
  obtain ⟨hV, hV₁⟩ := hLater hqv
  obtain ⟨hW, hW₁'⟩ := hLater (hqv.trans hvw)
  have hProd : M * U * V * W = 1 := by
    have hCancel : M * U * V * W =
        directCayley r q * directCayley u q * ((q ^ 2 + σ * q + d) / D) *
          ((-directCayley v q) * (-directCayley w q)) := by
      unfold M U V W
      field_simp [hq₀.ne', hD.ne'] <;> ring
    exact hCancel.trans hE
  have hContr (hM₁ : M ≤ 1) : False := by
    have hS₂ : q - q⁻¹ < 2 * u := by
      have h₀ : (9 / 20 : ℝ) < h := by
        apply (sq_lt_sq₀ (by norm_num) hh.le).mp
        nlinarith only [hh₂]
      linarith only [hS, h₀, hhu]
    have hU₁ : U < 1 := by
      have h₀ := mul_lt_mul_of_pos_right hS₂ hq₀
      rw [sub_mul, inv_mul_cancel₀ hq₀.ne'] at h₀
      unfold U directCayley
      rw [← mul_div_assoc]
      apply (div_lt_one (show 0 < 1 + u * q by positivity)).mpr
      nlinarith only [h₀]
    have h₁ : M * U < (1 : ℝ) :=
      (show M * U < M from by simpa only [mul_one] using mul_lt_mul_of_pos_left hU₁ hM).trans_le hM₁
    have h := mul_lt_mul (mul_lt_mul h₁ hV₁.le hV zero_le_one) hW₁'.le hW (by norm_num)
    rw [hProd] at h
    norm_num at h
  by_cases hσ : σ ≤ 0
  · have hδr : 0 ≤ d - σ * r := by linarith only [hd, mul_nonpos_of_nonpos_of_nonneg hσ hr.le]
    have hε : σ - r * (1 + d) ≤ 0 := by linarith only [hσ, mul_pos hr (add_pos zero_lt_one hd)]
    exact hContr (by simpa only [mul_zero, zero_div, add_zero] using
      directLast_high_origin_joint_gain hq hr hd hdisc hδr hε le_rfl)
  have hσ₀ := lt_of_not_ge hσ
  obtain ⟨hD₁, hδr, hTilt⟩ :=
    directLast_high_origin_coefficients hh hh₂ hh₃ hAh hA hr hr₁ hd hd₁ hσ₀ hR hFee hW₂ hW₁
  by_cases hσb : σ ≤ r * (1 + d)
  · exact hContr (by simpa only [mul_zero, zero_div, add_zero] using
      directLast_high_origin_joint_gain hq hr hd hdisc hδr (sub_nonpos.mpr hσb) le_rfl)
  obtain ⟨hA₁, hσ'⟩ :=
    directLast_high_origin_tilt hh hA hr hr₁ hd hD₁ hFee (lt_of_not_ge hσb) hW₂ hW₁
  obtain ⟨hhL, hs⟩ := hS' hA₁
  have hε : σ - r * (1 + d) ≤ 39 / 256 := by
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [hσ', hhL]
  have hq₁ : q < 4 / 3 := by
    by_contra! hb
    have hi := (inv_le_inv₀ hq₀ (by norm_num : (0 : ℝ) < 4 / 3)).mpr hb
    norm_num at hi
    linarith only [hb, hi, hs]
  have hqS : q + q⁻¹ ≤ 25 / 12 := by
    have h₁ := mul_nonneg (show 0 ≤ (4 : ℝ) / 3 - q by linarith only [hq₁])
      (show 0 ≤ q - (3 : ℝ) / 4 by linarith only [hq])
    apply le_of_mul_le_mul_right _ hq₀
    rw [add_mul, inv_mul_cancel₀ hq₀.ne']
    nlinarith only [h₁]
  have hDen : 1 / 4 ≤ D := by
    unfold D
    nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hTilt),
      sq_nonneg (q * σ - 3 / 2)]
  have hMJ := directLast_high_origin_joint_gain hq hr hd hdisc hδr hε
    (by norm_num : (0 : ℝ) ≤ 39 / 256)
  have hMb : M ≤ 581 / 256 := by
    refine hMJ.trans ?_
    have h₁ : (q + q⁻¹) * (39 / 256) / D ≤ (325 / 256 : ℝ) := by
      apply (div_le_iff₀ hD).mpr
      linarith only [hDen, hqS]
    linarith only [h₁]
  have hUb : U ≤ 112 / 213 := by
    have huL : 8 / 13 < u := hhL.trans hhu
    have hU' := mul_le_mul_of_nonneg_left (directCayley_antitone_parameter
      (by norm_num : (0 : ℝ) ≤ 8 / 13) huL.le hq₀) hq₀.le
    refine hU'.trans ?_
    unfold directCayley
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 + (8 / 13 : ℝ) * q by positivity)).mpr
    have h₁ := mul_nonneg (show 0 ≤ (4 : ℝ) / 3 - q by linarith only [hq₁])
      (show 0 ≤ 213 * q + 84 by positivity)
    nlinarith only [h₁]
  have hvb : v < 169 / 16 := by
    have h₁ := mul_lt_mul_of_pos_right (hhL.trans hhu) hv
    linarith only [h₁, hP]
  have hVb : V ≤ 153 / 185 := by
    have hV' := mul_le_mul_of_nonneg_left (neg_le_neg (directCayley_antitone_parameter
      hv.le hvb.le hq₀)) hq₀.le
    refine hV'.trans ?_
    unfold directCayley
    rw [← neg_div, ← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 + (169 / 16 : ℝ) * q by positivity)).mpr
    have h₁ := mul_nonneg (sub_nonneg.mpr hq.le)
      (show 0 ≤ 185 * q - 153 by linarith only [hq])
    nlinarith only [h₁]
  have h₁ := mul_le_mul (mul_le_mul hMb hUb hU.le (by norm_num)) hVb hV.le (by norm_num)
  have h₂ := mul_le_mul h₁ hW₁'.le hW.le (by norm_num)
  rw [hProd] at h₂
  norm_num at h₂

end SPR.N7
