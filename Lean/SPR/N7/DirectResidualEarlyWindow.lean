import SPR.N7.DirectResidualEarlyTilt

/-!
# The strict bound on the first physical contact window

The two real factors and the positive conjugate quadratic are
compared together. This places the first square contact
strictly after the center of the true residual quadratic.
-/

namespace SPR.N7

/-- The reciprocal positive quadratic remains positive by its
negative discriminant, including at either endpoint of a window. -/
theorem directResidual_early_den_pos {s d : ℝ} (hd : 0 < d)
    (hds : s ^ 2 < 4 * d) (q : ℝ) : 0 < 1 - s * q + d * q ^ 2 := by
  by_cases hq : q = 0
  · simp [hq]
  have h := mul_pos (sq_pos_of_ne_zero hq) (sub_pos.mpr hds)
  nlinarith only [h, sq_nonneg (2 - s * q)]

/-- On the early window the real factor divided by the sheet
parameter is at most its value at the upper endpoint. -/
theorem directCayley_early_ratio {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq₁ : q ≤ 1) :
    directCayley p q / q ≤ directCayley p 1 := by
  have hq := hp.trans hpq
  have hp₁ := hpq.trans_le hq₁
  have hD : 0 < 1 + p * q := by positivity
  have hD₁ : 0 < 1 + p := by positivity
  unfold directCayley
  rw [div_div, mul_one]
  apply (div_le_div_iff₀ (mul_pos hD hq) hD₁).mpr
  have hK : 0 ≤ 1 + p - (1 - p) * q := by
    have h := mul_le_mul_of_nonneg_left hq₁ (sub_nonneg.mpr hp₁.le)
    linarith only [h, hp]
  nlinarith only [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq₁)) hK]

/-- The three actual residual factors obey the strict early-window
bound forced by the absent ordinary quadratic width. -/
theorem directResidual_early_window {r h d s q : ℝ}
    (hr : 0 < r) (hrh : r < h) (hhq : h < q) (hq₁ : q ≤ 1)
    (hd : 0 < d) (hd₁ : d < 1) (hdis : s ^ 2 < 4 * d)
    (he : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h)))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 -
      d * ((r⁻¹ - r) ^ 2 - 3 * (h⁻¹ - h) * (r⁻¹ - r) + 3 * (h⁻¹ - h) ^ 2)) :
    directCayley r q * directCayley h q * ((q ^ 2 + s * q + d) /
      (1 - s * q + d * q ^ 2)) < q ^ 2 := by
  have hh := hr.trans hrh
  have hq := hh.trans hhq
  have hrq := hrh.trans hhq
  have hh₁ := hhq.trans_le hq₁
  have hN : 0 < q ^ 2 + s * q + d := by
    nlinarith only [hdis, sq_nonneg (2 * q + s)]
  have hD := directResidual_early_den_pos hd hdis q
  have hD₁ : 0 < 1 - s + d := by
    simpa only [mul_one, one_pow] using directResidual_early_den_pos hd hdis 1
  have ht (p : ℝ) (hp : 0 < p) (hpq : p < q) :
      0 < directCayley p q ∧ directCayley p q < q := by
    unfold directCayley
    have hD : 0 < 1 + p * q := by positivity
    refine ⟨div_pos (sub_pos.mpr hpq) hD, (div_lt_iff₀ hD).mpr ?_⟩
    nlinarith only [mul_pos hp (add_pos zero_lt_one (sq_pos_of_pos hq))]
  obtain ⟨hrT, hrTq⟩ := ht r hr hrq
  obtain ⟨hhT, hhTq⟩ := ht h hh hhq
  by_cases hs : s ≤ 0
  · have hPN : q ^ 2 + s * q + d ≤ 1 - s * q + d * q ^ 2 := by
      have hq₂ : q ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hq.le zero_le_one).mpr hq₁
      apply sub_nonneg.mp
      calc
        _ = (1 - d) * (1 - q ^ 2) - 2 * (s * q) := by ring
        _ ≥ 0 := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg hs hq.le)).trans
            (mul_nonneg (sub_nonneg.mpr hd₁.le) (sub_nonneg.mpr hq₂)))
    have hP := (div_le_one hD).mpr hPN
    have hR := mul_lt_mul hrTq hhTq.le hhT hq.le
    nlinarith only [mul_le_mul_of_nonneg_left hP (mul_pos hrT hhT).le, hR]
  · have hs₀ := lt_of_not_ge hs
    let R := (r + h) / (1 + r * h)
    have hθ := directResidual_early_tilt hr hrh hh₁ hd hd₁ hs₀ hdis he hW
    have hRD : 0 < 1 + r * h := by positivity
    have hdplus : 0 < 1 + d := by positivity
    have hR₁ : directCayley r 1 * directCayley h 1 = (1 - R) / (1 + R) := by
      have hRp : 0 < R := by unfold R; positivity
      have hRpos : 0 < 1 + R := by positivity
      apply (eq_div_iff hRpos.ne').mpr
      unfold R directCayley
      have hrp : 0 < 1 + r := by positivity
      have hhp : 0 < 1 + h := by positivity
      simp only [mul_one]
      field_simp [hRD.ne', hrp.ne', hhp.ne']
      ring
    have hsum : (1 - R) / (1 + R) * ((1 + s + d) / (1 - s + d)) < 1 := by
      have hRp : 0 < R := by unfold R; positivity
      have hRpos : 0 < 1 + R := by positivity
      rw [div_mul_div_comm]
      apply (div_lt_one (mul_pos hRpos hD₁)).mpr
      have hht : s < R * (1 + d) := (div_lt_iff₀ hdplus).mp hθ
      nlinarith only [hht]
    have hP : (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2) ≤
        (1 + s + d) / (1 - s + d) := by
      apply (div_le_div_iff₀ hD hD₁).mpr
      have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) hdplus.le)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hd₁.le)
          (add_nonneg zero_le_one hq.le)) (mul_nonneg hs₀.le (sub_nonneg.mpr hq₁)))
      nlinarith only [h]
    have hB := mul_le_mul (directCayley_early_ratio hr hrq hq₁)
      (directCayley_early_ratio hh hhq hq₁) (div_pos hhT hq).le
      ((div_pos hrT hq).le.trans (directCayley_early_ratio hr hrq hq₁))
    have hB' := mul_le_mul hB hP (div_pos hN hD).le
      ((mul_nonneg (div_pos hrT hq).le (div_pos hhT hq).le).trans hB)
    rw [hR₁] at hB'
    have hlast := hB'.trans_lt hsum
    rw [div_mul_div_comm, ← pow_two, div_mul_eq_mul_div] at hlast
    exact (div_lt_one (sq_pos_of_pos hq)).mp hlast

end SPR.N7
