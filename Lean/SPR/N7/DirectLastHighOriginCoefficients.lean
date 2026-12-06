import SPR.N7.DirectEarlyTiltLimits

/-!
# Ordinary width coefficients in the high-origin range

The late fee bounds the actual residual root product. The missing
second coefficient and nonnegative first coefficient then control
both residual tilt terms without replacing the actual early contact.
-/

namespace SPR.N7

/-- The tilted residual preserves a nonnegative linear term in the
early deficit, and its squared tilt has a uniform bound. -/
theorem directLast_high_origin_coefficients {A h r d σ : ℝ}
    (hh : 0 < h) (hh₂ : 1 / 3 ≤ h ^ 2) (hh₃ : h ^ 2 < 13 / 17)
    (hAh : A * h = 1 - h ^ 2) (hA : 0 < A)
    (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hd₁ : d < 1) (hσ : 0 < σ)
    (hP : r * d < 1 / 8) (hFee : 16 * h * (r * d) < A ^ 2)
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2)) :
    d < 1 / 2 ∧ 0 ≤ d - σ * r ∧ σ ^ 2 ≤ 3 * d := by
  let X := r⁻¹ - r
  have hrX : r ^ 2 + X * r = 1 := by unfold X; rw [sub_mul, inv_mul_cancel₀ hr.ne']; ring
  change (1 - d) * σ = d * (X - 3 * A) at hW₂
  change 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2) at hW₁
  have hX : 3 * A < X := by
    have h := mul_pos (sub_pos.mpr hd₁) hσ
    rw [hW₂] at h
    exact sub_pos.mp (pos_of_mul_pos_right h hd.le)
  have hX₀ : 0 < X := (mul_pos (by norm_num) hA).trans hX
  have hQ : X ^ 2 / 3 ≤ X ^ 2 - 3 * A * X + 3 * A ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hX)
      (show 0 < 2 * X - 3 * A by linarith only [hX, hX₀])]
  have hWidth := mul_le_mul_of_nonneg_left hQ hd.le
  have hDb : d < 1 / 2 := by
    by_contra! hD
    have hr₄ : r < 1 / 4 := by
      by_contra! hR
      have h := mul_le_mul hR hD (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le
      linarith only [h, hP]
    have hX₁ : 15 / 4 < X := by
      have hi := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) hr).mpr hr₄
      norm_num at hi
      unfold X
      linarith only [hi, hr₄]
    have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 15 / 4) hX₀.le).mpr hX₁
    have h := mul_lt_mul_of_pos_left hsq hd
    have hD' := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ 2 - d by linarith only [hd₁])
    nlinarith only [h, hD', hW₁, hWidth, sq_nonneg σ]
  have hNonneg : 0 ≤ d - σ * r := by
    have hRead : (1 - d) * (d - σ * r) = d * (r ^ 2 + 3 * A * r - d) := by
      linear_combination -r * hW₂ - d * hrX
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hd₁)
    rw [hRead]
    apply mul_nonneg hd.le
    apply sub_nonneg.mpr
    by_contra! hBad
    have hrD : 3 * A * r ^ 2 < r * d := by
      have h := mul_lt_mul_of_pos_right hBad hr
      nlinarith only [h, pow_pos hr 3]
    have hR : 48 * h * r ^ 2 < A := by
      have h := mul_lt_mul_of_pos_left hrD (show 0 < 16 * h by positivity)
      apply lt_of_mul_lt_mul_left _ hA.le
      nlinarith only [h, hFee]
    have hhr : r ^ 2 < 1 / 24 := by
      apply lt_of_mul_lt_mul_left _ hh.le
      linarith only [hR, hAh, hh₂, mul_le_mul_of_nonneg_left hh₂ hh.le,
        show A ≤ 2 * h by
          apply le_of_mul_le_mul_right _ hh
          linarith only [hAh, hh₂]]
    have hD₂ : d * X ^ 2 < 27 / 4 := by
      have h := (sq_lt_sq₀ (show 0 ≤ 1 + d by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
        (by linarith only [hDb] : 1 + d < (3 : ℝ) / 2)
      nlinarith only [h, hW₁, hWidth, sq_nonneg σ]
    have hXR : 23 / 24 < X * r := by nlinarith only [hrX, hhr]
    have hXsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 23 / 24) (mul_pos hX₀ hr).le).mpr hXR
    have hDr : d < 15 / 2 * r ^ 2 := by
      have h₁ := mul_lt_mul_of_pos_right hD₂ (sq_pos_of_pos hr)
      have h₂ := mul_lt_mul_of_pos_left hXsq hd
      nlinarith only [h₁, h₂, sq_pos_of_pos hr]
    have hrA : 6 / 13 * A < r := by
      apply lt_of_mul_lt_mul_right _ hr.le
      nlinarith only [hDr, hBad]
    have hHA : 48 * (6 / 13 : ℝ) ^ 2 * (A * h) < 1 := by
      have h₁ := (sq_lt_sq₀ (by positivity : 0 ≤ 6 / 13 * A) hr.le).mpr hrA
      have h₂ := mul_lt_mul_of_pos_left h₁ (show 0 < 48 * h by positivity)
      apply lt_of_mul_lt_mul_right _ hA.le
      nlinarith only [h₂, hR]
    nlinarith only [hHA, hAh, hh₃]
  have hTilt : σ ^ 2 ≤ 3 * d := by
    have hU : (X - 3 * A) ^ 2 ≤ X ^ 2 - 3 * A * X + 3 * A ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hA.le)
        (sub_nonneg.mpr hX.le), sq_nonneg A]
    have hW := mul_le_mul_of_nonneg_left hU hd.le
    have hMain : σ ^ 2 * (1 - d + d ^ 2) ≤ d * (1 + d) ^ 2 := by
      have he := congrArg (fun a : ℝ ↦ a ^ 2) hW₂
      nlinarith only [mul_le_mul_of_nonneg_left hW hd.le,
        mul_le_mul_of_nonneg_left hW₁ hd.le, he]
    have hD : 0 < 1 - d + d ^ 2 := by nlinarith only [hd, sq_nonneg (d - 1 / 2)]
    have hPrice : (1 + d) ^ 2 ≤ 3 * (1 - d + d ^ 2) := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * d by linarith only [hDb])
        (show 0 ≤ 2 - d by linarith only [hd₁])]
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [mul_le_mul_of_nonneg_left hPrice hd.le, hMain]
  exact ⟨hDb, hNonneg, hTilt⟩

end SPR.N7
