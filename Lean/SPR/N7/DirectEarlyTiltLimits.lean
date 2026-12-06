import SPR.N7.DirectLastEarlyQuadratic

/-!
# Exact coefficient bounds in the smaller-center early comparison

The ordinary missing quadratic coefficient and the late-pole fee
control the original three residual factors. The bounds at one
quarter, one seventh, and two ninths retain the same physical data.
-/

namespace SPR.N7

/-- A genuine late-pole fee bounds the product of the two original
residual parameters by the squared center. -/
theorem directLast_late_center_product {A r d : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hd : 0 < d) (hprod : r * d < 1)
    (hFee : 4 * √(r * d) / (1 - r * d) < A) :
    4 * √(r * d) < A ∧ r * d < A ^ 2 / 16 := by
  have h := (div_lt_iff₀ (sub_pos.mpr hprod)).mp hFee
  have h₁ : 4 * √(r * d) < A := by nlinarith only [h, mul_pos hA (mul_pos hr hd)]
  have h₂ := (sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ 4 * √(r * d)) hA.le).mpr h₁
  rw [mul_pow, Real.sq_sqrt (mul_pos hr hd).le] at h₂
  exact ⟨h₁, by linarith only [h₂]⟩

/-- If the original residual tilt exceeds the first residual
parameter, its exact coefficients satisfy the small-domain bounds. -/
theorem directLast_large_tilt_limits {A r d σ : ℝ}
    (hA : 4 / 13 < A) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hd₁ : d < 1)
    (hFee : 4 * √(r * d) / (1 - r * d) < A)
    (hσ : r * (1 + d) < σ)
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2)) :
    r < 1 / 4 ∧ d < 1 / 3 ∧ r * d < 1 / 12 ∧
      σ - r * (1 + d) < 4 * r * d ∧ 0 ≤ d - σ * r ∧ 7 * σ ^ 2 ≤ 16 * d := by
  let X := r⁻¹ - r
  let θ := σ / (1 + d)
  have hA₀ : 0 < A := (by norm_num : (0 : ℝ) < 4 / 13).trans hA
  have hprod : r * d < 1 := (mul_lt_mul_of_pos_right hr₁ hd).trans (by simpa using hd₁)
  obtain ⟨hAroot, hrd⟩ := directLast_late_center_product hA₀ hr hd hprod hFee
  have hrX : r ^ 2 + X * r = 1 := by unfold X; rw [sub_mul, inv_mul_cancel₀ hr.ne']; ring
  have hθ : r < θ := (lt_div_iff₀ (by positivity : 0 < 1 + d)).mpr hσ
  have hσ₀ := (mul_pos hr (add_pos zero_lt_one hd)).trans hσ
  have hX : 3 * A < X := by
    have h := mul_pos (sub_pos.mpr hd₁) hσ₀
    change (1 - d) * σ = d * (X - 3 * A) at hW₂
    rw [hW₂] at h
    exact sub_pos.mp (pos_of_mul_pos_right h hd.le)
  have hX₀ : 0 < X := (mul_pos (by norm_num) hA₀).trans hX
  have hθ₀ : 0 < θ := hr.trans hθ
  have hT := directLast_theta_bound hd.le hrX hW₂ hW₁
  change (θ - r) * (θ + r + (1 - d) / (1 + d) * X) ≤
    d / (1 + d) ^ 2 * (2 * (1 + d) * (1 - r ^ 2) - 3 * A ^ 2) at hT
  have hP : 0 < θ - r := sub_pos.mpr hθ
  have hb : 0 < θ + r + (1 - d) / (1 + d) * X := by positivity
  have hG := (mul_pos hP hb).trans_le hT
  have hA₂ : A ^ 2 < 4 / 3 := by
    have h := pos_of_mul_pos_right hG (div_pos hd (by positivity : 0 < (1 + d) ^ 2)).le
    nlinarith only [h, hd₁, mul_nonneg (show 0 ≤ 2 * (1 + d) by positivity) (sq_nonneg r)]
  have hrd₁ : r * d < 1 / 12 := by linarith only [hrd, hA₂]
  have hr₂ : r < 1 / 4 := by
    by_contra! hr'
    have hd' : d < 1 / 3 := by
      by_contra! hd'
      have hrd' := mul_le_mul hr' hd' (by norm_num : (0 : ℝ) ≤ 1 / 3) hr.le
      norm_num at hrd'
      linarith only [hrd', hrd₁]
    have hX₁ : X ≤ 15 / 4 := by
      have h := (inv_le_inv₀ hr (by norm_num : (0 : ℝ) < 1 / 4)).mpr hr'
      norm_num at h
      unfold X
      linarith only [h, hr']
    have hUpper : A ^ 2 * (X - 3 * A) ≤ 4 * X ^ 3 / 243 := by
      nlinarith only [mul_nonneg (sq_nonneg (2 * X - 9 * A))
        (show 0 ≤ X + 9 * A by positivity)]
    have hMul : r ^ 2 * (1 - d ^ 2) < r * d * (X - 3 * A) := by
      have h := mul_lt_mul_of_pos_left hσ (sub_pos.mpr hd₁)
      rw [hW₂] at h
      nlinarith only [mul_lt_mul_of_pos_left h hr]
    have hU₂ : r * d * (X - 3 * A) < X ^ 3 / 972 := by
      have h := mul_lt_mul_of_pos_right hrd (sub_pos.mpr hX)
      linarith only [h, hUpper]
    have hLo : (1 / 18 : ℝ) < r ^ 2 * (1 - d ^ 2) := by
      have hR := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hr.le).mpr hr'
      have hD := (sq_lt_sq₀ hd.le (by norm_num : (0 : ℝ) ≤ 1 / 3)).mpr hd'
      have h := mul_lt_mul_of_pos_right (show (8 / 9 : ℝ) < 1 - d ^ 2 by nlinarith only [hD])
        (sq_pos_of_pos hr)
      linarith only [h, hR]
    have hHi := pow_le_pow_left₀ hX₀.le hX₁ 3
    norm_num at hHi
    linarith only [hMul, hU₂, hLo, hHi]
  have hXquad : X ^ 2 / 3 ≤ X ^ 2 - 3 * A * X + 3 * A ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hX) (show 0 < 2 * X - 3 * A by linarith only [hX, hX₀])]
  have hd₂ : d < 1 / 3 := by
    by_contra! hd'
    by_cases hr' : r ≤ 2 / 9
    · have hX₁ : 4 < X := by
        have h' := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2 / 9) hr).mpr hr'
        norm_num at h'
        unfold X
        linarith only [h', hr']
      have hW := mul_le_mul_of_nonneg_left hXquad hd.le
      have hXp := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 4) hX₀.le).mpr hX₁
      have hD := mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 3 - d by linarith only [hd₁])
      have hD' := mul_pos hd (show 0 < X ^ 2 - 16 by linarith only [hXp])
      change 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2) at hW₁
      nlinarith only [hW, hD, hD', hW₁, sq_nonneg σ]
    have hr' := le_of_lt (lt_of_not_ge hr')
    have hp : (2 / 27 : ℝ) ≤ r * d := by
      have h := mul_le_mul hr' hd' (by norm_num : (0 : ℝ) ≤ 1 / 3) hr.le
      norm_num at h
      exact h
    have he := (div_lt_iff₀ (sub_pos.mpr hprod)).mp hFee
    have hs : 16 * (r * d) < A ^ 2 * (1 - r * d) ^ 2 := by
      have h := (sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ 4 * √(r * d))
        (mul_pos hA₀ (sub_pos.mpr hprod)).le).mpr he
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hr hd).le] at h
      norm_num at h
      exact h
    have hs' : (1 - r * d) ^ 2 ≤ ((25 / 27 : ℝ)) ^ 2 :=
      (sq_le_sq₀ (sub_pos.mpr hprod).le (by norm_num)).mpr (by linarith only [hp])
    have hs'' := mul_le_mul_of_nonneg_left hs' (sq_nonneg A)
    nlinarith only [hs, hs'', hp, hA₂]
  have hShift : σ - r * (1 + d) < 4 * r * d := by
    have hXδ : 0 < (1 - d) / (1 + d) * X := by positivity
    have hsmall := mul_lt_mul_of_pos_left
      (show (1 - d) / (1 + d) * X < θ + r + (1 - d) / (1 + d) * X by linarith only [hθ₀, hr]) hP
    have hfill := mul_le_mul_of_nonneg_left
      (show 2 * (1 + d) * (1 - r ^ 2) - 3 * A ^ 2 ≤ 2 * (1 + d) * (X * r) by
        nlinarith only [congrArg (fun t : ℝ ↦ 2 * (1 + d) * t) hrX, sq_nonneg A])
      (by positivity : 0 ≤ d / (1 + d) ^ 2)
    have h := hsmall.trans_le (hT.trans hfill)
    have hNum : (σ - r * (1 + d)) * (1 - d) < 2 * d * r * (1 + d) := by
      have hd' : 0 < 1 + d := by positivity
      have hleft : (θ - r) * ((1 - d) / (1 + d) * X) * (1 + d) ^ 2 =
          (σ - r * (1 + d)) * (1 - d) * X := by
        unfold θ
        field_simp [hd'.ne'] <;> ring
      have hright : d / (1 + d) ^ 2 * (2 * (1 + d) * (X * r)) * (1 + d) ^ 2 =
          (2 * d * r * (1 + d)) * X := by
        field_simp [hd'.ne'] <;> ring
      have hscaled := mul_lt_mul_of_pos_right h (sq_pos_of_pos hd')
      rw [hleft, hright] at hscaled
      exact lt_of_mul_lt_mul_right hscaled hX₀.le
    have hp := mul_pos (mul_pos hd hr) (show 0 < 1 - 3 * d by linarith only [hd₂])
    have hε : (σ - r * (1 + d)) * (1 - d) < 4 * r * d * (1 - d) := by
      nlinarith only [hNum, hp]
    exact lt_of_mul_lt_mul_right hε (sub_nonneg.mpr hd₁.le)
  have hδr : 0 ≤ d - σ * r := by
    have h₂ : d < r ^ 2 + 3 * A * r := by
      by_cases hr' : 1 / 7 ≤ r
      · have hR := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 7) hr' 3
        have hR' : d < 144 * r ^ 3 := by
          norm_num at hR
          linarith only [hR, hd₂]
        have hS : d < 12 * r * √(r * d) := by
          apply (sq_lt_sq₀ hd.le (by positivity)).mp
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hr hd).le]
          nlinarith only [mul_lt_mul_of_pos_right hR' hd]
        have hp := mul_lt_mul_of_pos_right hAroot (mul_pos (by norm_num : (0 : ℝ) < 3) hr)
        nlinarith only [hS, hp, sq_nonneg r]
      have hr' := le_of_lt (lt_of_not_ge hr')
      have hrs := (sq_le_sq₀ hr.le (by norm_num : (0 : ℝ) ≤ 1 / 7)).mpr hr'
      have hS : 48 / 49 ≤ X * r := by nlinarith only [hrX, hrs]
      have hS₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 48 / 49) (mul_pos hX₀ hr).le).mpr hS
      have hD : d * X ^ 2 ≤ 16 / 3 := by
        have h := mul_le_mul_of_nonneg_left hXquad hd.le
        have hh := (sq_le_sq₀ (by positivity : 0 ≤ 1 + d) (by norm_num : 0 ≤ (4 / 3 : ℝ))).mpr
          (by linarith only [hd₂])
        change 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2) at hW₁
        nlinarith only [h, hh, hW₁, sq_nonneg σ]
      have hR : d < 6 * r ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hD (sq_nonneg r)
        have hj := mul_le_mul_of_nonneg_left hS₂ hd.le
        nlinarith only [hh, hj, sq_pos_of_pos hr]
      have hAr := mul_pos (show 0 < A - 2 * r by linarith only [hA, hr']) hr
      nlinarith only [hR, hAr, sq_nonneg r]
    have hread : (1 - d) * (d - σ * r) = d * (r ^ 2 + 3 * A * r - d) := by
      change (1 - d) * σ = d * (X - 3 * A) at hW₂
      linear_combination -r * hW₂ - d * hrX
    exact (pos_of_mul_pos_right (hread.symm ▸ mul_pos hd (sub_pos.mpr h₂))
      (sub_nonneg.mpr hd₁.le)).le
  have hσ₂ : 7 * σ ^ 2 ≤ 16 * d := by
    let U := X - 3 * A
    have hU : 0 < U := sub_pos.mpr hX
    have h₁ : U ^ 2 ≤ X ^ 2 - 3 * A * X + 3 * A ^ 2 := by
      unfold U
      nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hA₀.le) hU.le, sq_nonneg A]
    have hW := mul_le_mul_of_nonneg_left h₁ hd.le
    change 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2) at hW₁
    have hMain : σ ^ 2 * (1 - d + d ^ 2) ≤ d * (1 + d) ^ 2 := by
      have he := congrArg (fun a : ℝ ↦ a ^ 2) hW₂
      change ((1 - d) * σ) ^ 2 = (d * U) ^ 2 at he
      nlinarith only [mul_le_mul_of_nonneg_left hW hd.le, mul_le_mul_of_nonneg_left hW₁ hd.le, he]
    have hD : 0 < 1 - d + d ^ 2 := by nlinarith only [hd, sq_nonneg (d - 1 / 2)]
    have hPrice : 7 * (1 + d) ^ 2 ≤ 16 * (1 - d + d ^ 2) := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 - 3 * d by linarith only [hd₂])
        (show 0 ≤ 9 - 3 * d by linarith only [hd₂])]
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [mul_le_mul_of_nonneg_left hPrice hd.le, hMain]
  exact ⟨hr₂, hd₂, hrd₁, hShift, hδr, hσ₂⟩

end SPR.N7
