import SPR.N7.DirectLastFirstPoleBound
import SPR.N7.DirectLastHeadCaps

/-!
# Parameter ranges forced by a genuinely high physical origin

The last two true poles bound the original origin and the residual
root product. The exact normalized first height bounds the original
first contact before using any small-frequency comparison.
-/

namespace SPR.N7

/-- The origin and center range follows from the reference poles alone. -/
theorem directLast_high_origin_range {h A u v w : ℝ}
    (hh : 0 < h) (hh₂ : 1 / 3 ≤ h ^ 2)
    (hA : 0 < A) (hAh : A * h = 1 - h ^ 2)
    (hhu : h < u) (huv : u < v) (hvw : v < w) (hP : u * v < 13 / 2)
    (hLate : 2 * (v + w) < A * (v * w - 1)) :
    h ^ 2 < 13 / 17 ∧ 1 / 4 < A ∧ A ^ 2 ≤ 4 / 3 ∧ A < 7 / 6 := by
  have hu := hh.trans hhu
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hAv : 2 < A * v := by
    apply lt_of_mul_lt_mul_right _ hw.le
    nlinarith only [hLate, hv, hA]
  have hH : h ^ 2 < 13 / 17 := by
    have h₁ := mul_lt_mul_of_pos_left hAv hh
    have h₂ : h * (A * v) < A * (13 / 2) := by
      have h₀ := (mul_lt_mul_of_pos_right hhu hv).trans hP
      nlinarith only [mul_lt_mul_of_pos_left h₀ hA]
    have h₃ := mul_lt_mul_of_pos_right (h₁.trans h₂) hh
    linarith only [show 2 * h ^ 2 < (13 / 2 : ℝ) * (A * h) by nlinarith only [h₃], hAh]
  have hhB : h < 9 / 10 := by
    apply (sq_lt_sq₀ hh.le (by norm_num)).mp
    nlinarith only [hH]
  have hAl : 1 / 4 < A := by
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [hH, hhB, hAh]
  have hAb : A ^ 2 ≤ 4 / 3 := by
    have hSq := congrArg (fun a : ℝ ↦ a ^ 2) hAh
    have h₁ : 0 ≤ 1 - h ^ 2 := hAh ▸ (mul_pos hA hh).le
    have h₂ := (sq_le_sq₀ h₁ (by norm_num : (0 : ℝ) ≤ 2 / 3)).mpr
      (by linarith only [hh₂] : 1 - h ^ 2 ≤ (2 : ℝ) / 3)
    nlinarith only [hSq, h₂, mul_le_mul_of_nonneg_left hh₂ (sq_nonneg A)]
  have hAu : A < 7 / 6 := by
    apply (sq_lt_sq₀ hA.le (by norm_num)).mp
    nlinarith only [hAb]
  exact ⟨hH, hAl, hAb, hAu⟩

/-- The high-origin physical bounds follow from the two original pole fees. -/
theorem directLast_high_origin_bounds {h A r d u v w : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hh₂ : 1 / 3 ≤ h ^ 2)
    (hA : 0 < A) (hAh : A * h = 1 - h ^ 2)
    (hr : 0 < r) (hd : 0 < d) (hhu : h < u) (huv : u < v) (hvw : v < w)
    (hP : u * v < 13 / 2) (hroot : r * d * (u * v * w) < 1)
    (hLate : 2 * (v + w) < A * (v * w - 1)) :
    h ^ 2 < 13 / 17 ∧ 1 / 4 < A ∧ A < 7 / 6 ∧ r * d < 1 / 8 ∧
      16 * h * (r * d) < A ^ 2 := by
  have hu := hh.trans hhu
  have hv := hu.trans huv
  have hw := hv.trans hvw
  obtain ⟨hH, hAl, hAb, hAu⟩ := directLast_high_origin_range hh hh₂ hA hAh hhu huv hvw hP hLate
  have hrd : (r * d * h) * (v * w) < 1 := by
    have h := mul_lt_mul_of_pos_right hhu (mul_pos (mul_pos hr hd) (mul_pos hv hw))
    nlinarith only [h, hroot]
  have hdh := mul_pos hd hh
  have hFin : 4 * √(r * (d * h)) / (1 - r * (d * h)) < A := by
    apply directLast_late_center_fee hA hr hdh hv hw _ hLate
    simpa only [mul_assoc] using hrd
  have hvw₁ : 1 < v * w := by
    have h := (mul_pos (by norm_num : (0 : ℝ) < 2) (add_pos hv hw)).trans hLate
    exact sub_pos.mp (pos_of_mul_pos_right h hA.le)
  have hProd : r * (d * h) < 1 := by
    have h₁ := mul_lt_mul_of_pos_left hvw₁ (mul_pos hr hdh)
    simpa only [mul_assoc, mul_one] using lt_trans (by simpa only [mul_one] using h₁)
      (show r * (d * h) * (v * w) < 1 by simpa only [mul_assoc] using hrd)
  obtain ⟨_, hBound⟩ := directLast_late_center_product hA hr hdh hProd hFin
  have hStrict : 16 * h * (r * d) < A ^ 2 := by linarith only [hBound]
  have hEighth : r * d < 1 / 8 := by
    by_contra! hRd
    have hhL : 15 / 26 < h := by
      apply (sq_lt_sq₀ (by norm_num) hh.le).mp
      nlinarith only [hh₂]
    have hLower : 15 / 208 < r * (d * h) := by
      have h₁ := mul_le_mul_of_nonneg_right hRd hh.le
      linarith only [h₁, hhL]
    have hR := (div_lt_iff₀ (sub_pos.mpr hProd)).mp hFin
    have hS := (sq_lt_sq₀ (by positivity : 0 ≤ 4 * √(r * (d * h)))
      (mul_pos hA (sub_pos.mpr hProd)).le).mpr hR
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hr hdh).le] at hS
    have hV := (sq_lt_sq₀ (sub_pos.mpr hProd).le (by norm_num : (0 : ℝ) ≤ 193 / 208)).mpr
      (by linarith only [hLower] : 1 - r * (d * h) < (193 : ℝ) / 208)
    have hVal := mul_le_mul hAb hV.le (sq_nonneg (1 - r * (d * h))) (by norm_num : (0 : ℝ) ≤ 4 / 3)
    nlinarith only [hS, hLower, hVal]
  exact ⟨hH, hAl, hAu, hEighth, hStrict⟩

/-- The genuine first height bounds the original early position by
nine tenths, and by seven twelfths when the center is below one. -/
theorem directLast_high_origin_frequency_cap {h A u v w s : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hh₂ : 1 / 3 ≤ h ^ 2)
    (hA : A = directPhysicalEndpoint h) (hAl : 1 / 4 < A) (hAu : A < 7 / 6)
    (hhu : h < u) (hu₁ : u ≤ 1) (huv : u < v) (hw : 0 < w) (hw₁ : w ≤ h⁻¹)
    (hP : u * v ≤ 13 / 2) (hs : 0 < s)
    (hHead : directLastRelativeFrequency A s <
      directLastFirstHeight (directCayley h u) (directCayley h v) w) :
    s < 9 / 10 ∧ (A < 1 → 8 / 13 < h ∧ s < 7 / 12) := by
  have hSat := directLast_first_height_saturate hh hhu huv hw hw₁ hP
  have hCap := directLast_high_origin_first_height_cap hh hh₁ hhu hu₁
    (by linarith only [hh₂])
  have hAt : directPhysicalEndpoint h ≤ 6 / 5 := by rw [← hA]; linarith only [hAu]
  obtain ⟨hDen, hVal⟩ := directLast_high_origin_height_exact hh hh₁ hAt
  rw [← hA] at hDen hVal
  have hUpper : s < directLastHighOriginCap A := by
    have h := hHead.trans_le (hSat.trans hCap)
    rw [hVal] at h
    by_contra! hcontra
    rcases hcontra.eq_or_lt with he | he
    · rw [he] at h
      exact lt_irrefl _ h
    exact h.not_gt (directLast_relativeFrequency_lt hDen he)
  have hR := directLast_highOriginCap_lt hAl.le hAu (by norm_num : (7 : ℝ) / 6 ≤ 6 / 5)
  have hR' : directLastHighOriginCap (7 / 6) < 9 / 10 := by norm_num [directLastHighOriginCap]
  refine ⟨hUpper.trans (hR.trans hR'), ?_⟩
  intro h₁
  have hL : 8 / 13 < h := by
    by_contra! h'
    have hA' : A * h = 1 - h ^ 2 := by rw [hA]; unfold directPhysicalEndpoint; field_simp [hh.ne']
    have hi := mul_lt_mul_of_pos_right h₁ hh
    have hs := (sq_le_sq₀ hh.le (by norm_num : (0 : ℝ) ≤ 8 / 13)).mpr h'
    nlinarith only [hi, hA', h', hs]
  have hQ := directLast_highOriginCap_lt hAl.le h₁ (by norm_num : (1 : ℝ) ≤ 6 / 5)
  exact ⟨hL, hUpper.trans (hQ.trans (by norm_num [directLastHighOriginCap]))⟩

end SPR.N7
