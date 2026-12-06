import SPR.N7.OriginLastLateOffsetBounds
import SPR.N7.OriginLastFilledLateFactors
import SPR.N7.OriginLastClosedParameterRegion

/-!
# The compensated late gap fixes the small terminal parameter region

The constant companion is frozen at the true first late root.
Its two offsets and the actual last cubic sign give both bounds on
the same reference pole, which place the terminal comparison in its
verified closed domain.
-/

namespace SPR.N7

/-- From the actual compensated gap and filled cubic, recover the
small terminal region and the two-sided final-pole bound. -/
theorem originLast_small_window {c k H K w g M f : ℝ}
    (hc : 0 < c) (hc₁ : c < 3 / 4) (hk : 0 < k)
    (hH : 0 < H) (hHK : H < K) (hHK₁ : H * K ≤ 1)
    (hw : k⁻¹ < w) (hg : 0 ≤ g)
    (hSum : w = k⁻¹ + c * k + H + K + g)
    (hP : w * g = (1 - c) * (1 - H * K))
    (hN₂ : 2 * k < k⁻¹ + c * k)
    (hN₆ : (6 * (1 - c) - 2) * k ≤ k⁻¹ + c * k)
    (hM : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c -
      (1 - c) / (c * w))
    (hFirst : 2 * c * k < M)
    (hR₃ : 3 * (1 - c) * k ^ 2 ≤ 1) (hV : (1 + c) * k ^ 2 ≤ 1)
    (hSmall : k ^ 2 < c / (2 * (1 - c) ^ 2) ∨ k ^ 2 < 4 / (25 * (1 - c)))
    (hdz : k⁻¹ + c * k + H < w - (1 - c) / w) (hzf : w - (1 - c) / w < f)
    (hGap : f - (k⁻¹ + c * k + H) < (√(2 : ℝ) - 1) * (H + k))
    (hFilled : originLastFilledP (1 - c) (k⁻¹ + c * k) w g f ≤ 0) :
    let ℓ := H / k
    k ∈ Set.Icc 0 (5 / 6) ∧ c ∈ Set.Icc (k / 2) (3 / 4) ∧ ℓ ∈ Set.Icc 0 (5 / 7) ∧
      ℓ ^ 2 ≤ 1 / 2 ∧ ℓ < 1 ∧ H < f - (k⁻¹ + c * k + H) ∧
      1 + (c + 2 * ℓ) * k ^ 2 ≤ k * w ∧
      k * w < (7 + 10 * ((1 + ℓ) * k ^ 2)) / 7 := by
  let h := 1 - c
  let N := k⁻¹ + c * k
  let ℓ := H / k
  have hc' : c < 1 := hc₁.trans (by norm_num)
  have hh : 0 < h := sub_pos.mpr hc'
  have hh₁ : h < 1 := sub_lt_self _ hc
  have hw₀ := (inv_pos.mpr hk).trans hw
  have hK := hH.trans hHK
  have hN : 0 < N := by unfold N; positivity
  have hdN : N < N + H := lt_add_of_pos_right N hH
  have hNd : N < f := hdN.trans (hdz.trans hzf)
  have hδ : w - (N + H + K) = g := by linarith only [hSum]
  have hzg : w - h / w - (N + H) = K * (1 - h * H / w) := by
    have hde : g = h * (1 - H * K) / w := by
      apply (eq_div_iff hw₀.ne').mpr
      linarith only [hP]
    have hge : g - h / w = -(K * (h * H / w)) := by rw [hde]; ring
    linarith only [hδ, hge]
  have hw₂ : N + H + K ≤ w := by linarith only [hSum, hg]
  have hfGap : 0 < f - (N + H) := sub_pos.mpr (hdz.trans hzf)
  have hZ : K * (1 - h * H / w) < f - (N + H) := by
    rw [← hzg]
    linarith only [hzf]
  have hw₂' : N + 2 * H ≤ w := by linarith only [hw₂, hHK]
  obtain ⟨hHk, hKk⟩ := originLast_late_offsets_lt_scale hh hh₁ hk hN₂ hN₆ hH hHK.le hw₂' hZ hGap
  have hHead : 0 < N - (2 * h - 1) * (H + K) := by
    have h₁ := mul_le_mul_of_nonneg_right (show 2 * h - 1 ≤ 1 by linarith only [hh₁])
      (add_nonneg hH.le hK.le)
    linarith only [hHk, hKk, hN₂, h₁]
  have hfK := originLast_last_after_filled_offsets hh hH hK hHK₁ hN.le hNd.le hHead hSum hP hFilled
  have hTail : H < f - (N + H) := by linarith only [hfK, hHK]
  have hKs : K < (√(2 : ℝ) - 1) * (H + k) := by linarith only [hfK, hGap]
  have hs₂ : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hKf : K < f - (N + H) := by linarith only [hfK]
  have hHsqrt := (originLast_late_offsets_lt_sqrt hk hHK.le hKf hGap).1
  have hℓ₂ : ℓ ^ 2 ≤ 1 / 2 := by
    have hℓS : ℓ < (√(2 : ℝ))⁻¹ := by
      apply (div_lt_iff₀ hk).mpr
      simpa only [div_eq_mul_inv, mul_comm] using hHsqrt
    have h := (sq_lt_sq₀ (div_pos hH hk).le (inv_pos.mpr hs).le).mpr hℓS
    rw [inv_pow, hs₂] at h
    simpa only [one_div] using h.le
  have hℓ₁ : ℓ < 1 := (div_lt_one hk).mpr hHk
  have hℓk : ℓ * k = H := by unfold ℓ; rw [div_mul_cancel₀ _ hk.ne']
  have hWlo : 1 + (c + 2 * ℓ) * k ^ 2 ≤ k * w := by
    have h₁ := mul_le_mul_of_nonneg_left hw₂ hk.le
    have h₂ := mul_le_mul_of_nonneg_left hHK.le hk.le
    have h₃ : k * N = 1 + c * k ^ 2 := by
      unfold N
      rw [mul_add, mul_inv_cancel₀ hk.ne']
      ring
    rw [mul_add, mul_add, h₃] at h₁
    nlinarith only [h₁, h₂, congrArg (fun x : ℝ ↦ x * k) hℓk]
  have hγ : k * g ≤ h * k ^ 2 := by
    have hγw : g ≤ h / w := by
      apply (le_div_iff₀ hw₀).mpr
      rw [mul_comm g w, hP]
      nlinarith only [mul_nonneg hh.le (mul_nonneg hH.le hK.le)]
    have hγk : h / w ≤ h * k := by
      simpa only [div_inv_eq_mul] using div_le_div_of_nonneg_left hh.le (inv_pos.mpr hk) hw.le
    nlinarith only [mul_le_mul_of_nonneg_left (hγw.trans hγk) hk.le]
  have hWsqrt : k * w < 1 + √(2 : ℝ) * ((1 + ℓ) * k ^ 2) := by
    have h1 := mul_lt_mul_of_pos_left hKs hk
    have h2 := congrArg (fun t : ℝ ↦ k * t) hSum
    change k * w = k * (k⁻¹ + c * k + H + K + g) at h2
    simp only [mul_add, mul_inv_cancel₀ hk.ne'] at h2
    have h3 := congrArg (fun x : ℝ ↦ x * k) hℓk
    have h4 := congrArg (fun x : ℝ ↦ √(2 : ℝ) * (x * k)) hℓk
    unfold h at hγ
    nlinarith only [h1, h2, h3, h4, hγ]
  have hS7 : √(2 : ℝ) < 10 / 7 := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mpr (by norm_num)
  have hX : 0 < (1 + ℓ) * k ^ 2 := by positivity
  have hWhi : k * w < (7 + 10 * ((1 + ℓ) * k ^ 2)) / 7 := by
    linarith only [hWsqrt, mul_lt_mul_of_pos_right hS7 hX]
  have hℓ5 : ℓ ≤ 5 / 7 := by
    apply (sq_le_sq₀ (div_pos hH hk).le (by norm_num : (0 : ℝ) ≤ 5 / 7)).mp
    linarith only [hℓ₂]
  have hW₅ : k * w < 1 + (5 / 2 : ℝ) * k ^ 2 := by
    have hp := mul_le_mul_of_nonneg_right hℓ5 (sq_nonneg k)
    linarith only [hWhi, hp, sq_pos_of_pos hk]
  have hm : 2 * M = w / h - (1 - 2 * c) * (1 / k + c * k) / c - h / (c * w) := by
    unfold h
    rw [hM, one_div]
    ring
  have hHeight := originLast_firstHeight_width_readout hh hc hk hw₀ hm hFirst
  obtain ⟨hk₆, hc₄, hℓ₇⟩ := originLast_region_of_height ⟨hc.le, hc₁.le⟩ hk
    (div_pos hH hk).le hℓ₂ hR₃ hV hSmall (mul_pos hk hw₀) hW₅ hHeight
  exact ⟨hk₆, hc₄, hℓ₇, hℓ₂, hℓ₁, hTail, hWlo, hWhi⟩

end SPR.N7
