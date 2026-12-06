import SPR.N7.DirectEarlyResidualAllowance

/-!
# The first pole is strictly below one on the small-product cubic face

The original late root ratio bounds the residual pair. The exact
first early ratio contradicts the two-interval allowance if the
first true reference parameter is at least one.
-/

namespace SPR.N7

/-- Monotonicity in a nonnegative reference parameter, proved before
any of the ordinary width factors are replaced. -/
theorem directCayley_antitone_parameter {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) :
    directCayley b q ≤ directCayley a q := by
  unfold directCayley
  have hb := ha.trans hab
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hab, mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg q)]

/-- The original late-pole price bounds the small true residual
product by the corresponding smaller reciprocal root. -/
theorem directLast_late_center_fee {A r d v w : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hd : 0 < d) (hv : 0 < v) (hw : 0 < w)
    (hroot : r * d * (v * w) < 1)
    (hLate : 2 * (v + w) < A * (v * w - 1)) :
    4 * √(r * d) / (1 - r * d) < A := by
  let P := √(v * w)
  let b := √(r * d)
  have hP : 0 < P := Real.sqrt_pos.mpr (mul_pos hv hw)
  have hP₂ : P ^ 2 = v * w := Real.sq_sqrt (mul_pos hv hw).le
  have hb : 0 < b := Real.sqrt_pos.mpr (mul_pos hr hd)
  have hb₂ : b ^ 2 = r * d := Real.sq_sqrt (mul_pos hr hd).le
  have hW : 1 < v * w := sub_pos.mp (pos_of_mul_pos_right
    ((mul_pos (by norm_num) (add_pos hv hw)).trans hLate) hA.le)
  have hPair : (b * P) ^ 2 < 1 := by rw [mul_pow, hb₂, hP₂]; exact hroot
  have hPair' : b * P < 1 :=
    (sq_lt_sq₀ (mul_pos hb hP).le zero_le_one).mp (by simpa only [one_pow] using hPair)
  have hP₁ : 1 < P := (sq_lt_sq₀ zero_le_one hP.le).mp (by simpa only [one_pow, hP₂] using hW)
  have hInv : b < P⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hP).mpr hPair'
  have hInv₁ : P⁻¹ < 1 := (inv_lt_one₀ hP).mpr hP₁
  have hb₁ : b < 1 := hInv.trans hInv₁
  have hbD : 0 < 1 - b ^ 2 := by
    have h := (sq_lt_sq₀ hb.le zero_le_one).mpr hb₁
    linarith only [h]
  have hvw : 2 * P ≤ v + w := by
    apply (sq_le_sq₀ (by positivity) (add_pos hv hw).le).mp
    nlinarith only [hP₂, sq_nonneg (v - w)]
  have hFee : 4 * P / (P ^ 2 - 1) < A := by
    apply (div_lt_iff₀ (sub_pos.mpr (hP₂ ▸ hW))).mpr
    rw [hP₂]
    linarith only [hLate, hvw]
  have he : 4 * P / (P ^ 2 - 1) = 4 * P⁻¹ / (1 - P⁻¹ ^ 2) := by
    have h₁ : P ^ 2 - 1 ≠ 0 := (sub_pos.mpr (hP₂ ▸ hW)).ne'
    have h₂ : 1 - P⁻¹ ^ 2 ≠ 0 := by
      have h := (sq_lt_sq₀ (inv_pos.mpr hP).le zero_le_one).mpr hInv₁
      exact (show 0 < 1 - P⁻¹ ^ 2 by linarith only [h]).ne'
    field_simp [hP.ne', h₁, h₂] <;> ring
  rw [he] at hFee
  have horder : 4 * b / (1 - b ^ 2) < 4 * P⁻¹ / (1 - P⁻¹ ^ 2) := by
    have h₁ := (sq_lt_sq₀ hb.le (inv_pos.mpr hP).le).mpr hInv
    have h₂ := (sq_lt_sq₀ (inv_pos.mpr hP).le zero_le_one).mpr hInv₁
    exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hInv (by norm_num)) hbD).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by linarith only [h₂]) (by linarith only [h₁]))
  change 4 * b / (1 - r * d) < A
  rw [← hb₂]
  exact horder.trans hFee

/-- On the positive cubic-width face and the genuine small pole
product, the first true reference pole is below one. -/
theorem directLast_first_pole_lt_one {A r d σ u v w q : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hd₁ : d < 1)
    (hrU : r < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hq : 1 < q) (hdisc : σ ^ 2 < 4 * d) (hP : u * v < 13 / 2)
    (hroot : r * d * (u * v * w) < 1)
    (hLate : 2 * (v + w) < A * (v * w - 1))
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2))
    (hE : directCayley r q * directCayley u q * ((q ^ 2 + σ * q + d) /
      (1 - σ * q + d * q ^ 2)) * ((-directCayley v q) * (-directCayley w q)) = 1) : u < 1 := by
  by_contra! hu
  have hu₀ := hr.trans hrU
  have hv := hu₀.trans (huq.trans hqv)
  have hw := hv.trans hvw
  have hq₀ := zero_lt_one.trans hq
  have huV : v ≤ u * v := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hv.le
  have hV : v < 13 / 2 := huV.trans_lt hP
  have hqV := hqv.trans hV
  have hroot' : r * d * (v * w) < 1 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hv.le) hw.le) (mul_pos hr hd).le
    exact h.trans_lt hroot
  have hFee := directLast_late_center_fee hA hr hd hv hw hroot' hLate
  have hA₁ : 4 / 13 < A := by
    have h := (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hv hV)
    have h' : 2 < A * v := by
      apply lt_of_mul_lt_mul_right _ hw.le
      nlinarith only [hLate, hv, hA]
    have h₂ := (div_lt_iff₀ hv).mpr h'
    norm_num at h
    exact h.trans h₂
  let t := q - q⁻¹
  let M := directCayley r q * ((q ^ 2 + σ * q + d) / (1 - σ * q + d * q ^ 2)) / q ^ 3
  let B := q ^ 2 * (q - 1) * (13 / 2 - q) / ((1 + q) * (1 + (13 / 2) * q))
  obtain ⟨hB, hSmall⟩ := directLast_early_maximum_product hq hqV
  obtain ⟨hLarge, hMsmall⟩ := directLast_early_residual_allowance hA₁ hr hr₁ hd hd₁ hq hdisc hFee hW₂ hW₁
  have hR : 0 < (q ^ 2 + σ * q + d) / (1 - σ * q + d * q ^ 2) :=
    div_pos (by nlinarith only [sq_nonneg (2 * q + σ), hdisc]) (directResidual_early_den_pos hd hdisc q)
  have hTr : 0 < directCayley r q := div_pos (sub_pos.mpr (hrU.trans huq)) (by positivity)
  have hT₁ : 0 < directCayley u q := div_pos (sub_pos.mpr huq) (by positivity)
  obtain ⟨hT₂, _⟩ := directCayley_later_bound hq₀ hqv
  obtain ⟨_, hT₃⟩ := directCayley_later_bound hq₀ (hqv.trans hvw)
  have hM : 0 < M := div_pos (mul_pos hTr hR) (pow_pos hq₀ 3)
  have hProd₁ : 1 < M * (q ^ 2 * directCayley u q * (-directCayley v q)) := by
    have h := mul_lt_mul_of_pos_left hT₃ (show 0 < M * q ^ 3 * directCayley u q * (-directCayley v q) by positivity)
    have h1 : M * q ^ 3 * directCayley u q * (-directCayley v q) * (-directCayley w q) = 1 := by
      unfold M
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hq₀.ne')]
      linear_combination hE
    have h2 : M * q ^ 3 * directCayley u q * (-directCayley v q) * q⁻¹ =
        M * (q ^ 2 * directCayley u q * (-directCayley v q)) := by field_simp [hq₀.ne'] <;> ring
    simpa only [h1, h2] using h
  have hB' : B = q ^ 2 * directCayley 1 q * (-directCayley (13 / 2) q) := by
    unfold B directCayley
    field_simp [(show 0 < 1 + q by positivity).ne', (show 0 < 1 + (13 / 2 : ℝ) * q by positivity).ne'] <;> ring
  have hC₁ := directCayley_antitone_parameter zero_le_one hu hq₀
  have hC₂ : -directCayley v q ≤ -directCayley (13 / 2) q :=
    neg_le_neg (directCayley_antitone_parameter hv.le hV.le hq₀)
  have hT' : 0 < directCayley 1 q := hT₁.trans_le hC₁
  have hStep := mul_le_mul (mul_le_mul_of_nonneg_left hC₁ (sq_nonneg q))
    hC₂ hT₂.le (mul_nonneg (sq_nonneg q) hT'.le)
  rw [← hB'] at hStep
  have hProd := hProd₁.trans_le (mul_le_mul_of_nonneg_left hStep hM.le)
  have hB₀ : 0 ≤ B := by unfold B; positivity [sub_pos.mpr hqV, sub_pos.mpr hq]
  by_cases ht : 2 ≤ t
  · have h := mul_le_mul_of_nonneg_right (hLarge ht) hB₀
    linarith only [hProd, hB, h]
  have ht := lt_of_not_ge ht
  have h := mul_le_mul_of_nonneg_right (hMsmall ht) hB₀
  rw [mul_comm] at h
  linarith only [hProd, h, hSmall ht]

end SPR.N7
