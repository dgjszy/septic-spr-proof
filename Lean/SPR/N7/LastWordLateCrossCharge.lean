import SPR.N7.LastWordLateHeightCharge

/-!
# The exact late cross term in the two-contact charge

Both late comparison factors are at least one. Their product
retains the two separate increments, and restoring the late distance
factors keeps the positive cross term from the original window.
-/

namespace SPR.N7

/-- The last source factor preserves the same strict late secant. -/
theorem lastWord_late_source_increment {y c z f : ℝ}
    (hyc : y < c) (hcz : c < z) (hzf : z < f) :
    (c - y) * (1 / (z - y) - 1 / (f - y)) ≤
      (z - y) * (f - c) / ((z - c) * (f - y)) - 1 := by
  have hyz := hyc.trans hcz
  have hyf := hyz.trans hzf
  have h₁ : 1 / (z - y) - 1 / (f - y) = (f - z) / ((z - y) * (f - y)) := by
    field_simp [sub_ne_zero.mpr hyz.ne', sub_ne_zero.mpr hyf.ne']
    ring
  have h₂ : (z - y) * (f - c) / ((z - c) * (f - y)) - 1 =
      (c - y) * (f - z) / ((z - c) * (f - y)) := by
    field_simp [sub_ne_zero.mpr hcz.ne', sub_ne_zero.mpr hyf.ne']
    ring
  rw [h₁, h₂, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_pos (sub_pos.mpr hyc) (sub_pos.mpr hzf)).le
    (mul_pos (sub_pos.mpr hcz) (sub_pos.mpr hyf))
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hyc.le _) (sub_pos.mpr hyf).le)

/-- Nonnegative normalized slope controls the original height ratio. -/
theorem lastWord_late_height_increment {o y c Hy Hc J : ℝ}
    (hoc : o < c) (hyc : y < c) (hHy : 0 < Hy) (hHc : 0 < Hc)
    (h : J ≤ (c - o) * (1 - Hy / Hc) / (c - y)) :
    (c - y) * J / (c - o) ≤ Hc / Hy - 1 := by
  have h₁ := (le_div_iff₀ (sub_pos.mpr hyc)).mp h
  have h₁' : (c - y) * J / (c - o) ≤ 1 - Hy / Hc := by
    apply (div_le_iff₀ (sub_pos.mpr hoc)).mpr
    linarith only [h₁]
  have h₂ : 1 - Hy / Hc ≤ Hc / Hy - 1 := by
    field_simp [hHy.ne', hHc.ne']
    nlinarith only [sq_nonneg (Hc - Hy)]
  exact h₁'.trans h₂

/-- The product of the two same-source factors pays the two
separate increments while keeping the late cross term. -/
theorem lastWord_late_cross_charge {o y c d e z f Hy Hc J P j M : ℝ}
    (hoc : o < c) (hyc : y < c) (hcd : c < d) (hde : d < e)
    (hez : e < z) (hzf : z < f) (hHy : 0 < Hy) (hHc : 0 < Hc) (hJ : 0 ≤ J)
    (hSlope : J ≤ (c - o) * (1 - Hy / Hc) / (c - y))
    (hM :
      let A := (d - y) / (d - c) * ((e - y) / (e - c))
      let Z := (z - y) * (f - c) / ((z - c) * (f - y))
      M = A * (Z * (Hc / Hy) - 1) / (c - y) +
        (c - y) / ((d - c) * (e - c)) + P / (c - o) - (1 + j) / (2 * (c - o))) :
    let A := (d - y) / (d - c) * ((e - y) / (e - c))
    (c - o) * M ≥
      A * (J + (c - o) * (1 / (z - y) - 1 / (f - y))) +
        (c - o) * (c - y) / ((d - c) * (e - c)) + P - (1 + j) / 2 := by
  let A := (d - y) / (d - c) * ((e - y) / (e - c))
  let Z := (z - y) * (f - c) / ((z - c) * (f - y))
  let T := 1 / (z - y) - 1 / (f - y)
  have hcz := hcd.trans (hde.trans hez)
  have hyz := hyc.trans hcz
  have hyf := hyz.trans hzf
  have hT : 0 ≤ T := sub_nonneg.mpr
    (one_div_le_one_div_of_le (sub_pos.mpr hyz) (sub_le_sub_right hzf.le y))
  have hZ : (c - y) * T ≤ Z - 1 := lastWord_late_source_increment hyc hcz hzf
  have hH := lastWord_late_height_increment hoc hyc hHy hHc hSlope
  have hH₁ : 0 ≤ Hc / Hy - 1 := (div_nonneg (mul_nonneg (sub_pos.mpr hyc).le hJ)
    (sub_pos.mpr hoc).le).trans hH
  have hZ₁ : 0 ≤ Z - 1 := (mul_nonneg (sub_pos.mpr hyc).le hT).trans hZ
  have hcross := mul_nonneg hZ₁ hH₁
  have hP : (c - y) * T + (c - y) * J / (c - o) ≤ Z * (Hc / Hy) - 1 := by
    nlinarith only [hZ, hH, hcross]
  have hPay : J + (c - o) * T ≤ (c - o) * (Z * (Hc / Hy) - 1) / (c - y) := by
    apply (le_div_iff₀ (sub_pos.mpr hyc)).mpr
    have hm : (J + (c - o) * T) * (c - y) =
        (c - o) * ((c - y) * T + (c - y) * J / (c - o)) := by
      have hne := (sub_pos.mpr hoc).ne'
      generalize c - o = ao at hne ⊢
      field_simp [hne]
      ring
    rw [hm]
    exact mul_le_mul_of_nonneg_left hP (sub_pos.mpr hoc).le
  have hA : 0 ≤ A := by
    unfold A
    exact (mul_pos (div_pos (sub_pos.mpr (hyc.trans hcd)) (sub_pos.mpr hcd))
      (div_pos (sub_pos.mpr (hyc.trans (hcd.trans hde))) (sub_pos.mpr (hcd.trans hde)))).le
  have hfinal := mul_le_mul_of_nonneg_left hPay hA
  have hM' : M = A * (Z * (Hc / Hy) - 1) / (c - y) +
      (c - y) / ((d - c) * (e - c)) + P / (c - o) - (1 + j) / (2 * (c - o)) := hM
  change A * (J + (c - o) * T) + (c - o) * (c - y) / ((d - c) * (e - c)) +
    P - (1 + j) / 2 ≤ (c - o) * M
  rw [hM']
  have hcollect :
      (c - o) * (A * (Z * (Hc / Hy) - 1) / (c - y) +
        (c - y) / ((d - c) * (e - c)) + P / (c - o) - (1 + j) / (2 * (c - o))) =
      A * ((c - o) * (Z * (Hc / Hy) - 1) / (c - y)) +
        (c - o) * (c - y) / ((d - c) * (e - c)) + P - (1 + j) / 2 := by
    have hne := (sub_pos.mpr hoc).ne'
    generalize c - o = ao at hne ⊢
    field_simp [hne]
  rw [hcollect]
  linarith only [hfinal]

end SPR.N7
