import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The compensated late distance bounds the two true late offsets

The late distance has a strict square-root bound. The ordinary width
supplies the same factor at the first two late roots. The resulting
scalar inequalities retain both offsets even at a vanishing tilt.
-/

namespace SPR.N7

private theorem sqrt_two_sub_one_lt_five_twelfths : √(2 : ℝ) - 1 < 5 / 12 := by
  have h : √(2 : ℝ) < 17 / 12 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- The two late offsets are both strictly smaller than the
reference scale for the same width and compensated distance. -/
theorem originLast_late_offsets_lt_scale {h k N H K w fGap : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hk : 0 < k) (hN : 2 * k < N) (hN' : (6 * h - 2) * k ≤ N)
    (hH : 0 < H) (hHK : H ≤ K) (hw : N + 2 * H ≤ w)
    (hgap : K * (1 - h * H / w) < fGap)
    (hshort : fGap < (√(2 : ℝ) - 1) * (H + k)) :
    H < k ∧ K < k := by
  have hN₀ : 0 < N := by linarith only [hN, hk]
  have hNH : 0 < N + 2 * H := by positivity
  have hw₀ := hNH.trans_le hw
  have hshort' : fGap < (5 / 12) * (H + k) :=
    hshort.trans (mul_lt_mul_of_pos_right sqrt_two_sub_one_lt_five_twelfths (add_pos hH hk))
  have hfrac : h * H / w ≤ h * H / (N + 2 * H) := by
    exact div_le_div_of_nonneg_left (mul_pos hh hH).le hNH hw
  have hfrac' : h * H / (N + 2 * H) < 1 := by
    apply (div_lt_one hNH).mpr
    have h := mul_lt_mul_of_pos_right hh₁ hH
    linarith only [h, hH, hN₀]
  have htight : H * (1 - h * H / (N + 2 * H)) < (5 / 12) * (H + k) := by
    have hl := mul_le_mul hHK (sub_le_sub_left hfrac 1) (sub_pos.mpr hfrac').le
      (hH.trans_le hHK).le
    exact hl.trans_lt (hgap.trans hshort')
  have hHk : H < k := by
    by_contra! hkH
    have hclear : H * (N + (2 - h) * H) < (5 / 12) * (H + k) * (N + 2 * H) := by
      have hmul := mul_lt_mul_of_pos_right htight hNH
      have he : H * (1 - h * H / (N + 2 * H)) * (N + 2 * H) = H * (N + (2 - h) * H) := by
        field_simp [hNH.ne']
        ring
      simpa only [he] using hmul
    have hlin : 0 < (7 / 12 : ℝ) * N - (5 / 6) * k := by linarith only [hN, hk]
    have hquad : 0 < (7 / 6 : ℝ) - h := by linarith only [hh₁]
    have hH₂ := (sq_le_sq₀ hk.le hH.le).mpr hkH
    have hbase := mul_nonneg hk.le (sub_nonneg.mpr hN')
    have h₁ := mul_nonneg (sub_nonneg.mpr hH₂) hquad.le
    have h₂ := mul_nonneg (sub_nonneg.mpr hkH) hlin.le
    nlinarith only [hclear, hbase, h₁, h₂]
  have hfrac₆ : h * H / w ≤ 1 / 6 := by
    have hnK : 0 < N + 2 * k := by positivity
    have hL : h * H / (N + 2 * H) ≤ h * k / (N + 2 * k) := by
      apply (div_le_div_iff₀ hNH hnK).mpr
      nlinarith only [mul_nonneg (mul_pos hh hN₀).le (sub_nonneg.mpr hHk.le)]
    have hR : h * k / (N + 2 * k) ≤ 1 / 6 := (div_le_iff₀ hnK).mpr (by linarith only [hN'])
    exact hfrac.trans (hL.trans hR)
  have hK := hH.trans_le hHK
  have hPay : (5 / 6 : ℝ) * K ≤ K * (1 - h * H / w) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac₆ 1) hK.le
    linarith only [h]
  have h := hPay.trans_lt (hgap.trans hshort')
  exact ⟨hHk, by linarith only [h, hHk]⟩

/-- Once the actual last root is after the same filled late offset,
both offsets satisfy the sharper square-root bound. -/
theorem originLast_late_offsets_lt_sqrt {k H K fGap : ℝ}
    (hk : 0 < k) (hHK : H ≤ K) (hgap : K < fGap)
    (hshort : fGap < (√(2 : ℝ) - 1) * (H + k)) :
    H < k / √(2 : ℝ) ∧ K < k / √(2 : ℝ) := by
  have hS : 1 < √(2 : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hS₀ : 0 < √(2 : ℝ) := zero_lt_one.trans hS
  have hS₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := (hgap.trans hshort).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_left hHK k) (sub_nonneg.mpr hS.le))
  have he : K < k / √(2 : ℝ) := by
    apply (lt_div_iff₀ hS₀).mpr
    have heq : (√(2 : ℝ) - 1) * (K + k) - K =
        (√(2 : ℝ) - 1) * (k - K * √(2 : ℝ)) := by
      linear_combination K * hS₂
    have hp := sub_pos.mpr h
    rw [heq] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp (sub_pos.mpr hS).le)
  exact ⟨hHK.trans_lt he, he⟩

end SPR.N7
