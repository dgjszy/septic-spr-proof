import SPR.N7.DirectLastMiddleWindow

/-!
# The middle pole on the remaining physical-origin interval

On the larger origin interval a small middle pole would bound all
three real pole parameters. The true first height would then fall
strictly below the same early contact.
-/

namespace SPR.N7

/-- The true first height forces the middle parameter beyond four
thirds when the origin parameter is between four ninths and one half. -/
theorem directLast_medium_middle_window {h u v w s : ℝ}
    (hh : 4 / 9 < h) (hh₁ : h < 1 / 2) (hhu : h < u) (huv : u < v)
    (hw : 0 < w) (hw₁ : w < h⁻¹)
    (hs : s ^ 2 - (u + v) * s + 2 * (1 + u * v) < 0) (hsu : 2 * u < s)
    (hhead :
      let U := directCayley h u
      let V := directCayley h v
      let T := directPhysicalEndpoint h
      (T * s - 4) / (T + s) <
        ((U - U⁻¹) + (V - V⁻¹) + (w - w⁻¹) + (U * V * w - (U * V * w)⁻¹)) / 2) :
    let V := directCayley h v
    4 / 3 < V ∧ 16 / 9 < h + V := by
  let U := directCayley h u
  let V := directCayley h v
  let T := directPhysicalEndpoint h
  have hh₀ : 0 < h := (by norm_num : (0 : ℝ) < 4 / 9).trans hh
  have hu := hh₀.trans hhu
  have hv := hu.trans huv
  have hU : 0 < U := div_pos (sub_pos.mpr hhu) (by positivity)
  have hV : 0 < V := div_pos (sub_pos.mpr (hhu.trans huv)) (by positivity)
  suffices hV' : 4 / 3 < V from ⟨hV', by linarith only [hh, hV']⟩
  by_contra! hV'
  have hbound : v < 11 / 2 := by
    have h := (div_le_iff₀ (show 0 < 1 + _ * v by positivity)).mp hV'
    have hprod := mul_pos hv (sub_pos.mpr hh₁)
    linarith only [h, hh₁, hprod]
  obtain ⟨hD, h₃⟩ := directLast_early_discriminant hu huv hs
  have hU₀ : u < 3 / 4 := by
    by_contra! h
    have hh' := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 6 * v - u - 3 / 4 by linarith only [h₃, h])
    have hV₂ := mul_pos (sub_pos.mpr hbound)
      (show 0 < (11 / 2 : ℝ) + v - 6 * (3 / 4) by linarith only [hv])
    nlinarith only [hD, hh', hV₂]
  have hU₁ : U < 11 / 48 := by
    unfold U directCayley
    apply (div_lt_iff₀ (show 0 < 1 + h * u by positivity)).mpr
    have h₁ : (11 / 48 : ℝ) * (1 + h * u) - (u - h) =
        (h - 4 / 9) * (1 + (11 / 48) * u) +
        (3 / 4 - u) * (1 - (11 / 48) * (4 / 9)) := by ring
    have h₂ := mul_pos (sub_pos.mpr hh) (show 0 < 1 + (11 / 48 : ℝ) * u by positivity)
    have h₄ := mul_pos (sub_pos.mpr hU₀) (by norm_num : (0 : ℝ) < 1 - (11 / 48) * (4 / 9))
    linarith only [h₁, h₂, h₄]
  have hw₂ : w < 9 / 4 := hw₁.trans (by
    have h := (inv_lt_inv₀ hh₀ (by norm_num : (0 : ℝ) < 4 / 9)).mpr hh
    norm_num at h ⊢
    exact h)
  have hMul : U * V * w < (11 / 48 : ℝ) * (4 / 3) * (9 / 4) :=
    mul_lt_mul (mul_lt_mul hU₁ hV' hV (by norm_num)) hw₂.le hw (by norm_num)
  have hvCap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a - a⁻¹ ≤ b - b⁻¹ :=
    sub_le_sub hab ((inv_le_inv₀ (ha.trans_le hab) ha).mpr hab)
  have hU₂ := hvCap hU hU₁.le
  have hV₂ := hvCap hV hV'
  have hW₂ := hvCap hw hw₂.le
  have hMul₂ := hvCap (mul_pos (mul_pos hU hV) hw) hMul.le
  norm_num at hU₂ hV₂ hW₂
  have hMP : U * V * w - (U * V * w)⁻¹ ≤ -(135 / 176 : ℝ) := by
    convert hMul₂ using 1 <;> norm_num
  have hT : 3 / 2 < T := by
    have h' := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hh₀).mpr hh₁
    norm_num at h'
    unfold T directPhysicalEndpoint
    linarith only [h', hh₁]
  have hs₀ : 8 / 9 < s := by linarith only [hh, hhu, hsu]
  have hsLow : -(48 / 43 : ℝ) < (T * s - 4) / (T + s) := by
    apply (lt_div_iff₀ (by positivity : 0 < T + s)).mpr
    nlinarith only [hT, hs₀, mul_pos (sub_pos.mpr hT) (sub_pos.mpr hs₀)]
  change (T * s - 4) / (T + s) <
    ((U - U⁻¹) + (V - V⁻¹) + (w - w⁻¹) + (U * V * w - (U * V * w)⁻¹)) / 2 at hhead
  linarith only [hU₂, hV₂, hW₂, hMP, hhead, hsLow]

end SPR.N7
