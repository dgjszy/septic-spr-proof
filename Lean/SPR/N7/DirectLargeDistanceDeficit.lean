import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The original two early contacts give a strict normalized deficit

The positive squared distance at the late contact has an exact
quadratic readout. The two-root lower bound first places the shape
parameter below one, then gives the strict quantity used by the late fee.
-/

namespace SPR.N7

/-- If the true late quotient exceeds one, its two early roots force
the shape parameter below one on a sufficiently steep first secant. -/
theorem directLast_large_shape_lt_one {r w h L : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hw : 0 < w) (hh : h ≤ (3 / 2) * (1 - r))
    (hL₁ : 1 < L)
    (hL : L < (1 + h * w) ^ 2 / (√(1 + w) + √(r * w)) ^ 2)
    (hH : 0 ≤ 1 + h * w) :
    √(r * (1 + 1 / w)) < 1 := by
  let v := √(1 - r)
  have hv : 0 < v := Real.sqrt_pos.mpr (sub_pos.mpr hr₁)
  have hv₂ : v ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr₁.le)
  have hv₁ : v < 1 := (sq_lt_sq₀ hv.le zero_le_one).mp (by rw [hv₂, one_pow]; linarith only [hr])
  have hS : 0 < √(1 + w) := Real.sqrt_pos.mpr (by positivity)
  have hR : 0 < √(r * w) := Real.sqrt_pos.mpr (mul_pos hr hw)
  have hDen : 0 < (√(1 + w) + √(r * w)) ^ 2 := sq_pos_of_pos (add_pos hS hR)
  have hdist := (one_lt_div hDen).mp (hL₁.trans hL)
  have hDist := (sq_lt_sq₀ (add_pos hS hR).le hH).mp hdist
  by_contra! hk
  have hKsq := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mpr hk
  rw [one_pow, Real.sq_sqrt (by positivity)] at hKsq
  have hwr : w * (1 - r) ≤ r := by
    have h := mul_le_mul_of_nonneg_right hKsq hw.le
    have he : r * (1 + 1 / w) * w = r * w + r := by
      field_simp [hw.ne'] <;> ring
    rw [one_mul, he] at h
    linarith only [h]
  have hSq : √(1 + w) ≤ v⁻¹ := by
    apply (sq_le_sq₀ hS.le (inv_pos.mpr hv).le).mp
    rw [Real.sq_sqrt (by positivity), inv_pow, ← one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hv)).mpr
    nlinarith only [hwr, hv₂, congrArg (fun x : ℝ ↦ w * x) hv₂]
  have hSq' : v ≤ √(r * w) / w := by
    have hrw : v ^ 2 ≤ r / w := by
      apply (le_div_iff₀ hw).mpr
      rw [hv₂, mul_comm]
      exact hwr
    apply (sq_le_sq₀ hv.le (div_pos hR hw).le).mp
    rw [div_pow, Real.sq_sqrt (mul_pos hr hw).le]
    convert hrw using 1
    field_simp [hw.ne']
  have hEq : (√(1 + w) - 1) / w = 1 / (1 + √(1 + w)) := by
    apply (div_eq_div_iff hw.ne' (show 0 < 1 + √(1 + w) by positivity).ne').mpr
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + w by positivity)]
  have hFrac : v / (1 + v) ≤ 1 / (1 + √(1 + w)) := by
    have h := one_div_le_one_div_of_le (show 0 < 1 + √(1 + w) by positivity) (add_le_add_right hSq 1)
    convert h using 1
    field_simp [hv.ne', (show 0 < 1 + v by positivity).ne'] <;> ring
  have hl : (3 / 2 : ℝ) * v ^ 2 < v / (1 + v) + v := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1 + v by positivity)
    rw [add_mul, div_mul_cancel₀ _ (show 0 < 1 + v by positivity).ne']
    nlinarith only [mul_pos (mul_pos hv (sub_pos.mpr hv₁)) (show 0 < 3 * v + 4 by positivity)]
  have hD : (√(1 + w) + √(r * w) - 1) / w < h := by
    apply (div_lt_iff₀ hw).mpr
    linarith only [hDist]
  have he : (√(1 + w) + √(r * w) - 1) / w =
      (√(1 + w) - 1) / w + √(r * w) / w := by ring
  rw [he, hEq] at hD
  linarith only [hD, hFrac, hSq', hl, hh, hv₂]

/-- The exact squared-distance numerator gives the strict normalized
deficit used in the large-product polynomial comparison. -/
theorem directLast_large_deficit {r w h k L : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hw : 0 < w)
    (hk : 0 < k) (hk₂ : k ^ 2 = r * (1 + 1 / w))
    (hL : L < (1 + (1 + h ^ 2 - r ^ 2) * w + h ^ 2 * w ^ 2) /
      ((1 + w) * (1 + √(r * w / (1 + w))) ^ 2)) :
    (L - 1) / w < 1 - 2 * k + r + (h ^ 2 - (1 - r) ^ 2) * k ^ 2 / (k + r) ^ 2 := by
  let b := √(r * w / (1 + w))
  have hwb : 0 < 1 + w := by positivity
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos (mul_pos hr hw) hwb)
  have hb₂ : b ^ 2 = r * w / (1 + w) := Real.sq_sqrt (by positivity)
  have hWk : w * k ^ 2 = r * (1 + w) := by
    rw [hk₂]
    field_simp [hw.ne'] <;> ring
  have hbk : b * k = r := by
    apply (sq_eq_sq₀ (mul_pos hb hk).le hr.le).mp
    rw [mul_pow, hb₂, div_mul_eq_mul_div, mul_assoc, hWk]
    field_simp [hwb.ne'] <;> ring
  have hb' : b = r / k := (eq_div_iff hk.ne').mpr hbk
  have hK : 0 < k ^ 2 - r := by
    rw [hk₂]
    linarith only [mul_pos hr (one_div_pos.mpr hw)]
  have hW : w = r / (k ^ 2 - r) := by
    apply (eq_div_iff hK.ne').mpr
    linarith only [hWk]
  let Q := 1 + (1 + h ^ 2 - r ^ 2) * w + h ^ 2 * w ^ 2
  let B := 1 - 2 * k + r + (h ^ 2 - (1 - r) ^ 2) * k ^ 2 / (k + r) ^ 2
  have hEq : (Q / ((1 + w) * (1 + b) ^ 2) - 1) / w = B := by
    unfold Q B
    rw [hb', hW]
    have hnear : 1 + r / (k ^ 2 - r) = k ^ 2 / (k ^ 2 - r) := by
      field_simp [hK.ne']
      ring
    have hnear' : 1 + r / k = (k + r) / k := by rw [add_div, div_self hk.ne']
    rw [hnear, hnear']
    field_simp [hr.ne', hk.ne', hK.ne', (add_pos hk hr).ne'] <;> ring
  have h := div_lt_div_of_pos_right (sub_lt_sub_right hL 1) hw
  exact h.trans_eq hEq

end SPR.N7
