import SPR.N7.DirectLargeProductBudget
import SPR.N7.DirectLargeDistanceDeficit
import SPR.N7.DirectLargeDistanceReadout
import SPR.N7.DirectLargePhysicalGap
import SPR.N7.LastWordEarlyRootDistance

/-!
# The large first-two-pole product pays the actual late comparison

The two early products and the third divided price use the same
three physical distances. They supply the exact geometric inputs to
the strict rational budget on the large-product branch.
-/

namespace SPR.N7

/-- The genuine lower contacts on the large-product branch give a
strictly positive physical slope and enough moving-point allowance. -/
theorem directLast_large_actual_budget {x s a y d e z f α β p κ : ℝ}
    (hx : 0 < x) (hxs : x < s) (hsa : s < a) (hay : a < y) (hyd : y < d)
    (hde : d < e) (hez : e < z) (hzf : z < f) (hβ : 0 < β)
    (hp : 13 / 2 ≤ p) (hκ : 0 < κ) :
    let S (t : ℝ) := √(lastWordLateDistanceSq α β t)
    let r := S x / S y
    let m := (S y - S x) / (y - x)
    let l := S x + m * (d - x)
    let j := ((S z - S y) / (z - y) - m) / (z - x)
    let χ := j * (d - x) * (z - d) / l
    let K := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
    let J := lastWordLateHeightSlope 0 x s a α β y d
    m = (p - 1) / (p + 1) → p⁻¹ < r →
    m ≤ (S z - S y) / (z - y) → (S z - S y) / (z - y) ≤ 1 →
    0 < lastWordDD x y z (fun t ↦ (f - t) * (e - t) * S t / t) →
    (s - x) * (a - x) * (f - x) = κ * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = κ * (d - y) * (e - y) * S y →
    0 < l ∧ 0 ≤ K ∧ 0 < J ∧ K * min 1 χ ≤ J := by
  let S (t : ℝ) := √(lastWordLateDistanceSq α β t)
  let r := S x / S y
  let m := (S y - S x) / (y - x)
  let l := S x + m * (d - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  let χ := j * (d - x) * (z - d) / l
  let K := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
  let J := lastWordLateHeightSlope 0 x s a α β y d
  change m = (p - 1) / (p + 1) → p⁻¹ < r →
    m ≤ (S z - S y) / (z - y) → (S z - S y) / (z - y) ≤ 1 →
    0 < lastWordDD x y z (fun t ↦ (f - t) * (e - t) * S t / t) →
    (s - x) * (a - x) * (f - x) = κ * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = κ * (d - y) * (e - y) * S y →
    0 < l ∧ 0 ≤ K ∧ 0 < J ∧ K * min 1 χ ≤ J
  intro hm hr hmz hmz₁ hThird hX hY
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let L := (S d ^ 2 / S y ^ 2) / (U d / U y)
  let w := (d - y) / (y - x)
  let h := (y - x) / S y
  let k := √(r * (1 + 1 / w))
  let γ := 2 / (p - 1)
  let δ := (1 - r) * γ
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 13 / 2).trans_le hp
  have hp' : 0 < p - 1 := by linarith only [hp]
  have hp₂ : 0 < p ^ 2 - 1 := by nlinarith only [hp, sq_nonneg (p - 13 / 2)]
  have hxy := hxs.trans (hsa.trans hay)
  have hy := hx.trans hxy
  have hdx := hxy.trans hyd
  have hS (t : ℝ) : 0 < S t := by unfold S lastWordLateDistanceSq; positivity
  have hS₂ (t : ℝ) : S t ^ 2 = lastWordLateDistanceSq α β t :=
    Real.sq_sqrt (by unfold lastWordLateDistanceSq; positivity)
  have hw : 0 < w := div_pos (sub_pos.mpr hyd) (sub_pos.mpr hxy)
  have hh : 0 < h := div_pos (sub_pos.mpr hxy) (hS y)
  have hm₀ : 0 < m := hm ▸ div_pos hp' (by positivity)
  have hm₁ : m < 1 := hm ▸ (div_lt_one (by positivity)).mpr (by linarith)
  have hm₂ : (2 / 3 : ℝ) ≤ m := hm ▸ (le_div_iff₀ (by positivity)).mpr (by linarith only [hp])
  have hmE : m * h = 1 - r := by
    unfold h m r
    field_simp [(sub_pos.mpr hxy).ne', (hS y).ne'] <;> ring
  have hSm : S x < S y := by
    have h := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hm₀
    simpa only [zero_mul, sub_pos] using h
  have hr₀ : 0 < r := div_pos (hS x) (hS y)
  have hr₁ : r < 1 := (div_lt_one (hS y)).mpr hSm
  have hh' : h ≤ 3 / 2 * (1 - r) := by
    have he := mul_le_mul_of_nonneg_right hm₂ hh.le
    linarith only [hmE, he]
  have hδ : h - (1 - r) = δ := by
    have hProduct := hmE
    rw [hm] at hProduct
    have he' : (p - 1) * h = (1 - r) * (p + 1) := by
      apply (div_eq_iff (show 0 < p + 1 by positivity).ne').mp
      simpa only [div_mul_eq_mul_div] using hProduct
    unfold δ γ
    field_simp [hp'.ne']
    linear_combination he'
  have hLambda : h ^ 2 - (1 - r) ^ 2 = δ * (2 * (1 - r) + δ) := by
    rw [← hδ]
    ring
  have hK : 0 ≤ K := by
    have h := mul_lt_mul_of_pos_left hr hp₀
    rw [mul_inv_cancel₀ hp₀.ne'] at h
    exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le)) hp₂.le)
  have hK₁ : K ≤ 1 := by
    unfold K
    suffices 2 * (p * r - 1) / (p ^ 2 - 1) ≤ 1 / 2 by linarith only [this]
    apply (div_le_iff₀ hp₂).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr₁.le hp₀.le, hp, sq_nonneg (p - 2)]
  have hJRead : J = 1 - (y / (y - x)) * ((L - 1) / w) := by
    have hUd : 0 < U d := by
      unfold U
      exact div_pos (mul_pos (sub_pos.mpr (hsa.trans (hay.trans hyd))) (sub_pos.mpr (hay.trans hyd)))
        (sub_pos.mpr hdx)
    have hUy : 0 < U y := by
      unfold U
      exact div_pos (mul_pos (sub_pos.mpr (hsa.trans hay)) (sub_pos.mpr hay)) (sub_pos.mpr hxy)
    unfold J lastWordLateHeightSlope lastWordLateHeight L w
    simp only [sub_zero, ← hS₂ y, ← hS₂ d]
    unfold U at *
    field_simp [hy.ne', (hy.trans hyd).ne', (sub_pos.mpr hxy).ne', (sub_pos.mpr hyd).ne', (sub_pos.mpr hdx).ne',
      (sub_pos.mpr (hay.trans hyd)).ne', (sub_pos.mpr (hsa.trans (hay.trans hyd))).ne',
      (sub_pos.mpr hay).ne', (sub_pos.mpr (hsa.trans hay)).ne', (hS y).ne', (hS d).ne'] <;> ring
  obtain ⟨hl, hχ₀, hsec⟩ := directLast_large_secant_cap hxy hyd (hde.trans hez) (hS x) (hS y)
    hm₀ hm₁ hmz hmz₁
  refine ⟨hl, hK, ?_⟩
  by_cases hL₀ : L ≤ 1
  · have hJ : 1 ≤ J := by
      rw [hJRead]
      have h := mul_nonpos_of_nonneg_of_nonpos (div_pos hy (sub_pos.mpr hxy)).le
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hL₀) hw.le)
      linarith only [h]
    have hKmin : K * min 1 χ ≤ K := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) χ) hK
    exact ⟨zero_lt_one.trans_le hJ, hKmin.trans (hK₁.trans hJ)⟩
  have hL₁ := lt_of_not_ge hL₀
  have hU := lastWord_early_root_distance_gt hxs hsa hay hyd hde (hez.trans hzf)
    (hS x) (hS y) hκ hX hY
  let b := √(r * w / (1 + w))
  change (1 + w) * (1 + b) ^ 2 < U d / U y at hU
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨hD, hT⟩ := directLast_large_distance_readout hxy hyd hβ
  change S d ^ 2 / S y ^ 2 = 1 + (1 + h ^ 2 - r ^ 2) * w + h ^ 2 * w ^ 2 at hD
  change h < 1 + r at hT
  have hTri : S d ^ 2 / S y ^ 2 < (1 + h * w) ^ 2 := by
    rw [hD]
    have h₁ := mul_lt_mul_of_pos_right hm₁ hh
    rw [one_mul, hmE] at h₁
    nlinarith only [mul_pos hw (mul_pos (show 0 < r + (1 - h) by linarith only [hT])
      (show 0 < r - (1 - h) by linarith only [h₁]))]
  have hDen : 0 < (1 + w) * (1 + b) ^ 2 := by positivity
  have hL := div_lt_div_of_pos_left (div_pos (sq_pos_of_pos (hS d)) (sq_pos_of_pos (hS y))) hDen hU
  have hDenEq : (1 + w) * (1 + b) ^ 2 = (√(1 + w) + √(r * w)) ^ 2 := by
    have hs : 0 < √(1 + w) := Real.sqrt_pos.mpr (by positivity)
    have he : √(1 + w) * b = √(r * w) := by
      unfold b
      rw [Real.sqrt_div (mul_pos hr₀ hw).le, mul_comm, div_mul_cancel₀ _ hs.ne']
    calc
      _ = (√(1 + w) * (1 + b)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = _ := by rw [mul_add, mul_one, he]
  have hShapePrice := hL.trans (div_lt_div_of_pos_right hTri hDen)
  rw [hDenEq] at hShapePrice
  have hk₁ : k < 1 := directLast_large_shape_lt_one hr₀ hr₁ hw hh' hL₁ hShapePrice (by positivity)
  have hk₂ : k ^ 2 = r * (1 + 1 / w) := Real.sq_sqrt (by positivity)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hrK : √r < k := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hk.le).mp
    rw [Real.sq_sqrt hr₀.le, hk₂]
    nlinarith only [mul_pos hr₀ (one_div_pos.mpr hw)]
  have hk₂₁ : k ^ 2 < 1 := by nlinarith only [(sq_lt_sq₀ hk.le zero_le_one).mpr hk₁]
  have hBound := directLast_third_price_origin_bound hx hxy hyd hde hez hzf (hS x) (hS y)
    hSm hmz hThird (hk₂ ▸ hk₂₁)
  change y / (y - x) < 1 / (1 - (r * (1 + 1 / w))) at hBound
  rw [← hk₂] at hBound
  change L < _ at hL
  rw [hD] at hL
  have hDef := directLast_large_deficit hr₀ hr₁ hw hk hk₂ hL
  rw [hLambda] at hDef
  change χ ≤ (h - (1 - r)) / (1 - r ^ 2 / (r * (1 + 1 / w))) at hsec
  rw [← hk₂, hδ] at hsec
  have hBudget := directLast_large_product_budget hp hr hr₁ hrK hk₁
    (div_pos (sub_pos.mpr hL₁) hw) (div_pos hy (sub_pos.mpr hxy)) hBound.le hχ₀ hDef hsec
  rw [hJRead]
  exact hBudget

end SPR.N7
