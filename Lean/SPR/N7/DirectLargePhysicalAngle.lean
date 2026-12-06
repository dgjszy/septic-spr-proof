import SPR.N7.LastWordLateHeightCharge
import SPR.N7.LastWordTerminalSecant

/-!
# The actual middle pole pays part of the direct angular cost

At the physical origin the late residual-ratio reading forces a
strict angular bound at the middle pole. The same bound remains
valid for every physical late contact to its right.
-/

namespace SPR.N7

/-- The genuine late angular fee is at least the middle-pole ratio
when the original physical origin is strictly before the cutoff. -/
theorem directLast_large_angle {α β t v : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hv : 1 < v) (hA : β / v < α)
    (ht : (β / 2) * (v - v⁻¹) ≤ t - α) :
    (v ^ 2 - 1) / (v ^ 2 + 1) < t * (t - α) / lastWordLateDistanceSq α β t := by
  let l := β / 2
  let y := l * (v - v⁻¹)
  let S (s : ℝ) := √(s ^ 2 + β ^ 2)
  let d := t - α
  have hv₀ := zero_lt_one.trans hv
  have hvi : v⁻¹ < 1 := (inv_lt_one₀ hv₀).mpr hv
  have hl : 0 < l := half_pos hβ
  have hy : 0 < y := mul_pos hl (sub_pos.mpr (hvi.trans hv))
  have hd := hy.trans_le ht
  have hS (s : ℝ) : 0 < S s := Real.sqrt_pos.mpr (by positivity)
  have hSy : S y = l * (v + v⁻¹) := by
    apply (sq_eq_sq₀ (hS y).le (by positivity)).mp
    unfold S y l
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hv₀.ne'] <;> ring
  have hαY : S y < y + α := by
    rw [hSy]
    unfold y l
    rw [div_eq_mul_inv] at hA
    linarith only [hA]
  have hαD : S d < d + α := by
    apply (sq_lt_sq₀ (hS d).le (add_pos hd hα).le).mp
    have h₁ := (sq_lt_sq₀ (hS y).le (add_pos hy hα).le).mpr hαY
    unfold S at h₁ ⊢
    rw [Real.sq_sqrt (by positivity)] at h₁ ⊢
    change y ≤ d at ht
    change d ^ 2 + β ^ 2 < (d + α) ^ 2
    nlinarith only [h₁, mul_nonneg hα.le (sub_nonneg.mpr ht)]
  have hRatio : y / S y ≤ d / S d := by
    apply (sq_le_sq₀ (div_pos hy (hS y)).le (div_pos hd (hS d)).le).mp
    rw [div_pow, div_pow]
    have hSy₂ : S y ^ 2 = y ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    have hSd₂ : S d ^ 2 = d ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [hSy₂, hSd₂]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sq_nonneg β)
      (sub_nonneg.mpr ((sq_le_sq₀ hy.le hd.le).mpr ht))]
  have hyR : y / S y = (v ^ 2 - 1) / (v ^ 2 + 1) := by
    rw [hSy]
    unfold y
    rw [mul_div_mul_left _ _ hl.ne']
    apply (div_eq_div_iff (by positivity : v + v⁻¹ ≠ 0) (by positivity)).mpr
    field_simp [hv₀.ne'] <;> ring
  have htR : t * (t - α) / lastWordLateDistanceSq α β t = (d + α) * d / S d ^ 2 := by
    have hSd₂ : S d ^ 2 = d ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [hSd₂]
    unfold d lastWordLateDistanceSq
    ring
  rw [← hyR, htR]
  apply hRatio.trans_lt
  apply (div_lt_div_iff₀ (hS d) (sq_pos_of_pos (hS d))).mpr
  nlinarith only [mul_pos (mul_pos hd (hS d)) (sub_pos.mpr hαD)]

end SPR.N7
