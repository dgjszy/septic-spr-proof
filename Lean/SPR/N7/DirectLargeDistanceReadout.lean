import SPR.N7.LastWordLateHeightCharge

/-!
# Exact large-product distance and secant readouts

The original residual is a monic quadratic distance. Its three
physical readings give both the squared late distance and the
strict bound on the second divided difference.
-/

namespace SPR.N7

/-- The same quadratic distance gives the normalized polynomial
at the genuine late root. -/
theorem directLast_large_distance_readout {x y d α β : ℝ}
    (hxy : x < y) (hyd : y < d) (hβ : 0 < β) :
    let S (t : ℝ) := √(lastWordLateDistanceSq α β t)
    let w := (d - y) / (y - x)
    let h := (y - x) / S y
    let r := S x / S y
    S d ^ 2 / S y ^ 2 = 1 + (1 + h ^ 2 - r ^ 2) * w + h ^ 2 * w ^ 2 ∧
      h < 1 + r := by
  let S (t : ℝ) := √(lastWordLateDistanceSq α β t)
  let w := (d - y) / (y - x)
  let h := (y - x) / S y
  let r := S x / S y
  have hS (t : ℝ) : 0 < S t := by unfold S lastWordLateDistanceSq; positivity
  have hS₂ (t : ℝ) : S t ^ 2 = (t - α) ^ 2 + β ^ 2 := by
    unfold S lastWordLateDistanceSq
    exact Real.sq_sqrt (by positivity)
  have hGt (t : ℝ) : |t - α| < S t := by
    apply (sq_lt_sq₀ (abs_nonneg _) (hS t).le).mp
    rw [sq_abs, hS₂]
    linarith only [sq_pos_of_pos hβ]
  constructor
  · change S d ^ 2 / S y ^ 2 = 1 + (1 + h ^ 2 - r ^ 2) * w + h ^ 2 * w ^ 2
    unfold h r w
    rw [hS₂ d, div_pow, div_pow, div_pow, hS₂ x]
    field_simp [(hS y).ne', (sub_pos.mpr hxy).ne']
    linear_combination -(d - x) * hS₂ y
  · change h < 1 + r
    unfold h r
    apply (div_lt_iff₀ (hS y)).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hS y).ne']
    have h₁ := abs_add_le (y - α) (-(x - α))
    have hn : y - α + -(x - α) = y - x := by ring
    rw [hn, abs_neg, abs_of_pos (sub_pos.mpr hxy)] at h₁
    exact h₁.trans_lt (add_lt_add (hGt y) (hGt x))

/-- The original upper bound on the second secant gives the physical
moving-point interpolation bound with the exact large-product factor. -/
theorem directLast_large_secant_cap {x y d z : ℝ} {S : ℝ → ℝ}
    (hxy : x < y) (hyd : y < d) (hdz : d < z) (hSx : 0 < S x) (hSy : 0 < S y)
    (hSm : 0 < (S y - S x) / (y - x))
    (hS₁ : (S y - S x) / (y - x) < 1)
    (hJ₀ : (S y - S x) / (y - x) ≤ (S z - S y) / (z - y))
    (hJ₁ : (S z - S y) / (z - y) ≤ 1) :
    let w := (d - y) / (y - x)
    let h := (y - x) / S y
    let r := S x / S y
    let k₂ := r * (1 + 1 / w)
    let m := (S y - S x) / (y - x)
    let l := S x + m * (d - x)
    let j := ((S z - S y) / (z - y) - m) / (z - x)
    let χ := j * (d - x) * (z - d) / l
    0 < l ∧ 0 ≤ χ ∧ χ ≤ (h - (1 - r)) / (1 - r ^ 2 / k₂) := by
  let w := (d - y) / (y - x)
  let h := (y - x) / S y
  let r := S x / S y
  let k₂ := r * (1 + 1 / w)
  let m := (S y - S x) / (y - x)
  let l := S x + m * (d - x)
  let j := ((S z - S y) / (z - y) - m) / (z - x)
  let χ := j * (d - x) * (z - d) / l
  have hdx := sub_pos.mpr (hxy.trans hyd)
  have hdz' := sub_pos.mpr hdz
  have hzx := sub_pos.mpr (hxy.trans (hyd.trans hdz))
  have hJ : 0 ≤ j := div_nonneg (sub_nonneg.mpr hJ₀) hzx.le
  have hl : 0 < l := add_pos hSx (mul_pos hSm hdx)
  have hχ : 0 ≤ χ := div_nonneg (mul_nonneg (mul_nonneg hJ hdx.le) hdz'.le) hl.le
  refine ⟨hl, hχ, ?_⟩
  have h₁ : j * (z - d) ≤ 1 - m := by
    have h' : z - d ≤ z - x := sub_le_sub_left (hxy.trans hyd).le _
    have hcut := mul_le_mul_of_nonneg_left h' hJ
    have hj : j * (z - x) = (S z - S y) / (z - y) - m := div_mul_cancel₀ _ hzx.ne'
    exact hcut.trans (hj ▸ sub_le_sub_right hJ₁ m)
  have hχ₁ : χ ≤ (1 - m) * (d - x) / l := by
    unfold χ
    rw [mul_comm j (d - x), mul_assoc]
    simpa only [mul_comm (d - x) (1 - m)] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hdx.le) hl.le
  have hmw : 0 < w := div_pos (sub_pos.mpr hyd) (sub_pos.mpr hxy)
  have hr : 0 < r := div_pos hSx hSy
  have hk : 0 < k₂ := by unfold k₂; positivity
  have hrk : r ^ 2 / k₂ = r / (1 + 1 / w) := by
    unfold k₂
    field_simp [hr.ne', (show 0 < 1 + 1 / w by positivity).ne'] <;> ring
  have hℓ : (1 - r ^ 2 / k₂) * S y * (d - x) = (y - x) * l := by
    have he : 1 + 1 / w = (d - x) / (d - y) := by
      unfold w
      field_simp [(sub_pos.mpr hxy).ne', (sub_pos.mpr hyd).ne'] <;> ring
    rw [hrk, he, div_div_eq_mul_div]
    unfold r l m
    field_simp [hdx.ne', hSy.ne', (sub_pos.mpr hxy).ne'] <;> ring
  have hc : 0 < 1 - r ^ 2 / k₂ := by
    have h := mul_pos (sub_pos.mpr hxy) hl
    rw [← hℓ] at h
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h hdx.le) hSy.le
  apply hχ₁.trans_eq
  apply (div_eq_div_iff hl.ne' hc.ne').mpr
  have hδ : (y - x) / S y - (1 - S x / S y) = (1 - m) * ((y - x) / S y) := by
    unfold m
    field_simp [hSy.ne', (sub_pos.mpr hxy).ne'] <;> ring
  rw [hδ]
  apply mul_right_cancel₀ (hSy.ne')
  rw [show (1 - m) * (d - x) * (1 - r ^ 2 / k₂) * S y =
      (1 - m) * ((1 - r ^ 2 / k₂) * S y * (d - x)) by ring, hℓ]
  field_simp [hSy.ne'] <;> ring

end SPR.N7
