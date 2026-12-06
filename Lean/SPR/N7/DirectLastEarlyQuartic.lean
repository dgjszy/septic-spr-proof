import SPR.N7.DirectResidualFirstContact

/-!
# The bounded early-sheet comparison for a first pole at least one

The exact gain at the early contact is compared with the extreme
reference parameters. The extra joint-residual allowance is bounded by
a quartic whose tangent is positive on the whole required interval.
-/

namespace SPR.N7

/-- The quartic bound used for the smaller relative frequency interval. -/
theorem directLast_early_quartic_pos {t : ℝ} (ht : 0 ≤ t) (ht₂ : t ≤ 2) :
    0 < -25 * t ^ 4 + 275 * t ^ 3 + 226 * t ^ 2 - 2045 * t + 1890 := by
  have hcoef : 0 ≤ -25 * t ^ 2 + 205 * t + 849 := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₂)]
  have hpoly :
      -25 * t ^ 4 + 275 * t ^ 3 + 226 * t ^ 2 - 2045 * t + 1890 =
      3213 / 25 - (348 / 5) * (t - 7 / 5) + (t - 7 / 5) ^ 2 * (-25 * t ^ 2 + 205 * t + 849) := by
    ring
  nlinarith only [hpoly, ht₂, mul_nonneg (sq_nonneg (t - 7 / 5)) hcoef]

/-- The extra residual gain still leaves a strict deficit when the
actual first pole is at least one and the second is below thirteen halves. -/
theorem directLast_early_maximum_product {q : ℝ} (hq : 1 < q) (hqV : q < 13 / 2) :
    let t := q - q⁻¹
    let B := q ^ 2 * (q - 1) * (13 / 2 - q) / ((1 + q) * (1 + (13 / 2) * q))
    B < 1 ∧ (t < 2 → B * (1 + (7 / 36) * √(4 + t ^ 2) * (4 - t ^ 2)) < 1) := by
  let t := q - q⁻¹
  let B := q ^ 2 * (q - 1) * (13 / 2 - q) / ((1 + q) * (1 + (13 / 2) * q))
  let D := (1 + q) * (1 + (13 / 2) * q)
  have hq₀ := zero_lt_one.trans hq
  have hqi := (inv_lt_one₀ hq₀).mpr hq
  have ht : 0 < t := sub_pos.mpr (hqi.trans hq)
  have hD : 0 < D := by unfold D; positivity
  have he : D - q ^ 2 * (q - 1) * (13 / 2 - q) =
      q ^ 2 * (t ^ 2 - (15 / 2) * t + 15) := by
    unfold D t
    field_simp [hq₀.ne'] <;> ring
  change B < 1 ∧ (t < 2 → _)
  constructor
  · apply (div_lt_one hD).mpr
    have h : 0 < t ^ 2 - (15 / 2) * t + 15 := by
      nlinarith only [sq_nonneg (t - 15 / 4)]
    linarith only [he, mul_pos (sq_pos_of_pos hq₀) h]
  intro ht₂
  have hd : t ^ 2 < 4 := by nlinarith only [(sq_lt_sq₀ ht.le (by norm_num : (0 : ℝ) ≤ 2)).mpr ht₂]
  have hSq : √(4 + t ^ 2) ≤ 20 / 7 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 20 / 7)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [hd]
  have htq : q - 1 = t * q / (q + 1) := by
    unfold t
    field_simp [hq₀.ne', (show 0 < q + 1 by positivity).ne'] <;> ring
  have hq₂ : q < 5 / 2 := by
    by_contra! h
    have h' : q⁻¹ ≤ 2 / 5 := by
      have h₁ := (inv_le_inv₀ hq₀ (by norm_num : (0 : ℝ) < 5 / 2)).mpr h
      norm_num at h₁
      exact h₁
    unfold t at ht₂
    linarith only [h, h', ht₂]
  have hsmall : q - 1 ≤ (5 / 7) * t := by
    rw [htq, mul_div_assoc]
    have hCap : q / (q + 1) ≤ (5 / 7 : ℝ) :=
      (div_le_iff₀ (show 0 < q + 1 by positivity)).mpr (by linarith only [hq₂])
    simpa only [mul_comm t (5 / 7 : ℝ)] using mul_le_mul_of_nonneg_left hCap ht.le
  have hlarge : 1 + t / 2 ≤ q := by
    unfold t
    have h := div_nonneg (sq_nonneg (q - 1)) hq₀.le
    have he : (q - 1) ^ 2 / q = q - 2 + q⁻¹ := by field_simp [hq₀.ne']; ring
    rw [he] at h
    linarith only [h]
  have hgain : (7 / 36) * (q - 1) * (13 / 2 - q) * √(4 + t ^ 2) * (4 - t ^ 2) ≤
      (25 / 126) * t * (11 - t) * (4 - t ^ 2) := by
    have h₁ := mul_le_mul hsmall
      (show 13 / 2 - q ≤ (11 - t) / 2 by linarith only [hlarge])
      (sub_nonneg.mpr hqV.le) (by positivity : 0 ≤ (5 / 7) * t)
    have h₂ := mul_le_mul h₁ hSq (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity : 0 ≤ (5 / 7) * t) (by linarith only [ht₂] : 0 ≤ (11 - t) / 2))
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 7 / 36))
      (sub_nonneg.mpr hd.le)
    linarith only [h₃]
  have hgoal : (7 / 36) * (q - 1) * (13 / 2 - q) * √(4 + t ^ 2) * (4 - t ^ 2) <
      t ^ 2 - (15 / 2) * t + 15 := by
    have h := directLast_early_quartic_pos ht.le ht₂.le
    linarith only [h, hgain]
  change (q ^ 2 * (q - 1) * (13 / 2 - q) / D) *
    (1 + (7 / 36) * √(4 + t ^ 2) * (4 - t ^ 2)) < 1
  rw [div_mul_eq_mul_div]
  apply (div_lt_one hD).mpr
  have h := mul_lt_mul_of_pos_left hgoal (sq_pos_of_pos hq₀)
  linarith only [he, h]

end SPR.N7
