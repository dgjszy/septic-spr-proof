import SPR.N7.DirectEarlyTiltLimits
import SPR.N7.DirectLastEarlyQuartic

/-!
# The exact joint residual allowance at the true early contact

The ordinary coefficient constraints distinguish a positive cubic
deficit from the bounded extra allowance on the smaller relative
frequency interval. Both formulas keep the same three residual factors.
-/

namespace SPR.N7

/-- The exact first contact ratio admits the sharp two-interval allowance. -/
theorem directLast_early_residual_allowance {A r d σ q : ℝ}
    (hA : 4 / 13 < A) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hd₁ : d < 1)
    (hq : 1 < q) (hdisc : σ ^ 2 < 4 * d)
    (hFee : 4 * √(r * d) / (1 - r * d) < A)
    (hW₂ : (1 - d) * σ = d * (r⁻¹ - r - 3 * A))
    (hW₁ : 0 ≤ (1 + d) ^ 2 - σ ^ 2 - d * ((r⁻¹ - r) ^ 2 -
      3 * A * (r⁻¹ - r) + 3 * A ^ 2)) :
    let t := q - q⁻¹
    let M := directCayley r q * ((q ^ 2 + σ * q + d) / (1 - σ * q + d * q ^ 2)) / q ^ 3
    (2 ≤ t → M ≤ 1) ∧ (t < 2 → M ≤ 1 + (7 / 36) * √(4 + t ^ 2) * (4 - t ^ 2)) := by
  let t := q - q⁻¹
  let M := directCayley r q * ((q ^ 2 + σ * q + d) / (1 - σ * q + d * q ^ 2)) / q ^ 3
  let Q := 1 - σ * q + d * q ^ 2
  let W := d * r * t ^ 2 + (d - σ * r) * t + r * (1 + d) - σ
  have hq₀ := zero_lt_one.trans hq
  have ht : 0 < t := sub_pos.mpr (((inv_lt_one₀ hq₀).mpr hq).trans hq)
  have hQ : 0 < Q := directResidual_early_den_pos hd hdisc q
  have hDen : 0 < (1 + r * q) * Q := by positivity
  have hDef : 1 - M = (q + q⁻¹) * W / ((1 + r * q) * Q) := directLast_joint_deficit hq₀ hr hQ
  have hM₁ (hW : 0 ≤ W) : M ≤ 1 := by
    have h : 0 ≤ 1 - M := by rw [hDef]; positivity
    linarith only [h]
  have hSmall (hW : 0 ≤ W) (ht₂ : t < 2) :
      M ≤ 1 + (7 / 36) * √(4 + t ^ 2) * (4 - t ^ 2) := by
    have ht' := (sq_lt_sq₀ ht.le (by norm_num : (0 : ℝ) ≤ 2)).mpr ht₂
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at ht'
    exact (hM₁ hW).trans (le_add_of_nonneg_right (by positivity [sub_nonneg.mpr ht'.le]))
  by_cases hσ : σ ≤ r * (1 + d)
  · have hm₀ : 0 ≤ d - σ * r := by
      by_cases hσ₀ : σ ≤ 0
      · linarith only [mul_nonpos_of_nonpos_of_nonneg hσ₀ hr.le, hd]
      have hσ₀ := lt_of_not_ge hσ₀
      by_cases hd' : r ^ 2 / (1 - r ^ 2) ≤ d
      · have hR : 0 < 1 - r ^ 2 := by
          have h : r ^ 2 < (1 : ℝ) := by
            simpa only [one_pow] using (sq_lt_sq₀ hr.le zero_le_one).mpr hr₁
          linarith only [h]
        have h := (div_le_iff₀ hR).mp hd'
        nlinarith only [h, mul_le_mul_of_nonneg_right hσ hr.le]
      let X := r⁻¹ - r
      have hX : 3 * A < X := by
        have h := mul_pos (sub_pos.mpr hd₁) hσ₀
        change (1 - d) * σ = d * (X - 3 * A) at hW₂
        rw [hW₂] at h
        exact sub_pos.mp (pos_of_mul_pos_right h hd.le)
      have hrX : r ^ 2 + X * r = 1 := by unfold X; rw [sub_mul, inv_mul_cancel₀ hr.ne']; ring
      have hr' : r < 2 / 3 := by
        by_contra! h
        have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ X by linarith only [hX, hA])
        have h₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hr.le).mpr h
        nlinarith only [hrX, hX, hA, h₁, h₂]
      have hr₂ := (sq_le_sq₀ hr.le (by norm_num : (0 : ℝ) ≤ 2 / 3)).mpr hr'.le
      have hr₃ := pow_le_pow_left₀ hr.le hr'.le 3
      have hdR : 0 < 1 - r ^ 2 := by nlinarith only [hr₂]
      have hRead : r ^ 2 / (1 - r ^ 2) ≤ r ^ 2 + 3 * A * r := by
        apply (div_le_iff₀ hdR).mpr
        have h₁ : r ^ 3 ≤ 3 * A * (1 - r ^ 2) := by
          have h₂ := mul_le_mul (show (12 / 13 : ℝ) ≤ 3 * A by linarith only [hA])
            (show (5 / 9 : ℝ) ≤ 1 - r ^ 2 by nlinarith only [hr₂]) (by norm_num)
            (by linarith only [hA])
          nlinarith only [h₂, hr₃]
        nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr h₁)]
      have hdR' := (lt_of_not_ge hd').trans_le hRead
      have hEq : (1 - d) * (d - σ * r) = d * (r ^ 2 + 3 * A * r - d) := by
        change (1 - d) * σ = d * (X - 3 * A) at hW₂
        linear_combination -r * hW₂ - d * hrX
      exact (pos_of_mul_pos_right (hEq.symm ▸ mul_pos hd (sub_pos.mpr hdR'))
        (sub_nonneg.mpr hd₁.le)).le
    have hW : 0 ≤ W := by
      unfold W
      nlinarith only [mul_nonneg (mul_pos hd hr).le (sq_nonneg t), mul_nonneg hm₀ ht.le, hσ]
    exact ⟨fun _ ↦ hM₁ hW, hSmall hW⟩
  have hσ := lt_of_not_ge hσ
  obtain ⟨_, _, hrd, hshift, hδr, hσ₂⟩ :=
    directLast_large_tilt_limits hA hr hr₁ hd hd₁ hFee hσ hW₂ hW₁
  constructor
  · intro ht₂
    have hT := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) ht.le).mpr ht₂
    apply hM₁
    unfold W
    nlinarith only [mul_nonneg (mul_pos hd hr).le (show 0 ≤ t ^ 2 - 4 by nlinarith only [hT]),
      mul_nonneg hδr ht.le, hshift]
  · intro ht₂
    have htB : 0 < 4 - t ^ 2 := by
      have h := (sq_lt_sq₀ ht.le (by norm_num : (0 : ℝ) ≤ 2)).mpr ht₂
      nlinarith only [h]
    have hQ' : 3 / 7 ≤ Q := by
      have he : 0 ≤ (2 * d * q - σ) ^ 2 := sq_nonneg _
      unfold Q
      apply le_of_mul_le_mul_right _ (show 0 < 4 * d by positivity)
      nlinarith only [he, hσ₂]
    have hD' : 3 / 7 ≤ (1 + r * q) * Q := by
      have h := mul_nonneg (mul_pos hr hq₀).le hQ.le
      nlinarith only [h, hQ']
    have hT : q + q⁻¹ = √(4 + t ^ 2) := by
      apply (sq_eq_sq₀ (add_pos hq₀ (inv_pos.mpr hq₀)).le (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      unfold t
      field_simp [hq₀.ne'] <;> ring
    have hW : -(d * r * (4 - t ^ 2)) ≤ W := by
      unfold W
      nlinarith only [hshift, mul_nonneg hδr ht.le]
    let G := (q + q⁻¹) * (d * r * (4 - t ^ 2))
    have hGp : 0 ≤ G := by unfold G; positivity
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (add_pos hq₀ (inv_pos.mpr hq₀)).le) hDen.le
    rw [show (q + q⁻¹) * -(d * r * (4 - t ^ 2)) = -G by unfold G; ring, neg_div, ← hDef] at h
    have hCap : G / ((1 + r * q) * Q) ≤ (7 / 36) * √(4 + t ^ 2) * (4 - t ^ 2) := by
      apply (div_le_div_of_nonneg_left hGp (by norm_num : (0 : ℝ) < 3 / 7) hD').trans
      unfold G
      rw [hT]
      nlinarith only [mul_le_mul_of_nonneg_left (show d * r ≤ 1 / 12 by linarith only [hrd])
        (mul_nonneg (Real.sqrt_nonneg (4 + t ^ 2)) htB.le)]
    linarith only [h, hCap]

end SPR.N7
