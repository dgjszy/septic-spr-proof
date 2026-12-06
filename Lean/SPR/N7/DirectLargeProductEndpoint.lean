import SPR.N7.DirectLargeProductConcavity

/-!
# The exact endpoint sign for the large pole product

The two endpoint prices are positive whenever the original first
two reference parameters have product at least thirteen halves.
The lower endpoint uses the exact rational polynomial at gamma
four elevenths.
-/

namespace SPR.N7

/-- The ordinary quadratic odd-width allowance is paid on the full
large-product interval when its exact distance ratio is retained. -/
theorem directLast_large_product_fee {p r k : ℝ}
    (hp : 13 / 2 ≤ p) (hr : p⁻¹ < r) (hr₁ : r < 1)
    (hk : √r ≤ k) (hk₁ : k ≤ 1) :
    let γ := 2 / (p - 1)
    let δ := (1 - r) * γ
    let C := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
    δ * (2 * (1 - r) + δ) ≤
      (2 * k - k ^ 2 - r) * (1 + r / k) ^ 2 -
        C * δ * (1 - k ^ 2) * (k + r) / (k - r) := by
  let γ := 2 / (p - 1)
  let δ := (1 - r) * γ
  let C := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
  let u := √r
  let u₀ := √(p⁻¹)
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 13 / 2).trans_le hp
  have hp₁ : 0 < p - 1 := by linarith only [hp]
  have hp₂ : 0 < p ^ 2 - 1 := by nlinarith only [hp, sq_nonneg (p - 13 / 2)]
  have hr₀ : 0 < r := (inv_pos.mpr hp₀).trans hr
  have hγ : 0 < γ := div_pos (by norm_num) hp₁
  have hγ₁ : γ ≤ 4 / 11 := by
    apply (div_le_iff₀ hp₁).mpr
    linarith only [hp]
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hr₁) hγ
  have hδ₁ : δ ≤ 1 := by
    have hg : γ ≤ 1 := hγ₁.trans (by norm_num)
    have hs : 1 - r ≤ 1 := sub_le_self _ hr₀.le
    simpa only [one_mul] using mul_le_mul hs hg hγ.le zero_le_one
  have hu : 0 < u := Real.sqrt_pos.mpr hr₀
  have hu₀ : 0 < u₀ := Real.sqrt_pos.mpr (inv_pos.mpr hp₀)
  have hu₂ : u ^ 2 = r := Real.sq_sqrt hr₀.le
  have hu₀₂ : u₀ ^ 2 = p⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hp₀.le)
  have hu₀u : u₀ < u := Real.sqrt_lt_sqrt (inv_nonneg.mpr hp₀.le) hr
  have hu₁ : u < 1 := (sq_lt_sq₀ hu.le zero_le_one).mp (by simpa only [hu₂, one_pow])
  have hru : r < u := by
    have h := mul_lt_mul_of_pos_left hu₁ hu
    rw [mul_one, ← pow_two, hu₂] at h
    exact h
  have hC₀ : 0 ≤ 2 * (p * r - 1) / (p ^ 2 - 1) := by
    have h := mul_lt_mul_of_pos_left hr hp₀
    rw [mul_inv_cancel₀ hp₀.ne'] at h
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le)) hp₂.le
  have hC : 0 ≤ C := by unfold C; linarith only [hC₀]
  have hC₁ : C ≤ 1 := by
    unfold C
    have hd₁ : 2 * (p * r - 1) / (p ^ 2 - 1) ≤ 1 / 2 := by
      apply (div_le_iff₀ hp₂).mpr
      have hR := mul_le_mul_of_nonneg_left hr₁.le hp₀.le
      nlinarith only [hR, hp, sq_nonneg (p - 2)]
    linarith only [hd₁]
  have hΓ : δ * (2 * (1 - r) + δ) = (1 - r) ^ 2 * γ * (2 + γ) := by unfold δ; ring
  apply directLast_large_product_fee_of_ends hr₀ hru hu₁ hk hk₁ (mul_nonneg hC hδ.le)
    (by simpa only [one_mul] using mul_le_mul hC₁ hδ₁ hδ.le zero_le_one)
  · let F := (2 * u - u ^ 2 - r) * (1 + r / u) ^ 2 -
      C * δ * (1 - u ^ 2) * (u + r) / (u - r)
    change δ * (2 * (1 - r) + δ) ≤ F
    have hP : 0 < 16 - 26 * γ - 40 * γ ^ 2 - 16 * γ ^ 3 := by
      have h₂ := pow_le_pow_left₀ hγ.le hγ₁ 2
      have h₃ := pow_le_pow_left₀ hγ.le hγ₁ 3
      norm_num at h₂ h₃
      linarith only [hγ₁, h₂, h₃]
    have hu₀rel : u₀ ^ 2 * (2 + γ) = γ := by
      rw [hu₀₂]
      unfold γ
      field_simp [hp₀.ne', hp₁.ne'] <;> ring
    have hRad : γ * (5 + 2 * γ) < (4 + 3 * γ + 2 * γ ^ 2) * u₀ := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ 2 + γ by positivity)
      have he : (((4 + 3 * γ + 2 * γ ^ 2) * u₀) ^ 2 - (γ * (5 + 2 * γ)) ^ 2) * (2 + γ) =
          γ * (16 - 26 * γ - 40 * γ ^ 2 - 16 * γ ^ 3) := by
        linear_combination (4 + 3 * γ + 2 * γ ^ 2) ^ 2 * hu₀rel
      nlinarith only [he, mul_pos hγ hP]
    have hAt : 0 < 2 * u₀ - γ * (2 + γ) * (1 - u₀) - (1 / 2) * γ * (1 + u₀) := by
      linarith only [hRad]
    have hSmallSlope : 4 * p / (p ^ 2 - 1) ≤ 1 := by
      apply (div_le_one hp₂).mpr
      nlinarith only [hp, sq_nonneg (p - 13 / 2)]
    have hCp : C - 1 / 2 ≤ u - u₀ := by
      have hInv : p * u₀ ^ 2 = 1 := by rw [hu₀₂, mul_inv_cancel₀ hp₀.ne']
      have hRead : C - 1 / 2 = (2 * p * (u + u₀) / (p ^ 2 - 1)) * (u - u₀) := by
        have he : p * r - 1 = p * (u + u₀) * (u - u₀) := by
          rw [← hu₂, ← hInv]
          ring
        unfold C
        rw [he]
        ring
      rw [hRead]
      have hSumU : u + u₀ ≤ 2 := by linarith only [hu₁, hu₀u]
      have hprod := mul_le_mul_of_nonneg_left hSumU (show 0 ≤ 2 * p by positivity)
      have hratio : 2 * p * (u + u₀) / (p ^ 2 - 1) ≤ 1 :=
        (div_le_div_of_nonneg_right (by linarith only [hprod]) hp₂.le).trans hSmallSlope
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hu₀u.le)
    have hL : C * (1 + u) - (1 / 2) * (1 + u₀) ≤ (5 / 2) * (u - u₀) := by
      have h := mul_le_mul_of_nonneg_right hCp (show 0 ≤ 1 + u by positivity)
      have h' := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith only [hu₁])
        (sub_nonneg.mpr hu₀u.le)
      nlinarith only [h, h']
    have hLG := mul_le_mul_of_nonneg_left hL hγ.le
    have hLG' := mul_le_mul_of_nonneg_right hγ₁ (show 0 ≤ (5 / 2) * (u - u₀) by positivity [sub_nonneg.mpr hu₀u.le])
    have hDecr := mul_nonneg (mul_nonneg hγ.le (show 0 ≤ 2 + γ by positivity))
      (sub_nonneg.mpr hu₀u.le)
    have hAtU : 0 ≤ 2 * u - γ * (2 + γ) * (1 - u) - C * γ * (1 + u) := by
      linarith only [hLG, hLG', hDecr, hAt, hu₀u]
    have hFactor : F - δ * (2 * (1 - r) + δ) =
        (1 - u) * (1 + u) ^ 2 * (2 * u - γ * (2 + γ) * (1 - u) - C * γ * (1 + u)) := by
      unfold F δ
      rw [← hu₂]
      rw [show u - u ^ 2 = u * (1 - u) by ring]
      field_simp [hu.ne', (sub_pos.mpr hu₁).ne'] <;> ring
    exact sub_nonneg.mp (hFactor.symm ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hu₁.le)
      (sq_nonneg (1 + u))) hAtU)
  · dsimp only
    norm_num
    rw [hΓ]
    have hγ₂ : γ * (2 + γ) ≤ 1 := by
      have h := mul_le_mul hγ₁ (show 2 + γ ≤ 2 + 4 / 11 by linarith only [hγ₁]) (show 0 ≤ 2 + γ by positivity)
        (by norm_num)
      linarith only [h]
    have hR : (1 - r) * (γ * (2 + γ)) ≤ (1 + r) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hγ₂ (sub_nonneg.mpr hr₁.le)
      nlinarith only [ha, hr₀, sq_nonneg r]
    have h := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hr₁.le)
    nlinarith only [h]

end SPR.N7
