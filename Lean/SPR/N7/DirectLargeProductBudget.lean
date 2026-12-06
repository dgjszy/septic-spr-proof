import SPR.N7.DirectLargeProductEndpoint

/-!
# Returning the large-product inequality to the actual late fee

The actual physical origin supplies the upper bound for the scaled
gap. The strict two-root inequality and pole-secant value enter
the same late quotient, including the branch where it is at most one.
-/

namespace SPR.N7

/-- The two exact algebraic factors of the large-product estimate
convert its endpoint proof to a strict moving-point budget. -/
theorem directLast_large_product_budget {p r k A Y χ : ℝ}
    (hp : 13 / 2 ≤ p) (hr : p⁻¹ < r) (hr₁ : r < 1) (hk : √r < k) (hk₁ : k < 1)
    (hA : 0 < A) (hY : 0 < Y) (hY₁ : Y ≤ 1 / (1 - k ^ 2)) (hχ : 0 ≤ χ) :
    let γ := 2 / (p - 1)
    let δ := (1 - r) * γ
    let K := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
    A < 1 - 2 * k + r + δ * (2 * (1 - r) + δ) * k ^ 2 / (k + r) ^ 2 →
    χ ≤ δ / (1 - r ^ 2 / k ^ 2) →
    0 < 1 - Y * A ∧ K * min 1 χ ≤ 1 - Y * A := by
  let γ := 2 / (p - 1)
  let δ := (1 - r) * γ
  let K := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
  let B := 1 - 2 * k + r + δ * (2 * (1 - r) + δ) * k ^ 2 / (k + r) ^ 2
  let z := 1 - r ^ 2 / k ^ 2
  let w := 1 - k ^ 2
  change A < B → χ ≤ δ / z → 0 < 1 - Y * A ∧ K * min 1 χ ≤ 1 - Y * A
  intro hB hsec
  have hp₀ : 0 < p := (by norm_num : (0 : ℝ) < 13 / 2).trans_le hp
  have hp₁ : 0 < p - 1 := by linarith only [hp]
  have hp₂ : 0 < p ^ 2 - 1 := by nlinarith only [hp, sq_nonneg (p - 13 / 2)]
  have hr₀ : 0 < r := (inv_pos.mpr hp₀).trans hr
  have hu : 0 < √r := Real.sqrt_pos.mpr hr₀
  have hk₀ := hu.trans hk
  have hru : r < √r := by
    have he := (sq_lt_sq₀ hu.le zero_le_one).mp
      (by simpa only [Real.sq_sqrt hr₀.le, one_pow] using hr₁)
    have h := mul_lt_mul_of_pos_left he hu
    rw [mul_one, ← pow_two, Real.sq_sqrt hr₀.le] at h
    exact h
  have hrk := hru.trans hk
  have hz : 0 < z := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hk₀)).mpr
    ((sq_lt_sq₀ hr₀.le hk₀.le).mpr hrk))
  have hw : 0 < w := sub_pos.mpr (by
    simpa only [one_pow] using (sq_lt_sq₀ hk₀.le zero_le_one).mpr hk₁)
  have hK : 0 < K := by
    have he := mul_lt_mul_of_pos_left hr hp₀
    rw [mul_inv_cancel₀ hp₀.ne'] at he
    exact add_pos (by norm_num) (div_pos (mul_pos (by norm_num) (sub_pos.mpr he)) hp₂)
  have hP := directLast_large_product_fee hp hr hr₁ hk.le hk₁.le
  change δ * (2 * (1 - r) + δ) ≤
      (2 * k - k ^ 2 - r) * (1 + r / k) ^ 2 -
        K * δ * (1 - k ^ 2) * (k + r) / (k - r) at hP
  have hDen : 0 < (1 + r / k) ^ 2 := by positivity
  have hEq : ((2 * k - k ^ 2 - r) * (1 + r / k) ^ 2 -
      K * δ * (1 - k ^ 2) * (k + r) / (k - r) - δ * (2 * (1 - r) + δ)) =
      (w * (1 - K * (δ / z)) - B) * (1 + r / k) ^ 2 := by
    have hzr : z = (k - r) * (k + r) / k ^ 2 := by unfold z; field_simp [hk₀.ne']; ring
    unfold w B
    rw [hzr]
    field_simp [hk₀.ne', (sub_pos.mpr hrk).ne', (add_pos hk₀ hr₀).ne'] <;> ring
  have hNonneg : 0 ≤ (w * (1 - K * (δ / z)) - B) * (1 + r / k) ^ 2 :=
    hEq ▸ sub_nonneg.mpr hP
  have hB' : B ≤ w * (1 - K * (δ / z)) :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hNonneg hDen)
  have hY' : Y ≤ 1 / w := hY₁
  have hAY : Y * A < B / w := by
    have hAY₀ : Y * A ≤ A / w := by
      have h := mul_le_mul_of_nonneg_right hY' hA.le
      simpa only [one_div, inv_mul_eq_div] using h
    exact hAY₀.trans_lt (div_lt_div_of_pos_right hB hw)
  have hcut : Y * A < 1 - K * (δ / z) := hAY.trans_le ((div_le_iff₀ hw).mpr (by
    rw [mul_comm]
    exact hB'))
  have hcost : K * min 1 χ ≤ K * (δ / z) :=
    mul_le_mul_of_nonneg_left ((min_le_right (1 : ℝ) χ).trans hsec) hK.le
  have hχ₀ := mul_nonneg hK.le (le_min zero_le_one hχ)
  exact ⟨by linarith only [hχ₀, hcost, hcut], by linarith only [hcost, hcut]⟩

end SPR.N7
