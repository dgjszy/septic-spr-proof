import SPR.N7.ZeroWidthPriceCube

/-!
# The strict physical baseline in the three zero-width prices

The amplitude and the two squared pole prices recover the
three positive chart parameters. A common positive square-root
factor converts the strict baseline without any approximation.
-/

namespace SPR.N7

/-- The raw real-square amplitude gives the three prices and
their exact strict baseline inequality. -/
theorem zeroWidth_strictPrice {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hq₁ : q < 1)
    (hp₁ : p < 1 / (1 + q)) (hx : 0 < x) (hx₁ : x < 1 - q ^ 2)
    (hprice : p * x + (1 - x) / q < 1) :
    let a := p ^ 2 * x
    let d := (1 - x) / q ^ 2
    let m := x⁻¹ - 1
    0 < a ∧ a < 1 ∧ 1 < d ∧ 0 < m ∧
      p ^ 2 = a * (1 + m) ∧ q ^ 2 = m / ((1 + m) * d) ∧
      2 * (p ^ 2 * q ^ 2) < 1 ∧
      Real.sqrt a + Real.sqrt (d * m) < Real.sqrt (1 + m) := by
  let a := p ^ 2 * x
  let d := (1 - x) / q ^ 2
  let m := x⁻¹ - 1
  have hx' : x < 1 := hx₁.trans_le (by nlinarith only [sq_nonneg q])
  have hP : p < 1 := hp₁.trans_le (by
    exact (div_le_one (add_pos zero_lt_one hq)).mpr (le_add_of_nonneg_right hq.le))
  have hP₂ : p ^ 2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hp.le zero_le_one).mpr hP
  have ha : 0 < a := mul_pos (sq_pos_of_pos hp) hx
  have ha' : a < 1 := by
    change p ^ 2 * x < 1
    exact mul_lt_one_of_nonneg_of_lt_one_right hP₂.le hx.le hx'
  have hd : 1 < d := (one_lt_div (sq_pos_of_pos hq)).mpr (by linarith only [hx₁])
  have hmx : (1 + m) * x = 1 := by unfold m; field_simp [hx.ne']; ring
  have hm : 0 < m := by
    have h : 0 < m * x := by linarith only [hmx, hx']
    exact pos_of_mul_pos_left h hx.le
  have hP' : p ^ 2 = a * (1 + m) := by
    unfold a
    linear_combination -(p ^ 2) * hmx
  have hmD : 0 < (1 + m) * d :=
    mul_pos (add_pos zero_lt_one hm) (zero_lt_one.trans hd)
  have hQ' : q ^ 2 = m / ((1 + m) * d) := by
    apply (eq_div_iff hmD.ne').mpr
    unfold d m
    field_simp [hx.ne', hq.ne']
    ring
  have hpq : p * q < 1 / 2 := by
    have h := (lt_div_iff₀ (add_pos zero_lt_one hq)).mp hp₁
    have hqP := mul_pos hp (sub_pos.mpr hq₁)
    nlinarith only [h, hqP]
  have hpq' : 2 * (p ^ 2 * q ^ 2) < 1 := by
    have ht := (sq_lt_sq₀ (mul_nonneg hp.le hq.le) (by norm_num : 0 ≤ (1 / 2 : ℝ))).mpr hpq
    rw [mul_pow] at ht
    nlinarith only [ht]
  have hsa : Real.sqrt x * Real.sqrt a = p * x := by
    rw [← Real.sqrt_mul hx.le]
    have he : x * a = (p * x) ^ 2 := by unfold a; ring
    rw [he, Real.sqrt_sq (mul_nonneg hp.le hx.le)]
  have hsd : Real.sqrt x * Real.sqrt (d * m) = (1 - x) / q := by
    rw [← Real.sqrt_mul hx.le]
    have he : x * (d * m) = ((1 - x) / q) ^ 2 := by
      unfold d m
      field_simp [hx.ne', hq.ne']
    rw [he, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hx'.le) hq.le)]
  have hsm : Real.sqrt x * Real.sqrt (1 + m) = 1 := by
    rw [← Real.sqrt_mul hx.le, mul_comm x, hmx, Real.sqrt_one]
  have hnew : Real.sqrt a + Real.sqrt (d * m) < Real.sqrt (1 + m) := by
    apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg x)
    rwa [mul_add, hsa, hsd, hsm]
  exact ⟨ha, ha', hd, hm, hP', hQ', hpq', hnew⟩

end SPR.N7
