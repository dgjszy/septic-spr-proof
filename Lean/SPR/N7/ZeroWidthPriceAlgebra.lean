import SPR.N7.ZeroWidthSignPolynomials

/-!
# Exact signs after eliminating the reciprocal sum

All denominators in the three physical prices are positive.
The three cleared sign polynomials are equal to the original
determinant, constant term, and half-distance budget after
multiplication by their explicit positive factors.
-/

namespace SPR.N7

/-- The three scalar prices forced by the real-square baseline. -/
structure ZeroWidthPrices where
  a : ℝ
  d : ℝ
  m : ℝ
  a_pos : 0 < a
  a_lt_one : a < 1
  one_lt_d : 1 < d
  m_pos : 0 < m

namespace ZeroWidthPrices

variable (R : ZeroWidthPrices)

/-- The common denominator of the two affine prices. -/
noncomputable def den : ℝ := R.d + (R.d - 1) * R.m

/-- The squared contact ratios reconstructed from the three prices. -/
noncomputable def P : ℝ := R.a * (1 + R.m)
noncomputable def Q : ℝ := R.m / ((1 + R.m) * R.d)

/-- The first two coefficients of the formal early Taylor square root. -/
noncomputable def k : ℝ := (R.d ^ 2 - 1 - R.a ^ 2) / (2 * R.a ^ 2)
noncomputable def j : ℝ := ((R.a ^ 2)⁻¹ - R.k ^ 2) / 2

/-- The coefficients relating the reciprocal sum and product. -/
noncomputable def eta : ℝ := (1 - R.P * R.Q) / (R.P * (1 - R.Q))
noncomputable def upper : ℝ := (R.k + R.m + R.P * R.Q) / (R.P * (1 - R.Q))

/-- The slope and constant term of each exact affine budget. -/
noncomputable def M₂ : ℝ := R.k + (1 + R.m) + (1 - R.P) * R.eta
noncomputable def C₂ : ℝ := R.j - R.k * (R.k + (1 + R.m)) - (1 - R.P) * R.upper
noncomputable def M₃ : ℝ := R.j - (1 + R.m) * (1 + R.a * R.k) * R.eta
noncomputable def C₃ : ℝ := -(2 * R.k + (1 + R.m)) * R.j + (1 + R.m) * (1 + R.a * R.k) * R.upper

/-- The determinant after eliminating the common exterior location. -/
noncomputable def delta : ℝ := R.M₂ * R.C₃ - R.M₃ * R.C₂

/-- The remaining half-distance condition at the minimum allowed sum. -/
noncomputable def halfBudget : ℝ :=
  let s := -R.C₂ / R.M₂
  2 * s ^ 2 + (9 * R.eta - 1) * s - 1 - 9 * R.upper

/-- The polynomial part of the positive first slope. -/
noncomputable def slopeNumerator : ℝ :=
  2 * R.a ^ 2 * R.m ^ 2 + 2 * R.a ^ 2 * R.m - R.a * R.d * R.m -
    R.a * R.d - R.a * R.m + R.d ^ 2 * R.m + R.d ^ 2 + R.d - R.m

/-- The exact common denominator is positive in this price domain. -/
theorem den_pos : 0 < R.den :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans R.one_lt_d)
    (mul_nonneg (sub_pos.mpr R.one_lt_d).le R.m_pos.le)

/-- The precisely simplified product of the two raw ratios. -/
theorem PQ_eq : R.P * R.Q = R.a * R.m / R.d := by
  have hN : 0 < 1 + R.m := add_pos zero_lt_one R.m_pos
  have hD := zero_lt_one.trans R.one_lt_d
  unfold P Q
  field_simp [hN.ne', hD.ne']

/-- The simplified positive denominator of the geometric relation. -/
theorem P_gap : R.P * (1 - R.Q) = R.a * R.den / R.d := by
  rw [mul_sub, mul_one, R.PQ_eq]
  have hD := zero_lt_one.trans R.one_lt_d
  unfold P den
  field_simp [hD.ne']
  ring

/-- The first geometric price in terms of the common denominator. -/
theorem eta_eq : R.eta = (R.d - R.a * R.m) / (R.a * R.den) := by
  unfold eta
  rw [R.P_gap, R.PQ_eq]
  field_simp [R.a_pos.ne', R.den_pos.ne', (zero_lt_one.trans R.one_lt_d).ne']

/-- The second geometric price in terms of the same denominator. -/
theorem upper_eq :
    R.upper = (R.k * R.d + R.d * R.m + R.a * R.m) / (R.a * R.den) := by
  unfold upper
  rw [R.P_gap, R.PQ_eq]
  field_simp [R.a_pos.ne', R.den_pos.ne', (zero_lt_one.trans R.one_lt_d).ne'] <;> ring

/-- The first affine slope has the stated polynomial numerator. -/
theorem M₂_eq : R.M₂ =
    (R.a + R.d - 1) * R.slopeNumerator / (2 * R.a ^ 2 * R.den) := by
  unfold M₂ slopeNumerator
  rw [R.eta_eq]
  unfold P k
  field_simp [R.a_pos.ne', R.den_pos.ne']
  unfold den
  ring

set_option maxHeartbeats 1500000 in
-- The exact expanded determinant has 29 monomials.
/-- This is the original determinant times its explicit positive factor. -/
theorem signL_exact :
    (1 + R.d - R.a) * (1 + R.d + R.a) * (R.a + R.d - 1) ^ 3 *
      zeroWidthSignL R.a R.d R.m = 64 * R.a ^ 8 * R.den * R.delta := by
  unfold delta M₂ C₂ M₃ C₃
  rw [R.eta_eq, R.upper_eq]
  unfold P j k zeroWidthSignL
  field_simp [R.a_pos.ne', R.den_pos.ne']
  unfold den
  ring

set_option maxHeartbeats 1400000 in
-- The original affine constant term contains the squared Taylor price.
/-- This is the original affine constant term times its positive factor. -/
theorem signJ_exact :
    (R.a + R.d - 1) * zeroWidthSignJ R.a R.d R.m =
      8 * R.a ^ 4 * R.den * R.C₂ := by
  unfold C₂
  rw [R.upper_eq]
  unfold j k P zeroWidthSignJ
  field_simp [R.a_pos.ne', R.den_pos.ne']
  unfold den
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
-- The squared reciprocal-sum endpoint uses the full 143-term sign polynomial.
/-- The half-distance test has the exact positive squared multiplier. -/
theorem signB_exact (hM : 0 < R.M₂) :
    zeroWidthSignB R.a R.d R.m =
      8 * R.a ^ 4 * R.slopeNumerator ^ 2 * R.halfBudget := by
  have hbase : 0 < R.a + R.d - 1 := by linarith only [R.a_pos, R.one_lt_d]
  have hA : R.slopeNumerator ≠ 0 := by
    intro hz
    rw [R.M₂_eq, hz, mul_zero, zero_div] at hM
    exact lt_irrefl 0 hM
  unfold halfBudget C₂
  rw [R.M₂_eq, R.eta_eq, R.upper_eq]
  unfold j k P zeroWidthSignB
  field_simp [R.a_pos.ne', R.den_pos.ne', hbase.ne', hA]
  unfold den slopeNumerator
  ring

/-- The genuine determinant and half-distance signs transfer to
one of the two simultaneous integer polynomial sign pairs. -/
theorem signs_of_budget (hM : 0 < R.M₂) (hdelta : 0 ≤ R.delta)
    (h : 0 ≤ R.C₂ ∨ R.halfBudget ≤ 0) :
    0 ≤ zeroWidthSignL R.a R.d R.m ∧
      (0 ≤ zeroWidthSignJ R.a R.d R.m ∨ zeroWidthSignB R.a R.d R.m ≤ 0) := by
  have haD : 0 < R.a + R.d - 1 := by linarith only [R.a_pos, R.one_lt_d]
  have hL : 0 < (1 + R.d - R.a) * (1 + R.d + R.a) * (R.a + R.d - 1) ^ 3 := by
    refine mul_pos (mul_pos ?_ ?_) (pow_pos haD 3)
    · linarith only [R.one_lt_d, R.a_lt_one]
    · linarith only [R.one_lt_d, R.a_pos]
  have h₁ : 0 ≤ 64 * R.a ^ 8 * R.den * R.delta :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg R.a_pos.le _)) R.den_pos.le) hdelta
  rw [← R.signL_exact] at h₁
  refine ⟨nonneg_of_mul_nonneg_right h₁ hL, ?_⟩
  rcases h with h₂ | h₂
  · have h₂' := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (pow_nonneg R.a_pos.le 4)) R.den_pos.le) h₂
    rw [← R.signJ_exact] at h₂'
    exact Or.inl (nonneg_of_mul_nonneg_right h₂' haD)
  · rw [R.signB_exact hM]
    exact Or.inr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg R.a_pos.le _)) (sq_nonneg _)) h₂)

end ZeroWidthPrices

end SPR.N7
