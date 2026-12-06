import SPR.N7.LastWordEarlyPoleBound

/-!
# A quantitative bound on the same first two flat pole parameters

The two early comparisons give a polynomial contradiction on the
remaining small middle-parameter range. Its fourth-degree part is
concave throughout the relevant interval and both endpoint values
are strictly positive.
-/

namespace SPR.N7

/-- The quartic obtained from the two real early readings. -/
noncomputable def lastWordEarlyPolePolynomial (R p : ℝ) : ℝ :=
  let A := (6 + 2 * p) * (R + p)
  let D := (R - 1 - 2 * p) ^ 2
  4 * (A - D) * (R * (1 - p) + 1 + 2 * p + 3 * p ^ 2) -
    (1 + p) * (4 * p * R + 1) * A

/-- After division by the fourth power, each term gives the same
monotonic comparison with the fixed right endpoint. -/
theorem lastWord_early_pole_boundary_pos {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 13 / 4) :
    0 < 7314 + 9550 * x + 6024 * x ^ 2 + 2108 * x ^ 3 + 118 * x ^ 4 -
      166 * x ^ 5 - 48 * x ^ 6 - 4 * x ^ 7 := by
  have h₁ : (4 / 13 : ℝ) ≤ x⁻¹ := by
    have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 13 / 4) hx).mpr hx₁
    norm_num at h ⊢
    exact h
  have hb : 0 < 7314 * x⁻¹ ^ 4 + 9550 * x⁻¹ ^ 3 + 6024 * x⁻¹ ^ 2 +
      2108 * x⁻¹ + 118 - 166 * x - 48 * x ^ 2 - 4 * x ^ 3 := by
    have he :
        7314 * (4 / 13 : ℝ) ^ 4 + 9550 * (4 / 13 : ℝ) ^ 3 + 6024 * (4 / 13 : ℝ) ^ 2 +
          2108 * (4 / 13 : ℝ) + 118 - 166 * (13 / 4 : ℝ) -
            48 * (13 / 4 : ℝ) ^ 2 - 4 * (13 / 4 : ℝ) ^ 3 ≤
        7314 * x⁻¹ ^ 4 + 9550 * x⁻¹ ^ 3 + 6024 * x⁻¹ ^ 2 +
          2108 * x⁻¹ + 118 - 166 * x - 48 * x ^ 2 - 4 * x ^ 3 := by
      gcongr
    exact (by norm_num : 0 < 7314 * (4 / 13 : ℝ) ^ 4 + 9550 * (4 / 13 : ℝ) ^ 3 +
      6024 * (4 / 13 : ℝ) ^ 2 + 2108 * (4 / 13 : ℝ) + 118 - 166 * (13 / 4 : ℝ) -
        48 * (13 / 4 : ℝ) ^ 2 - 4 * (13 / 4 : ℝ) ^ 3).trans_le he
  have he := mul_pos hb (pow_pos hx 4)
  field_simp [hx.ne'] at he
  nlinarith only [he]

/-- Both endpoint values and the concavity of the actual quartic
give strict positivity on the whole small-pole interval. -/
theorem lastWord_early_pole_polynomial_pos {R p : ℝ} (hR : 3 < R) (hR₁ : R ≤ 25 / 4)
    (hp : 0 ≤ p) (hp₁ : p ≤ 2 / R) :
    0 < lastWordEarlyPolePolynomial R p := by
  let b := 2 / R
  let a₂ := -68 * R ^ 2 + 102 * R - 12
  let a₃ := 78 - 8 * (R - 3) ^ 2
  let a₄ := -8 * (R + 3)
  let F := lastWordEarlyPolePolynomial R
  have hR₀ : 0 < R := by linarith only [hR]
  have hb : 0 < b := div_pos (by norm_num) hR₀
  have hb₁ : b ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR.le
  have hF₀ : 0 < F 0 := by
    have he : F 0 = 4 * R ^ 2 * (7 - R) + 22 * R - 4 := by
      unfold F lastWordEarlyPolePolynomial
      ring
    rw [he]
    have h₁ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg R))
      (show 0 ≤ 7 - R by linarith only [hR₁])
    linarith only [h₁, hR]
  have hFb : 0 < F b := by
    have hx : 0 < R - 3 := sub_pos.mpr hR
    have hx₁ : R - 3 ≤ 13 / 4 := by linarith only [hR₁]
    have hh := lastWord_early_pole_boundary_pos hx hx₁
    have he : R ^ 4 * F b =
        7314 + 9550 * (R - 3) + 6024 * (R - 3) ^ 2 + 2108 * (R - 3) ^ 3 +
          118 * (R - 3) ^ 4 - 166 * (R - 3) ^ 5 - 48 * (R - 3) ^ 6 - 4 * (R - 3) ^ 7 := by
      unfold F b lastWordEarlyPolePolynomial
      field_simp [hR₀.ne']
      ring
    rw [← he] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  have ha₂ : a₂ ≤ -318 := by
    unfold a₂
    have hh := mul_nonneg (sub_nonneg.mpr hR.le) (show 0 ≤ 68 * R + 102 by positivity)
    nlinarith only [hh]
  have ha₃ : a₃ ≤ 78 := by unfold a₃; nlinarith only [sq_nonneg (R - 3)]
  have ha₄ : a₄ ≤ 0 := by unfold a₄; linarith only [hR]
  have hA : 0 ≤ -a₂ - a₃ * (b + p) - a₄ * (b ^ 2 + b * p + p ^ 2) := by
    have hsum : b + p ≤ 4 / 3 := by linarith only [hb₁, hp₁]
    have hmul := (mul_le_mul_of_nonneg_right ha₃ (add_nonneg hb.le hp)).trans
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 78))
    have hpos : 0 ≤ b ^ 2 + b * p + p ^ 2 := by positivity
    have h₄ := mul_nonpos_of_nonpos_of_nonneg ha₄ hpos
    linarith only [ha₂, hmul, h₄]
  have hEq :
      b * F p = (b - p) * F 0 + p * F b +
        b * p * (b - p) * (-a₂ - a₃ * (b + p) - a₄ * (b ^ 2 + b * p + p ^ 2)) := by
    unfold F lastWordEarlyPolePolynomial a₂ a₃ a₄
    ring
  apply pos_of_mul_pos_right _ hb.le
  rw [hEq]
  have hp' : 0 < (b - p) * F 0 + p * F b := by
    rcases eq_or_lt_of_le hp with hzero | hpos
    · rw [← hzero, sub_zero, zero_mul, add_zero]
      exact mul_pos hb hF₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp₁) hF₀.le) (mul_pos hpos hFb)
  exact add_pos_of_pos_of_nonneg hp' (mul_nonneg (mul_nonneg (mul_nonneg hb.le hp)
    (sub_nonneg.mpr hp₁)) hA)

/-- The same two early inequalities force the first pole product
past the small-middle threshold. -/
theorem lastWord_small_middle_product_gt {R p q : ℝ}
    (hR : 3 < R) (hR₁ : R ≤ 25 / 4) (hp : 0 < p) (hq : 0 < q) (hq₁ : q < 1)
    (hdisc : (1 - q) * ((6 + 2 * p) * (R + p) + (1 - p) ^ 2 * (1 + q)) <
      (R - 1 - 2 * p) ^ 2)
    (hheight : R * q * (1 - p) + p * (1 + 3 * p) * q + (1 + p) * q ^ 2 <
      p * (1 + p) * R) :
    2 < p * R := by
  by_contra! hpR
  have hR₀ : 0 < R := by linarith only [hR]
  have hp₀ := (le_div_iff₀ hR₀).mpr hpR
  have hp₁ : p < 1 := hp₀.trans_lt ((div_lt_one hR₀).mpr (by linarith only [hR]))
  let A := (6 + 2 * p) * (R + p)
  let D := (R - 1 - 2 * p) ^ 2
  let E := R * (1 - p) + 1 + 2 * p + 3 * p ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hE : 0 < E := by
    unfold E
    have h₁ := mul_pos hR₀ (sub_pos.mpr hp₁)
    positivity
  have hdisc' : (1 - q) * A < D := by
    unfold A D
    have H := mul_nonneg (sub_nonneg.mpr hq₁.le)
      (mul_nonneg (sq_nonneg (1 - p)) (add_nonneg zero_le_one hq.le))
    linarith only [hdisc, H]
  have h' : A - D < A * q := by linarith only [hdisc']
  have hLarge := mul_lt_mul_of_pos_right h' (show 0 < 4 * E by positivity)
  have hQ := mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 4) hA).le
    (mul_nonneg (add_pos zero_lt_one hp).le (sq_nonneg (q - 1 / 2)))
  have hNeg := mul_lt_mul_of_pos_left hheight (mul_pos (by norm_num : (0 : ℝ) < 4) hA)
  have hF := lastWord_early_pole_polynomial_pos hR hR₁ hp.le hp₀
  change 0 < 4 * (A - D) * E - (1 + p) * (4 * p * R + 1) * A at hF
  unfold E at hLarge
  linarith only [hLarge, hQ, hNeg, hF]

end SPR.N7
