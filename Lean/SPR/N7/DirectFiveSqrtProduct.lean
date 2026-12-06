import SPR.N7.DirectFiveSqrtCurvature
import SPR.N7.DirectFiveSqrtJets
import Mathlib.Tactic

/-!
# Third derivatives for the saturated comparison

After shifting the variable, the cubic multiplier times the square-root
ratio becomes the positive root factor times a quadratic plus a single
inverse term. The three derivatives have explicit real formulas.
-/

namespace SPR.N7

/-- The factor multiplying the root in shifted coordinates. -/
noncomputable def cubicRootMultiplier (b c d r : ℝ) : ℝ :=
  -r ^ 2 + b * r - c + d / r

/-- The first derivative of the shifted multiplier. -/
noncomputable def cubicRootMultiplierFirst (b d r : ℝ) : ℝ :=
  -2 * r + b - d / r ^ 2

/-- The second derivative of the shifted multiplier. -/
noncomputable def cubicRootMultiplierSecond (d r : ℝ) : ℝ :=
  -2 + 2 * d / r ^ 3

/-- The third derivative of the shifted multiplier. -/
noncomputable def cubicRootMultiplierThird (d r : ℝ) : ℝ :=
  -(6 * d) / r ^ 4

private theorem multiplier_first (b c d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootMultiplier b c d) (cubicRootMultiplierFirst b d r) r := by
  have h := (((((hasDerivAt_id r).pow 2).neg.add ((hasDerivAt_id r).const_mul b)).sub_const c).add
    ((hasDerivAt_const r d).div (hasDerivAt_id r) hr.ne'))
  convert h using 1
  unfold cubicRootMultiplierFirst
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, zero_mul, zero_sub]
  ring

private theorem multiplier_second (b d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootMultiplierFirst b d) (cubicRootMultiplierSecond d r) r := by
  have h := (((hasDerivAt_id r).const_mul (-2)).add_const b).sub
    ((hasDerivAt_const r d).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne'))
  convert h using 1
  unfold cubicRootMultiplierSecond
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, zero_mul, zero_sub]
  field_simp [hr.ne']
  ring

private theorem multiplier_third (d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootMultiplierSecond d) (cubicRootMultiplierThird d r) r := by
  have h := ((hasDerivAt_const r (2 * d)).div ((hasDerivAt_id r).pow 3)
    (pow_ne_zero _ hr.ne')).const_add (-2)
  convert h using 1
  unfold cubicRootMultiplierThird
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, zero_mul, zero_sub]
  field_simp [hr.ne']
  ring

/-- The product used for the weighted cubic after the positive shift. -/
noncomputable def cubicRootProduct (δ b c d r : ℝ) : ℝ :=
  outerSqrt δ r * cubicRootMultiplier b c d r

/-- The first derivative of the product. -/
noncomputable def cubicRootProductFirst (δ b c d r : ℝ) : ℝ :=
  outerSqrtFirst δ r * cubicRootMultiplier b c d r +
    outerSqrt δ r * cubicRootMultiplierFirst b d r

/-- The second derivative of the product. -/
noncomputable def cubicRootProductSecond (δ b c d r : ℝ) : ℝ :=
  outerSqrtSecond δ r * cubicRootMultiplier b c d r +
    2 * outerSqrtFirst δ r * cubicRootMultiplierFirst b d r +
    outerSqrt δ r * cubicRootMultiplierSecond d r

/-- The third derivative of the product. -/
noncomputable def cubicRootProductThird (δ b c d r : ℝ) : ℝ :=
  outerSqrtThird δ r * cubicRootMultiplier b c d r +
    3 * outerSqrtSecond δ r * cubicRootMultiplierFirst b d r +
    3 * outerSqrtFirst δ r * cubicRootMultiplierSecond d r +
    outerSqrt δ r * cubicRootMultiplierThird d r

/-- First product rule for the shifted comparison function. -/
theorem hasDerivAt_cubicRootProduct {δ : ℝ} (hδ : 0 ≤ δ) (b c d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootProduct δ b c d) (cubicRootProductFirst δ b c d r) r :=
  (hasDerivAt_outerSqrt hδ hr).mul (multiplier_first b c d hr)

/-- Second product rule for the shifted comparison function. -/
theorem hasDerivAt_cubicRootProductFirst {δ : ℝ} (hδ : 0 ≤ δ) (b c d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootProductFirst δ b c d) (cubicRootProductSecond δ b c d r) r := by
  have h₁ := (hasDerivAt_outerSqrtFirst hδ hr).mul (multiplier_first b c d hr)
  have h₂ := (hasDerivAt_outerSqrt hδ hr).mul (multiplier_second b d hr)
  convert h₁.add h₂ using 1
  unfold cubicRootProductSecond
  ring

/-- Third product rule for the shifted comparison function. -/
theorem hasDerivAt_cubicRootProductSecond {δ : ℝ} (hδ : 0 ≤ δ) (b c d : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cubicRootProductSecond δ b c d) (cubicRootProductThird δ b c d r) r := by
  have h₁ := (hasDerivAt_outerSqrtSecond hδ hr).mul (multiplier_first b c d hr)
  have h₂ := ((hasDerivAt_outerSqrtFirst hδ hr).const_mul 2).mul (multiplier_second b d hr)
  have h₃ := (hasDerivAt_outerSqrt hδ hr).mul (multiplier_third d hr)
  convert (h₁.add h₂).add h₃ using 1
  unfold cubicRootProductThird
  ring

/-- For nonnegative coefficients of the shifted cubic, its weighted
third derivative is bounded above by minus six. -/
theorem cubicRootProductThird_le {δ b c d r : ℝ} (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r) :
    cubicRootProductThird δ b c d r ≤ -6 := by
  let R := outerSqrt δ r
  let D := r * (r + δ)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hr (add_pos_of_pos_of_nonneg hr hδ))
  have hR_eq : outerSqrt δ r = R := rfl
  have hR2 : R ^ 2 = D := Real.sq_sqrt (mul_nonneg hr.le (add_nonneg hr.le hδ))
  have hR4 : R ^ 4 = D ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hR2]
  have hR6 : R ^ 6 = D ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hR2]
  let U₁ := outerSqrtFirst δ r
  let U₂ := outerSqrtSecond δ r
  let U₃ := outerSqrtThird δ r
  have h0 : U₃ / r - 3 * U₂ / r ^ 2 + 6 * U₁ / r ^ 3 - 6 * R / r ^ 4 ≤ 0 := by
    have he :
        U₃ / r - 3 * U₂ / r ^ 2 + 6 * U₁ / r ^ 3 - 6 * R / r ^ 4 =
          (3 * δ ^ 2 * (2 * r + δ) * r ^ 3 + 6 * δ ^ 2 * R ^ 2 * r ^ 2 +
            24 * (2 * r + δ) * R ^ 4 * r - 48 * R ^ 6) / (8 * R ^ 5 * r ^ 4) := by
      unfold U₁ U₂ U₃ outerSqrtFirst outerSqrtSecond outerSqrtThird
      simp only [hR_eq]
      field_simp [hr.ne', hR.ne']
      ring
    rw [he, hR2, hR4, hR6]
    have hn : 3 * δ ^ 2 * (2 * r + δ) * r ^ 3 + 6 * δ ^ 2 * D * r ^ 2 +
        24 * (2 * r + δ) * D ^ 2 * r - 48 * D ^ 3 =
        -(3 * δ * r ^ 3 * (8 * r ^ 2 + 12 * r * δ + 5 * δ ^ 2)) := by
      unfold D
      ring
    rw [hn]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h1 : 0 ≤ U₃ := by
    dsimp only [U₃, outerSqrtThird]
    change 0 ≤ 3 * δ ^ 2 * (2 * r + δ) / (8 * R ^ 5)
    positivity
  have h2 : r * U₃ + 3 * U₂ ≤ 0 := by
    have he : r * U₃ + 3 * U₂ =
        (3 * δ ^ 2 * (2 * r + δ) * r - 6 * δ ^ 2 * R ^ 2) / (8 * R ^ 5) := by
      unfold U₂ U₃ outerSqrtSecond outerSqrtThird
      simp only [hR_eq]
      field_simp [hR.ne']
      ring
    rw [he, hR2]
    have hn : 3 * δ ^ 2 * (2 * r + δ) * r - 6 * δ ^ 2 * D = -(3 * δ ^ 3 * r) := by
      unfold D
      ring
    rw [hn]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have h3 : 6 ≤ r ^ 2 * U₃ + 6 * r * U₂ + 6 * U₁ := by
    have he : r ^ 2 * U₃ + 6 * r * U₂ + 6 * U₁ =
        (3 * δ ^ 2 * (2 * r + δ) * r ^ 2 - 12 * δ ^ 2 * R ^ 2 * r +
          24 * (2 * r + δ) * R ^ 4) / (8 * R ^ 5) := by
      unfold U₁ U₂ U₃ outerSqrtFirst outerSqrtSecond outerSqrtThird
      simp only [hR_eq]
      field_simp [hR.ne']
      ring
    rw [he, hR2, hR4]
    have hn : 3 * δ ^ 2 * (2 * r + δ) * r ^ 2 - 12 * δ ^ 2 * D * r +
        24 * (2 * r + δ) * D ^ 2 =
        3 * r ^ 2 * (16 * r ^ 3 + 40 * r ^ 2 * δ + 30 * r * δ ^ 2 + 5 * δ ^ 3) := by
      unfold D
      ring
    rw [hn]
    exact direct_sqrt_cubic_third_bound hr hδ
  have he : cubicRootProductThird δ b c d r =
      -(r ^ 2 * U₃ + 6 * r * U₂ + 6 * U₁) + b * (r * U₃ + 3 * U₂) - c * U₃ +
        d * (U₃ / r - 3 * U₂ / r ^ 2 + 6 * U₁ / r ^ 3 - 6 * R / r ^ 4) := by
    unfold cubicRootProductThird cubicRootMultiplier cubicRootMultiplierFirst
      cubicRootMultiplierSecond cubicRootMultiplierThird
    dsimp only [R, U₁, U₂, U₃]
    ring
  rw [he]
  linarith only [h3, mul_nonpos_of_nonneg_of_nonpos hb h2, mul_nonneg hc h1,
    mul_nonpos_of_nonneg_of_nonpos hd h0]

end SPR.N7
