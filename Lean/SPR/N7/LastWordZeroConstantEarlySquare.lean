import SPR.N7.LastWordEarlyPoleReadout
import SPR.N7.LastWordZeroConstantFlatSpectrum

/-!
# The actual first square contact implies the middle pole bounds

From the first cubic zero we recover the same two sheet products.
Its exact equation and the first true height are the two inputs to
the strict middle pole comparison.
-/

namespace SPR.N7

open Polynomial

private theorem zeroConstant_quadratic_sheet_positive {S D h q : ℝ}
    (hh : 0 < h) (hq : 0 < q) (hqt : h * q < 1) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hDh : D ≤ h ^ 2) (hEnd : 0 ≤ h ^ 2 - h * S + D) :
    0 < directResidualU (-S) D 0 q ∧ 0 < directResidualV (-S) D 0 q := by
  have hV := (zeroConstantPair_early_envelope hh hq hqt hS hD hDh hEnd).1
  constructor
  · have he : directResidualU (-S) D 0 q = q * (q ^ 2 + S * q + D) := by
      unfold directResidualU
      ring
    rw [he]
    exact mul_pos hq (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) (mul_nonneg hS hq.le)) hD)
  · convert hV using 1
    unfold directResidualV
    ring

/-- The first genuine cubic zero forces equality between the two
original normalized sheet products. -/
theorem zeroConstant_first_square_ratio {u v w S D h q : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w) (hh : 0 < h) (hq : 0 < q) (hqt : h * q < 1)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hDh : D ≤ h ^ 2) (hEnd : 0 ≤ h ^ 2 - h * S + D)
    (hz : (zeroConstantFlatSpectra u v w S D).2.eval (q - q⁻¹) = 0) :
    directCayley u q * directCayley v q * directCayley w q *
      (q * ((q ^ 2 + S * q + D) / (1 - S * q + D * q ^ 2))) = 1 := by
  let t := q - q⁻¹
  let g := directResidualG (-S) D 0 t
  let J := directResidualJ D 0 t
  let S₁ := u + v + w
  let S₂ := u * v + v * w + u * w
  let S₃ := u * v * w
  let U₀ := directResidualU S₁ S₂ S₃ q
  let V₀ := directResidualV S₁ S₂ S₃ q
  let U := directResidualU (-S) D 0 q
  let V := directResidualV (-S) D 0 q
  obtain ⟨hU, hV⟩ := zeroConstant_quadratic_sheet_positive hh hq hqt hS hD hDh hEnd
  have hJ : 0 < J := directResidualJ_pos_of_products hq hU hV
  have hz₀ := (zeroConstantFlatSpectra_eval (u := u) (v := v) (w := w) (S := S) (t := t) hD).2
  change (zeroConstantFlatSpectra u v w S D).2.eval t = _ at hz
  rw [hz] at hz₀
  have hP : directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t = 0 := hz₀.symm
  have h := (directFlat_sheet_identities hq.ne' S₁ S₂ S₃ J g).2
  change -(U₀ * (q ^ 2 * (q + g) * J)) + V₀ * ((1 - q * g) * J) =
    q ^ 3 * J * (directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t) at h
  rw [hP, mul_zero] at h
  obtain ⟨he₁, he₂⟩ := directResidualUV_readouts (A₁ := -S) hq.ne' hJ.ne'
  change U = q ^ 2 * (q + g) * J at he₁
  change V = (1 - q * g) * J at he₂
  rw [← he₁, ← he₂] at h
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have h₁ : (q - u) * (q - v) * (q - w) = U₀ := by unfold U₀ directResidualU S₁ S₂ S₃; ring
  have h₂ : (1 + u * q) * (1 + v * q) * (1 + w * q) = V₀ := by
    unfold V₀ directResidualV S₁ S₂ S₃
    ring
  have hV₀ : 0 < V₀ := by rw [← h₂]; positivity
  have hRead : q * ((q ^ 2 + S * q + D) / (1 - S * q + D * q ^ 2)) = U / V := by
    unfold U V directResidualU directResidualV
    have hV' : 0 < 1 - S * q + D * q ^ 2 :=
      (zeroConstantPair_early_envelope hh hq hqt hS hD hDh hEnd).1
    rw [show 1 + -S * q + D * q ^ 2 + 0 * q ^ 3 = 1 - S * q + D * q ^ 2 by ring]
    field_simp [hV'.ne']
    ring
  rw [hRead]
  unfold directCayley
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, h₁, h₂]
  exact (div_eq_one_iff_eq (mul_pos hV₀ hV).ne').mpr (eq_of_sub_eq_zero (by linarith only [h]))

/-- The actual first zero and first height give the inequalities (77)
without creating a replacement source or new residual roots. -/
theorem zeroConstant_first_two_pole_readings {u v w S D h q s M : ℝ}
    (hu : 0 < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hh : 0 < h) (hwT : h * w < 1) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hDh : D ≤ h ^ 2) (hEnd : 0 ≤ h ^ 2 - h * S + D)
    (hsq : s = q - q⁻¹) (hUs : 2 * u < s) (hM : s < M)
    (hM' : 2 * M = (u - u⁻¹) + (v - v⁻¹) + (w - w⁻¹) + (u * v * w - (u * v * w)⁻¹))
    (hz : (zeroConstantFlatSpectra u v w S D).2.eval s = 0) :
    3 < v ^ 2 ∧ (v ^ 2 ≤ 25 / 4 → 2 < (u * v) * v ^ 2) := by
  have hq := hu.trans huq
  have huv := huq.trans hqv
  have hqT := (mul_lt_mul_of_pos_left (hqv.trans hvw) hh).trans hwT
  obtain ⟨_, hR⟩ := zeroConstantPair_early_bound hq (hqv.trans hvw) hh hwT hS hD hDh hEnd
  rw [hsq] at hz
  have he := zeroConstant_first_square_ratio hu huv hvw hh hq hqT hS hD hDh hEnd hz
  have hquad := zeroConstant_early_quadratic hu huq hqv hvw hR he
  have hsy : s < v - v⁻¹ := by
    rw [hsq]
    exact sub_lt_sub hqv ((inv_lt_inv₀ (hq.trans hqv) hq).mpr hqv)
  rw [← hsq] at hquad
  obtain ⟨h₁, h₂, h₃⟩ := zeroConstant_early_pole_inequalities hu huv hvw hUs hsy hM hM' hquad
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hQ := div_pos hv hw
  have hQ₁ := (div_lt_one hw).mpr hvw
  have hR₃ := lastWord_middle_square_gt_three (mul_pos hu hv) hQ hQ₁ h₁ h₂ h₃
  exact ⟨hR₃, fun h ↦ lastWord_small_middle_product_gt hR₃ h (mul_pos hu hv) hQ hQ₁ h₂ h₃⟩

end SPR.N7
