import SPR.N7.LastWordZeroConstantFlatPair
import SPR.N7.DirectPhysicalWidthTransfer
import SPR.N7.CubicWidthHermite

/-!
# The actual zero-constant width in the flat frequency

The quadratic pair product is the width after removing its one
physical-origin factor. At the flat endpoint the remaining physical
linear and quadratic width coefficients give the exact derivative sign.
-/

namespace SPR.N7

open Polynomial

/-- The flat quadratic from the two reciprocal sheets. -/
noncomputable def zeroConstantFlatWidth (S D : ℝ) : ℝ[X] :=
  C D * X ^ 2 + C (S * (D - 1)) * X + C ((1 + D) ^ 2 - S ^ 2)

/-- Evaluation of the same ordinary quadratic after the physical origin change. -/
theorem zeroConstantFlatPair_product {S D q : ℝ} (hq : q ≠ 0) :
    (q ^ 2 + S * q + D) * (1 - S * q + D * q ^ 2) =
      q ^ 2 * (zeroConstantFlatWidth S D).eval (q - q⁻¹) := by
  have h := lastWordCayley_quadratic_pair hq S D
  simp only [zeroConstantFlatWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hD : q ^ 2 * ((-q⁻¹) ^ 2 + S * -q⁻¹ + D) = 1 - S * q + D * q ^ 2 := by
    field_simp [hq] <;> ring
  linear_combination -(q ^ 2 + S * q + D) * hD + q ^ 2 * h

/-- The cleared physical width becomes the flat quadratic with the
same ordinary coefficients, computed from the actual shell parameter. -/
theorem zeroConstantFlatWidth_value {h s d μ : ℝ} {W : ℝ[X]}
    (hh : 0 < h) (hs : s ≤ 0) (hd : 0 ≤ d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h)
      (directPhysicalEndpoint h) d s)
    (hn : W.natDegree ≤ 3) (hw₀ : W.coeff 0 = 0) {q : ℝ} (hq : 0 < q) (hqh : q < h⁻¹) :
    let T := directPhysicalEndpoint h
    let t := q - q⁻¹
    let K := zeroConstantPairScale h s d
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    (zeroConstantFlatWidth S D).eval t =
      h ^ 2 / (μ * K ^ 2) *
        (W.coeff 1 * (T - t) ^ 2 + W.coeff 2 * (T ^ 2 + 4) * (T - t) +
          W.coeff 3 * (T ^ 2 + 4) ^ 2) := by
  let T := directPhysicalEndpoint h
  let t := q - q⁻¹
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  let L := q + h
  let M := 1 - h * q
  let z := directPhysicalParameter h q
  let τ := lastWordCayleyFrequency T z
  have hK : 0 < K := zeroConstantPairScale_pos hh hs hd
  have hL : 0 < L := add_pos hq hh
  have hM : 0 < M := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hqh hh)
  have hz : 0 < z := div_pos hL hM
  have hDist : 0 < T - t := by
    have he := mul_pos hL hM
    change 0 < (q + h) * (1 - h * q) at he
    rw [directPhysical_denominator hh hq] at he
    exact pos_of_mul_pos_right he (mul_pos hh hq).le
  have hτ : 0 < τ := by
    rw [show τ = (T ^ 2 + 4) / (T - t) from directPhysical_frequency hh hq hqh]
    exact div_pos (by positivity) hDist
  have hfreq : z - z⁻¹ = τ - T := by unfold τ lastWordCayleyFrequency; ring
  let U := z ^ 2 + s * z + d
  let V := 1 - s * z + d * z ^ 2
  let Up := q ^ 2 + S * q + D
  let Vp := 1 - S * q + D * q ^ 2
  let F := (zeroConstantFlatWidth S D).eval t
  have hW' : z ^ 2 * W.eval τ = μ * τ * (U * V) := by
    have hz' : z ^ 2 * ((-z⁻¹) ^ 2 + s * (-z⁻¹) + d) = V := by
      unfold V
      field_simp [hz.ne'] <;> ring
    have hUV := lastWordCayley_quadratic_pair hz.ne' s d
    rw [hfreq] at hUV
    change U * ((-z⁻¹) ^ 2 + s * (-z⁻¹) + d) = _ at hUV
    rw [hW]
    simp only [eval_mul, eval_C, directResidualWidthShape, eval_add, eval_X, eval_sub,
      eval_pow, sub_self, add_zero]
    linear_combination -μ * τ * z ^ 2 * hUV + μ * τ * U * hz'
  obtain ⟨hU, hV⟩ := zeroConstantPair_homogeneous hh hs hd q
  change L ^ 2 + s * L * M + d * M ^ 2 = K * Up at hU
  change M ^ 2 - s * L * M + d * L ^ 2 = K * Vp at hV
  have hU' : U * M ^ 2 = K * Up := by
    rw [← hU]
    change ((L / M) ^ 2 + s * (L / M) + d) * M ^ 2 = _
    field_simp [hM.ne']
  have hV' : V * M ^ 2 = K * Vp := by
    rw [← hV]
    change (1 - s * (L / M) + d * (L / M) ^ 2) * M ^ 2 = _
    field_simp [hM.ne']
  have hF : Up * Vp = q ^ 2 * F := zeroConstantFlatPair_product hq.ne'
  have hDen : L * M = h * q * (T - t) := directPhysical_denominator hh hq
  have hzM : z * M = L := div_mul_cancel₀ _ hM.ne'
  have hleft : z ^ 2 * M ^ 4 = h ^ 2 * q ^ 2 * (T - t) ^ 2 := by
    calc
      _ = (z * M) ^ 2 * M ^ 2 := by ring
      _ = (L * M) ^ 2 := by rw [hzM, mul_pow]
      _ = _ := by rw [hDen]; ring
  have hm : μ * τ * K ^ 2 * F = h ^ 2 * (T - t) ^ 2 * W.eval τ := by
    have hprod := congrArg₂ (· * ·) hU' hV'
    apply mul_right_cancel₀ (sq_pos_of_pos hq).ne'
    linear_combination -M ^ 4 * hW' + W.eval τ * hleft -
      μ * τ * hprod - μ * τ * K ^ 2 * hF
  let a := T ^ 2 + 4
  have hτ' : τ = a / (T - t) := directPhysical_frequency hh hq hqh
  have hEval : (T - t) ^ 2 * W.eval τ =
      τ * (W.coeff 1 * (T - t) ^ 2 + W.coeff 2 * a * (T - t) + W.coeff 3 * a ^ 2) := by
    rw [eval_width_degree_three hn, hw₀, zero_add, hτ']
    field_simp [hDist.ne']
  change F = h ^ 2 / (μ * K ^ 2) * _
  have hμK : 0 < μ * K ^ 2 := mul_pos hμ (sq_pos_of_pos hK)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hμK.ne').mpr
  apply mul_left_cancel₀ hτ.ne'
  linear_combination hm + h ^ 2 * hEval

end SPR.N7
