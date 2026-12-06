import SPR.N7.LastWordOrdinaryWidthRoot
import SPR.N7.DirectPhysicalProducts
import SPR.N7.DirectResidualWidthRecovery

/-!
# The ordinary width after moving its physical origin

The true ordinary polynomial has zero quadratic coefficient.
After the common projective transformation its numerator has
zero derivative at the actual finite endpoint of the flat chart.
-/

namespace SPR.N7

open Polynomial

/-- The product of the two flat residual readings is the
positive width factor times the cube of the sheet parameter. -/
theorem directResidualUV_widthIdentity {A₁ A₂ A₃ q : ℝ}
    (hq : 0 < q)
    (hJ : 0 < directResidualJ A₂ A₃ (q - q⁻¹)) :
    let t := q - q⁻¹
    let J := directResidualJ A₂ A₃ t
    let G := directResidualG A₁ A₂ A₃ t
    directResidualU A₁ A₂ A₃ q * directResidualV A₁ A₂ A₃ q =
      q ^ 3 * J ^ 2 * (1 - t * G - G ^ 2) := by
  obtain ⟨hu, hv⟩ := directResidualUV_readouts hq.ne' hJ.ne'
  rw [hu, hv]
  dsimp only
  generalize directResidualJ A₂ A₃ (q - q⁻¹) = J
  generalize directResidualG A₁ A₂ A₃ (q - q⁻¹) = G
  field_simp [hq.ne']
  ring

/-- The product before the physical origin change reads
exactly the true ordinary cubic width at the same original frequency. -/
theorem directResidual_original_width {A q r d s : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let t := lastWordCayleyFrequency A q
    ((q - r) * (q ^ 2 + s * q + d)) * ((1 + r * q) * (1 - s * q + d * q ^ 2)) =
      r * q ^ 3 * (directResidualWidthShape A (r⁻¹ - r) d s).eval t := by
  simp only [directResidualWidthShape, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow]
  unfold lastWordCayleyFrequency
  field_simp [hr.ne', hq.ne']
  ring

/-- The cubic with missing quadratic coefficient in the original
frequency has this precise cleared polynomial in the flat frequency. -/
noncomputable def directPhysicalCubic (T w₀ w₁ w₃ : ℝ) : ℝ[X] :=
  C w₀ * (C T - X) ^ 3 + C (w₁ * (T ^ 2 + 4)) * (C T - X) ^ 2 +
    C (w₃ * (T ^ 2 + 4) ^ 3)

/-- The factor attached to the projective width is constant on
the entire flat frequency interval. -/
noncomputable def directPhysicalWidthScale (h r s d μ : ℝ) : ℝ :=
  r * h ^ 3 / (μ * (directPhysicalProductScale h r s d) ^ 2)

/-- The true cubic width and the flat residual share the same exact value
after clearing the whole denominator. -/
theorem directPhysical_width_value {h r s d μ : ℝ} {W : ℝ[X]}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h) (r⁻¹ - r) d s)
    (hn : W.natDegree ≤ 3) (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3)
    {q : ℝ} (hq : 0 < q) (hq' : q < h⁻¹) :
    let t := q - q⁻¹
    let T := directPhysicalEndpoint h
    let R := directPhysicalSymmetric h r s d
    let J := directResidualJ R.2.1 R.2.2 t
    let G := directResidualG R.1 R.2.1 R.2.2 t
    J ^ 2 * (1 - t * G - G ^ 2) =
      directPhysicalWidthScale h r s d μ *
        (directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3)).eval t := by
  let T := directPhysicalEndpoint h
  let t := q - q⁻¹
  let R := directPhysicalSymmetric h r s d
  let L := q + h
  let M := 1 - h * q
  let K := directPhysicalProductScale h r s d
  let z := directPhysicalParameter h q
  let U := directResidualU R.1 R.2.1 R.2.2 q
  let V := directResidualV R.1 R.2.1 R.2.2 q
  have hh := hr.trans hrh
  have hK := directPhysical_product_scale_pos hr hrh hd hds
  have hL : 0 < L := add_pos hq hh
  have hM : 0 < M := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hq' hh)
  have hz : 0 < z := div_pos hL hM
  have hDen : L * M = h * q * (T - t) := directPhysical_denominator hh hq
  have hDist : 0 < T - t := by
    have h := mul_pos hL hM
    rw [hDen] at h
    exact pos_of_mul_pos_right h (mul_pos hh hq).le
  have ⟨hu, hv⟩ := directPhysical_products_pos hr hrh hd hds hq hq'.le
  have hJ := directResidualJ_pos_of_products hq hu hv
  have hflat := directResidualUV_widthIdentity (A₁ := R.1) hq hJ
  obtain ⟨hOldU, hOldV⟩ := directPhysical_product_identity hr hrh hd hds q
  change (L - r * M) * (L ^ 2 + s * L * M + d * M ^ 2) = K * U at hOldU
  change (M + r * L) * (M ^ 2 - s * L * M + d * L ^ 2) = K * V at hOldV
  have hOldU' : ((z - r) * (z ^ 2 + s * z + d)) * M ^ 3 = K * U := by
    rw [← hOldU]
    unfold z directPhysicalParameter
    change (L / M - r) * ((L / M) ^ 2 + s * (L / M) + d) * M ^ 3 = _
    field_simp [hM.ne']
  have hOldV' : ((1 + r * z) * (1 - s * z + d * z ^ 2)) * M ^ 3 = K * V := by
    rw [← hOldV]
    unfold z directPhysicalParameter
    change (1 + r * (L / M)) * (1 - s * (L / M) + d * (L / M) ^ 2) * M ^ 3 = _
    field_simp [hM.ne']
  have ho := directResidual_original_width (A := T) (d := d) (s := s) hz hr
  dsimp only at ho
  have hw : W.eval (lastWordCayleyFrequency T z) =
      μ * (directResidualWidthShape T (r⁻¹ - r) d s).eval (lastWordCayleyFrequency T z) := by
    rw [hW, eval_mul, eval_C]
  have hm : μ * (K ^ 2 * (U * V)) =
      r * ((L * M) ^ 3 * W.eval (lastWordCayleyFrequency T z)) := by
    rw [hw]
    have he := congrArg₂ (· * ·) hOldU' hOldV'
    have hprod : (z * M) ^ 3 * M ^ 3 = (L * M) ^ 3 := by
      have hzM : z * M = L := div_mul_cancel₀ _ hM.ne'
      rw [hzM, mul_pow]
    linear_combination μ * (M ^ 6 * ho - he) + μ * r *
      (directResidualWidthShape T (r⁻¹ - r) d s).eval (lastWordCayleyFrequency T z) * hprod
  change U * V = q ^ 3 * directResidualJ R.2.1 R.2.2 t ^ 2 *
    (1 - t * directResidualG R.1 R.2.1 R.2.2 t -
      directResidualG R.1 R.2.1 R.2.2 t ^ 2) at hflat
  rw [hDen, hflat, directPhysical_frequency hh hq hq'] at hm
  let a := T ^ 2 + 4
  have hWform : W = C (W.coeff 3) * (X ^ 3 + C (W.coeff 1 / W.coeff 3) * X +
      C (W.coeff 0 / W.coeff 3)) := lastWord_width_cubic_readout hn h₂ h₃
  have hval := congrArg (eval (a / (T - t))) hWform
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_pow] at hval
  have hrounded : (T - t) ^ 3 * W.eval (a / (T - t)) =
      (directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3)).eval t := by
    rw [hval]
    simp only [directPhysicalCubic, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
    change _ = W.coeff 0 * (T - t) ^ 3 + W.coeff 1 * a * (T - t) ^ 2 + W.coeff 3 * a ^ 3
    field_simp [hDist.ne', h₃.ne']
    ring
  dsimp only
  change directResidualJ R.2.1 R.2.2 t ^ 2 * (1 - t * directResidualG R.1 R.2.1 R.2.2 t -
      directResidualG R.1 R.2.1 R.2.2 t ^ 2) =
    directPhysicalWidthScale h r s d μ * (directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3)).eval t
  unfold directPhysicalWidthScale
  change _ = (r * h ^ 3 / (μ * K ^ 2)) * _
  have hμK : 0 < μ * K ^ 2 := mul_pos hμ (sq_pos_of_pos hK)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hμK.ne').mpr
  apply mul_right_cancel₀ (pow_ne_zero 3 hq.ne')
  rw [← hrounded]
  change _ = r * ((h * q * (T - t)) ^ 3 * W.eval (a / (T - t))) at hm
  linear_combination hm

end SPR.N7
