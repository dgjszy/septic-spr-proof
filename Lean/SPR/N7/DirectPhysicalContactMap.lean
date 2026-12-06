import SPR.N7.DirectPhysicalChartAlgebra
import SPR.N7.DirectResidualSheetRatio

/-!
# The actual contacts in the flat sheet

The ordinary origin map moves every positive original frequency with
the same strictly increasing change. The six-factor signed contact
ratio then gives the correct vanishing statement at that same point.
-/

namespace SPR.N7

/-- The positive parameter after moving the true physical origin. -/
noncomputable def directFlatParameter (h z : ℝ) : ℝ := (z - h) / (1 + h * z)

/-- The whole open physical half-line remains in the flat sheet. -/
theorem directFlatParameter_mem {h z : ℝ} (hh : 0 < h) (hz : h < z) :
    0 < directFlatParameter h z ∧ directFlatParameter h z < h⁻¹ := by
  have h₁ : 0 < 1 + h * z := by have := hh.trans hz; positivity
  refine ⟨div_pos (sub_pos.mpr hz) h₁, (div_lt_iff₀ h₁).mpr ?_⟩
  have he : h⁻¹ * (1 + h * z) = h⁻¹ + z := by
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  rw [he]
  linarith only [hh, inv_pos.mpr hh]

/-- The chart formulas are inverse throughout the physical domain. -/
theorem directPhysical_flatParameter {h z : ℝ} (hh : 0 < h) (hz : h < z) :
    directPhysicalParameter h (directFlatParameter h z) = z := by
  have h₁ : 0 < 1 + h * z := by have := hh.trans hz; positivity
  have h₂ : 0 < 1 - h * directFlatParameter h z := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using
      mul_lt_mul_of_pos_left (directFlatParameter_mem hh hz).2 hh)
  change (directFlatParameter h z + h) / (1 - h * directFlatParameter h z) = z
  apply (div_eq_iff h₂.ne').mpr
  have hmul : (1 + h * z) * directFlatParameter h z = z - h := by
    unfold directFlatParameter
    exact mul_div_cancel₀ _ h₁.ne'
  apply mul_left_cancel₀ h₁.ne'
  linear_combination (1 + z * h) * hmul

/-- The same Cayley factor is read in both coordinates. -/
theorem directCayley_flatParameter {h u z : ℝ} (hh : 0 < h) (hu : h < u) (hz : h < z) :
    directCayley (directFlatParameter h u) (directFlatParameter h z) = directCayley u z := by
  have hu₁ : 0 < 1 + h * u := by have := hh.trans hu; positivity
  have hz₁ : 0 < 1 + h * z := by have := hh.trans hz; positivity
  have huz : 0 < 1 + u * z := by have := hh.trans hu; have := hh.trans hz; positivity
  have h₁ : 0 < 1 + directFlatParameter h u * directFlatParameter h z := by
    have hpu := (directFlatParameter_mem hh hu).1
    have hpz := (directFlatParameter_mem hh hz).1
    positivity
  unfold directCayley
  apply (div_eq_div_iff h₁.ne' huz.ne').mpr
  have hmul_u : (1 + h * u) * directFlatParameter h u = u - h := by
    unfold directFlatParameter
    exact mul_div_cancel₀ _ hu₁.ne'
  have hmul_z : (1 + h * z) * directFlatParameter h z = z - h := by
    unfold directFlatParameter
    exact mul_div_cancel₀ _ hz₁.ne'
  apply mul_left_cancel₀ (mul_ne_zero hu₁.ne' hz₁.ne')
  linear_combination
    ((1 + h * u) * (1 + u * z) - (z - u) * (u - h)) * hmul_z -
    ((1 + h * z) * (1 + u * z) + (z - u) * (1 + h * z) * directFlatParameter h z) * hmul_u

/-- The three residual factors transform together with one positive scale. -/
theorem directPhysical_residual_ratio {h r s d z : ℝ}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) (hz : h < z) :
    let q := directFlatParameter h z
    let A := directPhysicalSymmetric h r s d
    directCayley r z * ((z ^ 2 + s * z + d) / (1 - s * z + d * z ^ 2)) =
      directResidualU A.1 A.2.1 A.2.2 q / directResidualV A.1 A.2.1 A.2.2 q := by
  let q := directFlatParameter h z
  let A := directPhysicalSymmetric h r s d
  let L := q + h
  let M := 1 - h * q
  let K := directPhysicalProductScale h r s d
  have hh := hr.trans hrh
  have ⟨hq, hqh⟩ := directFlatParameter_mem hh hz
  have hM : 0 < M := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hqh hh)
  have he : z = L / M := (directPhysical_flatParameter hh hz).symm
  obtain ⟨hU, hV⟩ := directPhysical_product_identity hr hrh hd hds q
  change (L - r * M) * (L ^ 2 + s * L * M + d * M ^ 2) =
    K * directResidualU A.1 A.2.1 A.2.2 q at hU
  change (M + r * L) * (M ^ 2 - s * L * M + d * L ^ 2) =
    K * directResidualV A.1 A.2.1 A.2.2 q at hV
  have hU' : ((z - r) * (z ^ 2 + s * z + d)) * M ^ 3 =
      K * directResidualU A.1 A.2.1 A.2.2 q := by
    rw [← hU, he]
    field_simp [hM.ne']
  have hV' : ((1 + r * z) * (1 - s * z + d * z ^ 2)) * M ^ 3 =
      K * directResidualV A.1 A.2.1 A.2.2 q := by
    rw [← hV, he]
    field_simp [hM.ne']
  have hK := directPhysical_product_scale_pos hr hrh hd hds
  have hz₀ := hh.trans hz
  have hden := mul_pos (show 0 < 1 + r * z by positivity)
    (directResidual_early_den_pos hd hds z)
  have hV₀ := (directPhysical_products_pos hr hrh hd hds hq hqh.le).2
  change 0 < directResidualV A.1 A.2.1 A.2.2 q at hV₀
  change 0 < K at hK
  change _ = directResidualU A.1 A.2.1 A.2.2 q / directResidualV A.1 A.2.1 A.2.2 q
  unfold directCayley
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hden.ne' hV₀.ne').mpr
  apply mul_left_cancel₀ hK.ne'
  linear_combination ((1 + r * z) * (1 - s * z + d * z ^ 2)) * hU' -
    ((z - r) * (z ^ 2 + s * z + d)) * hV'

end SPR.N7
