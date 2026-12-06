import SPR.N7.LastWordZeroConstantFlatPair
import SPR.N7.DirectPhysicalContactMap

/-!
# The origin root and its quadratic pair on both physical sheets

The original three residual factors retain their common positive
homogeneous multiplier. The physical-origin factor moves to zero
and both flat cubic readings remain strictly positive.
-/

namespace SPR.N7

/-- The exact residual ratio at the same original and flat frequencies. -/
theorem zeroConstantFlat_residual_ratio {h s d z : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (hs : s ≤ 0)
    (hprod : ∀ q > h, 0 < (q ^ 2 + s * q + d) * (1 - s * q + d * q ^ 2))
    (hz : h < z) :
    let q := directFlatParameter h z
    let S := (directPhysicalPair h s d).1
    let D := (directPhysicalPair h s d).2
    0 < directResidualU (-S) D 0 q ∧ 0 < directResidualV (-S) D 0 q ∧
      directCayley h z * ((z ^ 2 + s * z + d) / (1 - s * z + d * z ^ 2)) =
        directResidualU (-S) D 0 q / directResidualV (-S) D 0 q := by
  let q := directFlatParameter h z
  let L := q + h
  let M := 1 - h * q
  let K := zeroConstantPairScale h s d
  let S := (directPhysicalPair h s d).1
  let D := (directPhysicalPair h s d).2
  let U := q ^ 2 + S * q + D
  let V := 1 - S * q + D * q ^ 2
  let U₀ := z ^ 2 + s * z + d
  let V₀ := 1 - s * z + d * z ^ 2
  have hK := zeroConstantPairScale_pos hh hs hd
  have ⟨hq, hqh⟩ := directFlatParameter_mem hh hz
  have hM : 0 < M := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hqh hh)
  have he : z = L / M := (directPhysical_flatParameter hh hz).symm
  obtain ⟨ha, hb⟩ := zeroConstantPair_homogeneous hh hs hd q
  change L ^ 2 + s * L * M + d * M ^ 2 = K * U at ha
  change M ^ 2 - s * L * M + d * L ^ 2 = K * V at hb
  have hU : U₀ * M ^ 2 = K * U := by
    rw [← ha]
    unfold U₀
    rw [he]
    field_simp [hM.ne'] <;> ring
  have hV : V₀ * M ^ 2 = K * V := by
    rw [← hb]
    unfold V₀
    rw [he]
    field_simp [hM.ne'] <;> ring
  obtain ⟨hU₀, hV₀⟩ := zeroConstant_residual_products_pos hh hd hprod hz
  have hU' : 0 < U := pos_of_mul_pos_right (hU ▸ mul_pos hU₀ (sq_pos_of_pos hM)) hK.le
  have hV' : 0 < V := pos_of_mul_pos_right (hV ▸ mul_pos hV₀ (sq_pos_of_pos hM)) hK.le
  have hUf : directResidualU (-S) D 0 q = q * U := by unfold directResidualU U; ring
  have hVf : directResidualV (-S) D 0 q = V := by unfold directResidualV V; ring
  have hC : directCayley h z = q := by unfold directCayley q directFlatParameter; rw [mul_comm]
  change _ ∧ _ ∧ directCayley h z * (U₀ / V₀) = _
  rw [hUf, hVf, hC]
  refine ⟨mul_pos hq hU', hV', ?_⟩
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hV₀.ne' hV'.ne').mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 hM.ne')
  change (q * U₀ * V) * M ^ 2 = (q * U * V₀) * M ^ 2
  linear_combination q * V * hU - q * U * hV

end SPR.N7
