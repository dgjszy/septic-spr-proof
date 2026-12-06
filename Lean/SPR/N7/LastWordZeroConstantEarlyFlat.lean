import SPR.N7.LastWordZeroConstantContactRatios
import SPR.N7.DirectPhysicalContactMap

/-!
# Angular readout at the same early physical contact
-/

namespace SPR.N7

/-- The positive angular product gives the precise lower early
contact location in the common flat chart. -/
theorem zeroConstant_early_flat_bound {h u q : ℝ} (hh : 0 < h) (hu : h < u) (hq : h < q)
    (he : 1 < directCayley h q * directCayley u q) :
    2 * directFlatParameter h u < directFlatParameter h q - (directFlatParameter h q)⁻¹ := by
  let U := directFlatParameter h u
  let Q := directFlatParameter h q
  have hU := (directFlatParameter_mem hh hu).1
  have hQ := (directFlatParameter_mem hh hq).1
  have hf : directCayley h q = Q := by
    unfold Q directFlatParameter directCayley
    rw [mul_comm h q]
  rw [hf, ← directCayley_flatParameter hh hu hq] at he
  change 1 < Q * directCayley U Q at he
  have hden : 0 < 1 + U * Q := by positivity
  unfold directCayley at he
  rw [← mul_div_assoc] at he
  have h := (one_lt_div hden).mp he
  apply lt_of_mul_lt_mul_right _ hQ.le
  change 2 * U * Q < (Q - Q⁻¹) * Q
  rw [sub_mul, inv_mul_cancel₀ hQ.ne']
  linarith only [h]

end SPR.N7
