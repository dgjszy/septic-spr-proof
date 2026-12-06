import SPR.N7.DirectPhysicalContactMap

/-!
# Exact zero readings at the two sets of original square contacts

The late contacts are the sum of the two sheet products. The early
contacts and last contact are their signed difference. All the
divided factors are strictly positive on the physical sheet.
-/

namespace SPR.N7

open Set

/-- A signed contact ratio in the same flat chart gives the
corresponding vanishing expression. -/
theorem directFlatContact_zero {u v w A₁ A₂ A₃ q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hq : 0 < q)
    (hU : 0 < directResidualU A₁ A₂ A₃ q)
    (hV : 0 < directResidualV A₁ A₂ A₃ q)
    (ε : Bool)
    (he : directCayley u q * directCayley v q * directCayley w q *
      (directResidualU A₁ A₂ A₃ q / directResidualV A₁ A₂ A₃ q) =
        if ε then 1 else -1) :
    let t := q - q⁻¹
    let g := directResidualG A₁ A₂ A₃ t
    let S₁ := u + v + w
    let S₂ := u * v + v * w + u * w
    let S₃ := u * v * w
    if ε then directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t = 0
    else directFilledQuadratic u v w g t = 0 := by
  let t := q - q⁻¹
  let g := directResidualG A₁ A₂ A₃ t
  let J := directResidualJ A₂ A₃ t
  let S₁ := u + v + w
  let S₂ := u * v + v * w + u * w
  let S₃ := u * v * w
  have hJ : 0 < J := directResidualJ_pos_of_products hq hU hV
  have hDu : 0 < 1 + u * q := by positivity
  have hDv : 0 < 1 + v * q := by positivity
  have hDw : 0 < 1 + w * q := by positivity
  have hAll := mul_pos (mul_pos (mul_pos hDu hDv) hDw) hV
  unfold directCayley at he
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm] at he
  have hbal := (div_eq_iff hAll.ne').mp he
  have ⟨hUf, hVf⟩ := directResidualUV_readouts (A₁ := A₁) hq.ne' hJ.ne'
  have hProd₁ : (q - u) * (q - v) * (q - w) = directResidualU S₁ S₂ S₃ q := by
    unfold directResidualU S₁ S₂ S₃
    ring
  have hProd₂ : (1 + u * q) * (1 + v * q) * (1 + w * q) =
      directResidualV S₁ S₂ S₃ q := by
    unfold directResidualV S₁ S₂ S₃
    ring
  rw [hProd₁, hProd₂, hUf, hVf] at hbal
  obtain ⟨hLate, hEarly⟩ := directFlat_sheet_identities hq.ne' S₁ S₂ S₃ J g
  cases ε
  · simp only [Bool.false_eq_true, if_false] at hbal ⊢
    have hzero : q ^ 2 * (q ^ 2 + 1) * J *
        (directFlatD₀ S₁ S₂ t - g * directFlatR S₁ S₃ t) = 0 := by
      linear_combination hbal - hLate
    have hpos : 0 < q ^ 2 * (q ^ 2 + 1) * J := by positivity
    have hz := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
    exact (directFlat_filled (u := u) (v := v) (w := w) (g := g) (t := t)).symm.trans hz
  · simp only [if_true] at hbal ⊢
    have hzero : q ^ 3 * J * (directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t) = 0 := by
      linear_combination -hbal - hEarly
    exact (mul_eq_zero.mp hzero).resolve_left (mul_pos (pow_pos hq 3) hJ).ne'

end SPR.N7

namespace SPR.N7

/-- Transport one of the five actual squared contacts using the
same residual factors and the same reference parameters. -/
theorem directPhysicalContact_flat_zero {h r σ δ u v w z : ℝ}
    (hr : 0 < r) (hrh : r < h) (hδ : 0 < δ) (hdisc : σ ^ 2 < 4 * δ)
    (hu : h < u) (hv : h < v) (hw : h < w) (hz : h < z)
    (ε : Bool)
    (he : directCayley r z * directCayley u z *
      ((z ^ 2 + σ * z + δ) / (1 - σ * z + δ * z ^ 2)) *
      (directCayley v z * directCayley w z) = if ε then 1 else -1) :
    let q := directFlatParameter h z
    let t := q - q⁻¹
    let A := directPhysicalSymmetric h r σ δ
    let g := directResidualG A.1 A.2.1 A.2.2 t
    let U := directFlatParameter h u
    let V := directFlatParameter h v
    let W := directFlatParameter h w
    let S₁ := U + V + W
    let S₂ := U * V + V * W + U * W
    let S₃ := U * V * W
    if ε then directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t = 0
    else directFilledQuadratic U V W g t = 0 := by
  let q := directFlatParameter h z
  let A := directPhysicalSymmetric h r σ δ
  let U := directFlatParameter h u
  let V := directFlatParameter h v
  let W := directFlatParameter h w
  have hh := hr.trans hrh
  have ⟨hq, hq'⟩ := directFlatParameter_mem hh hz
  have ⟨hA₁, hA₂⟩ := directPhysical_products_pos hr hrh hδ hdisc hq hq'.le
  have hprod : directCayley U q * directCayley V q * directCayley W q *
      (directResidualU A.1 A.2.1 A.2.2 q / directResidualV A.1 A.2.1 A.2.2 q) =
        if ε then 1 else -1 := by
    rw [directCayley_flatParameter hh hu hz, directCayley_flatParameter hh hv hz,
      directCayley_flatParameter hh hw hz]
    rw [← directPhysical_residual_ratio hr hrh hδ hdisc hz]
    linear_combination he
  exact directFlatContact_zero (directFlatParameter_mem hh hu).1 (directFlatParameter_mem hh hv).1
    (directFlatParameter_mem hh hw).1 hq hA₁ hA₂ ε hprod

end SPR.N7
