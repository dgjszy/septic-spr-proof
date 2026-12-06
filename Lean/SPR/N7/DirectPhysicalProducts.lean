import SPR.N7.DirectPhysicalOriginMap

/-!
# The two residual products at and before the physical endpoint

Homogeneous numerator and denominator formulas allow evaluation
at the endpoint without requiring an infinite real frequency.
The whole product has one common and strictly positive scale.
-/

namespace SPR.N7

/-- The common positive scale of the three transformed factors. -/
noncomputable def directPhysicalProductScale (h r s d : ℝ) : ℝ :=
  (1 + r * h) * (1 - s * h + d * h ^ 2)

/-- Both residual products agree with the homogeneous expressions
from the same inverse change of variable. -/
theorem directPhysical_product_identity {h r s d : ℝ}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) (q : ℝ) :
    let L := q + h
    let M := 1 - h * q
    let R := directPhysicalSymmetric h r s d
    let K := directPhysicalProductScale h r s d
    (L - r * M) * (L ^ 2 + s * L * M + d * M ^ 2) =
      K * directResidualU R.1 R.2.1 R.2.2 q ∧
    (M + r * L) * (M ^ 2 - s * L * M + d * L ^ 2) =
      K * directResidualV R.1 R.2.1 R.2.2 q := by
  have hh := hr.trans hrh
  have hR : 0 < 1 + r * h := by positivity
  have hD := directResidual_early_den_pos hd hds h
  let a := directPhysicalRoot h r
  let Q := directPhysicalPair h s d
  let U := 1 + r * h
  let V := 1 - s * h + d * h ^ 2
  have ha : U * a = h - r := by
    unfold a U directPhysicalRoot
    exact mul_div_cancel₀ _ hR.ne'
  have hq₁ : V * Q.1 = 2 * h + s * (1 - h ^ 2) - 2 * d * h := by
    unfold Q V directPhysicalPair
    exact mul_div_cancel₀ _ hD.ne'
  have hq₂ : V * Q.2 = h ^ 2 + s * h + d := by
    unfold Q V directPhysicalPair
    exact mul_div_cancel₀ _ hD.ne'
  unfold directPhysicalSymmetric directPhysicalProductScale directResidualU directResidualV
  dsimp only
  let L := q + h
  let M := 1 - h * q
  constructor
  · change (L - r * M) * (L ^ 2 + s * L * M + d * M ^ 2) =
      (U * V) * (q ^ 3 - (-a - Q.1) * q ^ 2 + (a * Q.1 + Q.2) * q - -a * Q.2)
    have he : L - r * M = U * (q + a) := by
      unfold L M U at *
      linear_combination -ha
    have he' : L ^ 2 + s * L * M + d * M ^ 2 = V * (q ^ 2 + Q.1 * q + Q.2) := by
      unfold L M V at *
      linear_combination -q * hq₁ - hq₂
    rw [he, he']
    ring
  · change (M + r * L) * (M ^ 2 - s * L * M + d * L ^ 2) =
      (U * V) * (1 + (-a - Q.1) * q + (a * Q.1 + Q.2) * q ^ 2 + -a * Q.2 * q ^ 3)
    have he : M + r * L = U * (1 - a * q) := by
      unfold L M U at *
      linear_combination q * ha
    have he' : M ^ 2 - s * L * M + d * L ^ 2 = V * (1 - Q.1 * q + Q.2 * q ^ 2) := by
      unfold L M V at *
      linear_combination q * hq₁ - q ^ 2 * hq₂
    rw [he, he']
    ring

/-- The common scale remains strictly positive on the true residual branch. -/
theorem directPhysical_product_scale_pos {h r s d : ℝ}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) :
    0 < directPhysicalProductScale h r s d :=
  mul_pos (by have hh := hr.trans hrh; positivity) (directResidual_early_den_pos hd hds h)

/-- The exact endpoint reading determines the same residual function
from the product of the original three roots. -/
theorem directPhysical_endpoint_reading {h r s d : ℝ}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d)
    (hprod : r * d < h ^ 3) :
    let R := directPhysicalSymmetric h r s d
    R.2.2 < 0 ∧ 0 < directResidualJ R.2.1 R.2.2 (directPhysicalEndpoint h) ∧
      0 < directResidualG R.1 R.2.1 R.2.2 (directPhysicalEndpoint h) := by
  let R := directPhysicalSymmetric h r s d
  let K := directPhysicalProductScale h r s d
  let q := h⁻¹
  let U := directResidualU R.1 R.2.1 R.2.2 q
  let V := directResidualV R.1 R.2.1 R.2.2 q
  have hh := hr.trans hrh
  have hq : 0 < q := inv_pos.mpr hh
  have hK := directPhysical_product_scale_pos hr hrh hd hds
  have habs := (directPhysicalRoot_bounds hr hrh).1
  have hQ := (directPhysicalPair_discriminant hh hd hds).1
  have hR₃ : R.2.2 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos habs) hQ
  have ⟨hU, hV⟩ := directPhysical_product_identity hr hrh hd hds q
  have hqH : 1 - h * q = 0 := by simp only [q, mul_inv_cancel₀ hh.ne', sub_self]
  rw [hqH] at hU hV
  have hU' : (q + h) ^ 3 = K * U := by linear_combination hU
  have hV' : r * d * (q + h) ^ 3 = K * V := by linear_combination hV
  have he : r * d * U = V := by
    apply mul_left_cancel₀ hK.ne'
    linear_combination hV' - (r * d) * hU'
  obtain ⟨hu, hv⟩ := directPhysical_products_pos hr hrh hd hds hq (le_refl q)
  have hJ := directResidualJ_pos_of_products hq hu hv
  have hG := directResidual_endpointG_pos hh (mul_pos hr hd) hprod hu hv he
  change R.2.2 < 0 ∧ 0 < directResidualJ R.2.1 R.2.2 (directPhysicalEndpoint h) ∧
    0 < directResidualG R.1 R.2.1 R.2.2 (directPhysicalEndpoint h)
  exact ⟨hR₃, by simpa only [q, inv_inv, directPhysicalEndpoint] using hJ, hG⟩

end SPR.N7
