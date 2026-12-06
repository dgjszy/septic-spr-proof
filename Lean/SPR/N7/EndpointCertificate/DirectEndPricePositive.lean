import SPR.N7.EndpointCertificate.DirectEndPricePacked
import SPR.N7.EndpointCertificate.DyadicPackedLeaf

/-!
# The actual direct price is positive on its full parameter domain

On the unit cube the exact comparison subtracts the second
coordinate from the scaled price. Its nonnegative controls
give a strict lower bound at every positive second coordinate.
-/

namespace SPR.N7.EndpointCertificate

private def directEndPriceMargin : PowerBasis := PowerBasis.monomial (0, 1, 0) - directEndCubePower

private def directEndPriceDegree : Index := (12, 20, 10)

private def directEndPriceCircuit : IntegralPowerCircuit :=
  dyadicHomogeneous DyadicCube.unit directEndPriceDegree directEndPriceMargin.trim.terms

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- The closed bit mask checks all ordinary integer controls after homogeneous substitution.
private theorem directEndPriceMask :
    directEndPriceCircuit.signCheck 160 (powerCode directEndPriceDegree + 1) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
/-- The direct terminal price has the required strict sign on the whole domain. -/
theorem directEndPrice_pos {c k H : ℝ} (hc : c ∈ Set.Icc 0 (13 / 15))
    (hk₀ : 0 < k) (hk₁ : k ≤ 1) (hH : H ∈ Set.Icc 0 1) :
    0 < directEndPrice (fun z : ℤ ↦ (z : ℝ)) c k H := by
  let D := DyadicCube.unit
  let deg := directEndPriceDegree
  let p := directEndPriceMargin
  let x := 15 * c / 13
  have hx : x ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) hc.1) (by norm_num), ?_⟩
    apply (div_le_one (by norm_num : (0 : ℝ) < 13)).mpr
    linarith only [hc.2]
  have hc' : 13 * x / 15 = c := by unfold x; ring
  have hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true := by decide +kernel
  have hZ : integerPowerBasis p = true := by decide +kernel
  have hmass : (dyadicHomogeneous D deg p.trim.terms).budget +
      ((2 ^ (160 - 1) - 1 : ℕ) : ℤ) < powerSignBase 160 := by decide +kernel
  have hctrl := dyadicPacked_nonpos D p hp hZ (by decide : deg.1 < 64 ∧ deg.2.1 < 64)
    (by decide : (1 : ℕ) < 2 ^ 160) hmass directEndPriceMask
  have hneg := affineCubeControl_nonpos D.affine p hp
    (fun i hi j hj k hk ↦ D.checkedNonpos deg p hp hZ
      (fun a b c ↦ hctrl a (Nat.lt_succ_iff.mp a.isLt) b (Nat.lt_succ_iff.mp b.isLt)
        c (Nat.lt_succ_iff.mp c.isLt)) ⟨i, Nat.lt_succ_iff.mpr hi⟩
          ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨k, Nat.lt_succ_iff.mpr hk⟩) hx ⟨hk₀.le, hk₁⟩ hH
  change p.eval (D.affine.point (x,k,H)).1 (D.affine.point (x,k,H)).2.1
    (D.affine.point (x,k,H)).2.2 ≤ 0 at hneg
  rw [show D = DyadicCube.unit from rfl, DyadicCube.unit_affine, AffineCube.unit_point] at hneg
  have he : (PowerBasis.monomial (0, 1, 0)).eval x k H = k := by
    simp [PowerBasis.monomial, PowerBasis.eval, PowerBasis.power, weighted]
  simp only [p, directEndPriceMargin, PowerBasis.eval_sub, he, directEndCubePower_eval, hc'] at hneg
  exact pos_of_mul_pos_right (hk₀.trans_le (sub_nonpos.mp hneg)) (by positivity)

end SPR.N7.EndpointCertificate
