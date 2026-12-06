import SPR.N7.EndpointCertificate.ZeroEndPackedPrice
import SPR.N7.EndpointCertificate.DyadicPackedLeaf

/-!
# Strict positivity of the terminal price on the whole closed cube

The checked comparison subtracts one after the exact integer scaling.
Its weak Bernstein sign thus supplies a strict positive margin, even
at the closed parameter boundaries.
-/

namespace SPR.N7.EndpointCertificate

/-- The weak comparison that gives a positive integer margin. -/
def zeroEndPriceMargin : PowerBasis := 1 - zeroEndCubePricePower

/-- Checked degrees of the same integer margin polynomial. -/
def zeroEndPricePackedDegree : Index := (11, 29, 8)

private def zeroEndPriceMarginCircuit : IntegralPowerCircuit :=
  dyadicHomogeneous DyadicCube.unit zeroEndPricePackedDegree zeroEndPriceMargin.trim.terms

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- A closed integer bit mask certifies the comparison on the whole cube.
/-- The packed weak sign of one minus the integer terminal price. -/
theorem zeroEndPriceMargin_mask :
    zeroEndPriceMarginCircuit.signCheck 250 (powerCode zeroEndPricePackedDegree + 1) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
/-- The final price has its exact strict sign on the original closed parameter domain. -/
theorem zeroEndPricePolynomial_pos {c k ℓ : ℝ} (hk : k ∈ Set.Icc 0 (5 / 6))
    (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7)) :
    0 < (zeroEndPolynomials (fun q : ℚ ↦ (q : ℝ)) c k ℓ).2 := by
  let D := DyadicCube.unit
  let deg := zeroEndPricePackedDegree
  let p := zeroEndPriceMargin
  have hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true := by decide +kernel
  have hZ : integerPowerBasis p = true := by decide +kernel
  have hmass : (dyadicHomogeneous D deg p.trim.terms).budget +
      ((2 ^ (250 - 1) - 1 : ℕ) : ℤ) < powerSignBase 250 := by decide +kernel
  have hctrl := dyadicPacked_nonpos D p hp hZ (by decide : deg.1 < 64 ∧ deg.2.1 < 64)
    (by decide : (1 : ℕ) < 2 ^ 250) hmass zeroEndPriceMargin_mask
  obtain ⟨u,hu,v,hv,w,hw,hK,hC,hL⟩ := zeroEnd_parameters_on_cube hk hc hℓ
  have hneg := affineCubeControl_nonpos D.affine p hp
    (fun i hi j hj k hk ↦ D.checkedNonpos deg p hp hZ
      (fun a b c ↦ hctrl a (Nat.lt_succ_iff.mp a.isLt) b (Nat.lt_succ_iff.mp b.isLt)
        c (Nat.lt_succ_iff.mp c.isLt)) ⟨i, Nat.lt_succ_iff.mpr hi⟩
          ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨k, Nat.lt_succ_iff.mpr hk⟩) hu hv hw
  change p.eval (D.affine.point (u,v,w)).1 (D.affine.point (u,v,w)).2.1
    (D.affine.point (u,v,w)).2.2 ≤ 0 at hneg
  rw [show D = DyadicCube.unit from rfl, DyadicCube.unit_affine, AffineCube.unit_point] at hneg
  have he := zeroEndCubePrice_eval u v w
  simp only [p, zeroEndPriceMargin, PowerBasis.eval_sub,
    PowerBasis.eval_nat 1 u v w, Nat.cast_one, he] at hneg
  simp only [zeroEndCubePolynomials, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hneg
  rw [← hK, ← hL, show (1 / 2 : ℝ) * k = k / 2 by ring, ← hC] at hneg
  have hscale : (0 : ℝ) < zeroEndCubePriceScale := by norm_num [zeroEndCubePriceScale]
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (sub_nonpos.mp hneg)) hscale.le

end SPR.N7.EndpointCertificate
