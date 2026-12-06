import SPR.N7.EndpointCertificate.ZeroWidthCubeSubstitution
import SPR.N7.EndpointCertificate.IntegerPowerReadouts
import SPR.N7.EndpointCertificate.ZeroPriceSignDataB
import SPR.N7.EndpointCertificate.ZeroPriceCubeDataB

/-!
# The exact cleared half-distance comparison

The compact circuit uses the original common powers of the
two positive denominators. A single exact integer equality
matches this circuit to the fixed three-variable polynomial.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- The integral circuit for the common clearing of an ordinary term. -/
def packedClearTerm (A Dn Dd Mn Md : IntegralPowerCircuit) (d m : ℕ) (a : Term) :
    IntegralPowerCircuit :=
  constant a.coeff.num * A ^ a.index.1 * Dn ^ a.index.2.1 *
    Dd ^ (d - a.index.2.1) * Mn ^ a.index.2.2 * Md ^ (m - a.index.2.2)

/-- A finite sum of the exact term circuits, without intermediate expansion. -/
def packedClear (A Dn Dd Mn Md : IntegralPowerCircuit) (d m : ℕ) :
    List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p => packedClearTerm A Dn Dd Mn Md d m a + packedClear A Dn Dd Mn Md d m p

/-- The clearing circuit has precisely the same real value as the
original rational-denominator clearing. -/
theorem packedClear_realValue {A Dn Dd Mn Md : IntegralPowerCircuit}
    {P : PowerBasis} {D M : PowerFraction} (d m : ℕ) (p : List Term) (x y z : ℝ)
    (hA : A.realValue x y z = P.eval x y z)
    (hDn : Dn.realValue x y z = D.numerator.eval x y z)
    (hDd : Dd.realValue x y z = D.denominator.eval x y z)
    (hMn : Mn.realValue x y z = M.numerator.eval x y z)
    (hMd : Md.realValue x y z = M.denominator.eval x y z)
    (hi : ∀ a ∈ p, a.coeff.den = 1) :
    (packedClear A Dn Dd Mn Md d m p).realValue x y z =
      (clearPower P D M d m p).eval x y z := by
  induction p with
  | nil => simp [packedClear, clearPower]
  | cons a p ih =>
    have ha : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hi a List.mem_cons_self)
    simp only [packedClear, packedClearTerm, clearPower, clearPowerTerm,
      realValue_add, realValue_mul, realValue_pow, realValue_constant,
      hA, hDn, hDd, hMn, hMd, ha, PowerBasis.eval_add, PowerBasis.eval_mul,
      PowerBasis.eval_pow, PowerBasis.eval_constant]
    rw [ih (fun e he ↦ hi e (List.mem_cons_of_mem _ he))]

private def packedDNum : IntegralPowerCircuit := constant 1 + coordinate .first

private def packedDDen : IntegralPowerCircuit :=
  let X := coordinate .first
  let Y := coordinate .second
  (constant 1 - Y) * (constant 1 + X + (constant 1 - X) * Y)

private def packedMNum : IntegralPowerCircuit :=
  let X := coordinate .first
  coordinate .third * (constant 1 - X) ^ (2 : ℕ) * (constant 1 + X) * packedDDen

private def packedMDen : IntegralPowerCircuit :=
  let X := coordinate .first
  let Y := coordinate .second
  (constant 2 * X + (constant 1 - X) * Y) ^ (2 : ℕ)

/-- The exact term circuit uses the same four rational coordinate polynomials. -/
def zeroPricePackedLeft : IntegralPowerCircuit :=
  packedClear (coordinate .first ^ (2 : ℕ))
    packedDNum packedDDen packedMNum packedMDen 8 4 zeroPriceSignB.terms

/-- The fixed cube comparison multiplied by the removed factor. -/
def zeroPricePackedRight : IntegralPowerCircuit :=
  (constant 1 + coordinate .first) ^ (6 : ℕ) * ofPowerBasis zeroPriceCubeB

/-- The common integer base comfortably exceeds the two exact budgets. -/
def zeroPricePackedBase : ℤ := 2 ^ 100

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Fixed degree and absolute coefficient bounds for the packed test. -/
theorem zeroPricePacked_bounds :
    zeroPricePackedLeft.budget + zeroPricePackedRight.budget < zeroPricePackedBase ∧
    (zeroPricePackedLeft.degree.1 < 64 ∧ zeroPricePackedLeft.degree.2.1 < 64) ∧
    (zeroPricePackedRight.degree.1 < 64 ∧ zeroPricePackedRight.degree.2.1 < 64) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
/-- The exact signed integer identity for all terms together. -/
theorem zeroPricePacked_equality :
    let B := zeroPricePackedBase
    zeroPricePackedLeft.test id B (B ^ 64) (B ^ 4096) =
      zeroPricePackedRight.test id B (B ^ 64) (B ^ 4096) := by
  dsimp only
  decide +kernel

set_option maxRecDepth 20000 in
/-- The ordinary cube polynomial is the exact cleared half-distance comparison. -/
theorem zeroPriceCubeB_value (x y z : ℝ) :
    (clearPower (priceCubeX ^ 2) priceCubeD priceCubeM 8 4 zeroPriceSignB.terms).eval x y z =
      (1 + x) ^ 6 * zeroPriceCubeB.eval x y z := by
  obtain ⟨hB, hleft, hright⟩ := zeroPricePacked_bounds
  have H := test_eq_of_base (by decide : 0 < zeroPricePackedBase) hB hleft hright
    zeroPricePacked_equality x y z
  change zeroPricePackedLeft.realValue x y z = zeroPricePackedRight.realValue x y z at H
  have hP (x y z : ℝ) : priceCubeX.eval x y z = x := by simp [priceCubeX, PowerBasis.power]
  have hY : priceCubeY.eval x y z = y := by simp [priceCubeY, PowerBasis.power]
  have hZ : priceCubeZ.eval x y z = z := by simp [priceCubeZ, PowerBasis.power]
  have h₁ : packedDNum.realValue x y z = priceCubeD.numerator.eval x y z := by
    simp [packedDNum, priceCubeD, hP, PowerBasis.eval_nat 1 x y z, PowerBasis.eval_nat 2 x y z]
  have h₂ : packedDDen.realValue x y z = priceCubeD.denominator.eval x y z := by
    simp [packedDDen, priceCubeD, hP, hY, PowerBasis.eval_nat 1 x y z, PowerBasis.eval_nat 2 x y z]
  have h₃ : packedMNum.realValue x y z = priceCubeM.numerator.eval x y z := by
    simp [packedMNum, priceCubeM, hP, hZ, h₂, PowerBasis.eval_nat 1 x y z, PowerBasis.eval_nat 2 x y z]
  have h₄ : packedMDen.realValue x y z = priceCubeM.denominator.eval x y z := by
    simp [packedMDen, priceCubeM, hP, hY, PowerBasis.eval_nat 1 x y z, PowerBasis.eval_nat 2 x y z]
  have h₅ : ∀ a ∈ zeroPriceSignB.terms, a.coeff.den = 1 := by decide +kernel
  have h₆ : ∀ a ∈ zeroPriceCubeB.terms, a.coeff.den = 1 := by decide +kernel
  rw [zeroPricePackedLeft, packedClear_realValue 8 4 _ x y z
    (by rw [realValue_pow, realValue_coordinate_first, PowerBasis.eval_pow, hP])
    h₁ h₂ h₃ h₄ h₅] at H
  simpa only [zeroPricePackedRight, realValue_mul, realValue_pow, realValue_add,
    realValue_constant, Int.cast_one, realValue_coordinate_first, realValue_ofPowerBasis _ h₆] using H

end SPR.N7.EndpointCertificate
