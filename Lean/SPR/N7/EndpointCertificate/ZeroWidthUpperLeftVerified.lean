import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftData
import SPR.N7.EndpointCertificate.ZeroWidthPackedChart
import SPR.N7.EndpointCertificate.DyadicFaceSamples

/-!
# The upper-left affine comparison in the zero-width chart

The measured comparison has exactly the same ordinary coefficients
after the two physical half-affine substitutions. All relevant closed
relative-face midpoints are strictly negative.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

private def upperLeftOriginal : IntegralPowerCircuit :=
  zeroWidthPackedChart .upperLeft (18, 12, 2) zeroPriceCubeJ.terms

private def upperLeftFixed : IntegralPowerCircuit :=
  ofPowerBasis upperLeftAffineComparison

private def upperLeftBase : ℤ := 2 ^ 96

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- These are the two exact structural degree and mass bounds.
private theorem upperLeft_bounds :
    upperLeftOriginal.budget + upperLeftFixed.budget < upperLeftBase ∧
    (upperLeftOriginal.degree.1 < 64 ∧ upperLeftOriginal.degree.2.1 < 64) ∧
    (upperLeftFixed.degree.1 < 64 ∧ upperLeftFixed.degree.2.1 < 64) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 5000 in
-- The mixed-radix encoding checks equality of the original integer circuits.
private theorem upperLeft_exact :
    let B := upperLeftBase
    upperLeftOriginal.test id B (B ^ 64) (B ^ 4096) =
      upperLeftFixed.test id B (B ^ 64) (B ^ 4096) := by
  dsimp only
  decide +kernel

set_option maxRecDepth 20000 in
/-- The original chart evaluation has the exact same checked polynomial. -/
theorem upperLeftAffineComparison_eval (x y z : ℝ) :
    upperLeftAffineComparison.eval x y z =
      (2 : ℝ) ^ 30 * zeroPriceCubeJ.eval
        (ZeroPriceChart.upperLeft.first x y) (ZeroPriceChart.upperLeft.second x y) z := by
  obtain ⟨hB, hP, hQ⟩ := upperLeft_bounds
  have H := test_eq_of_base (by decide : 0 < upperLeftBase) hB hP hQ upperLeft_exact x y z
  change upperLeftOriginal.realValue x y z = upperLeftFixed.realValue x y z at H
  have hs₁ : ∀ a ∈ zeroPriceCubeJ.terms, a.index.1 ≤ 18 ∧ a.index.2.1 ≤ 12 := by decide +kernel
  have hs₂ : ∀ a ∈ zeroPriceCubeJ.terms, a.coeff.den = 1 := by decide +kernel
  have hs₃ : ∀ a ∈ upperLeftAffineComparison.terms, a.coeff.den = 1 := by decide +kernel
  rw [upperLeftOriginal, zeroWidthPackedChart_value _ _ _ hs₁ hs₂,
    upperLeftFixed, realValue_ofPowerBasis _ hs₃] at H
  exact H.symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- There are four relevant midpoints of the actual upper-left chart.
/-- The same comparison is strictly negative at each tested relative face. -/
theorem upperLeft_midpoints (f : CubeFace) (hf : ZeroPriceChart.upperLeft.openFaces f = true) :
    dyadicSampleValue DyadicCube.unit (18, 12, 2) f upperLeftAffineComparison.trim.terms < 0 := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;>
    simp [ZeroPriceChart.openFaces] at hf <;> decide +kernel

end SPR.N7.EndpointCertificate
