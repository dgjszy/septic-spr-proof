import SPR.N7.EndpointCertificate.ZeroWidthChartLeafSound
import SPR.N7.EndpointCertificate.DyadicPackedChecks

/-!
# Exact packed arithmetic for every selected zero-width leaf

Each leaf uses the exact sum with its original nonnegative weights.
The coefficient mask and the strictly negative midpoint checks
imply the previously proved weak and strict dense interfaces.
-/

namespace SPR.N7.EndpointCertificate

/-- The integer circuit for a pair of comparisons on its actual dyadic leaf. -/
def ZeroWidthWeights.leafCircuit (w : ZeroWidthWeights) (a b : PowerBasis)
    (D : DyadicCube) (deg : Index) : IntegralPowerCircuit :=
  dyadicHomogeneous D deg (w.combine a b).trim.terms

/-- A sufficiently wide digit for the exact absolute coefficient budget. -/
def IntegralPowerCircuit.certificateBits (p : IntegralPowerCircuit) : ℕ :=
  p.budget.natAbs.log2 + 3

/-- The fixed check on this exact choice of pair, chart and dyadic leaf. -/
structure ZeroWidthPackedLeafProof (C : ZeroPriceChart) (deg : Index) (a b : PowerBasis)
    (w : ZeroWidthWeights) (D : DyadicCube) : Prop where
  degrees : degreesFit (w.combine a b) deg.1 deg.2.1 deg.2.2 = true
  integer : integerPowerBasis (w.combine a b) = true
  radix : deg.1 < 64 ∧ deg.2.1 < 64
  base : 1 < (2 : ℕ) ^ (w.leafCircuit a b D deg).certificateBits
  budget : (w.leafCircuit a b D deg).budget +
      ((2 ^ ((w.leafCircuit a b D deg).certificateBits - 1) - 1 : ℕ) : ℤ) <
        powerSignBase (w.leafCircuit a b D deg).certificateBits
  mask : (w.leafCircuit a b D deg).signCheck
      (w.leafCircuit a b D deg).certificateBits (powerCode deg + 1) = true
  samples : ∀ f, C.openFaces (D.liftFace f) = true →
    dyadicSampleValue D deg f (w.combine a b).trim.terms < 0

/-- The packed computation discharges the same leaf test at the
actual dyadic subcube and every relevant relative face. -/
theorem ZeroWidthPackedLeafProof.toChecked {C : ZeroPriceChart} {deg : Index} {a b : PowerBasis}
    {w : ZeroWidthWeights} {D : DyadicCube} (h : ZeroWidthPackedLeafProof C deg a b w D) :
    zeroWidthLeafChecked C deg a b w D := by
  exact ⟨h.degrees, h.integer,
    dyadicDense_nonpos_of_controls h.degrees
      (dyadicPacked_nonpos D (w.combine a b) h.degrees h.integer h.radix h.base h.budget h.mask),
    dyadicDense_strict_of_samples h.degrees h.integer h.samples⟩

end SPR.N7.EndpointCertificate
