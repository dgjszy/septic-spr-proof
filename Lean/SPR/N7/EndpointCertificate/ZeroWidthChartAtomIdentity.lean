import SPR.N7.EndpointCertificate.ZeroWidthPackedChart

/-!
# Checked ordinary representatives for the actual chart comparisons

Each representative verifies its identity with the original price,
including the positive affine scale and the exact removed
initial power of the first local coordinate.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- Original and shifted chart expressions for the same comparison. -/
def ZeroWidthComparison.rawCircuit (q : ZeroWidthComparison) (C : ZeroPriceChart) :
    IntegralPowerCircuit :=
  zeroWidthPackedChart C q.degree q.power.terms

/-- Restore the exact removed radial power to the ordinary data. -/
def ZeroWidthComparison.shiftedCircuit (q : ZeroWidthComparison) (C : ZeroPriceChart)
    (p : PowerBasis) : IntegralPowerCircuit :=
  coordinate .first ^ q.removed C * ofPowerBasis p

/-- The exact original and shifted comparison equality on the real chart. -/
def ZeroWidthComparison.represented (q : ZeroWidthComparison) (C : ZeroPriceChart)
    (p : PowerBasis) : Prop :=
  ∀ x y z : ℝ, x ^ q.removed C * p.eval x y z =
    (2 : ℝ) ^ (q.degree.1 + q.degree.2.1) * q.power.eval (C.first x y) (C.second x y) z

/-- A single exact integer circuit identity verifies one chart representative. -/
theorem ZeroWidthComparison.represented_of_packed {q : ZeroWidthComparison} {C : ZeroPriceChart}
    {p : PowerBasis} {B : ℤ} (hB : 0 < B)
    (hdeg : ∀ a ∈ q.power.terms, a.index.1 ≤ q.degree.1 ∧ a.index.2.1 ≤ q.degree.2.1)
    (hQ : ∀ a ∈ q.power.terms, a.coeff.den = 1) (hP : ∀ a ∈ p.terms, a.coeff.den = 1)
    (hb : (q.rawCircuit C).budget + (q.shiftedCircuit C p).budget < B)
    (hl : (q.rawCircuit C).degree.1 < 64 ∧ (q.rawCircuit C).degree.2.1 < 64)
    (hr : (q.shiftedCircuit C p).degree.1 < 64 ∧ (q.shiftedCircuit C p).degree.2.1 < 64)
    (he : (q.rawCircuit C).test id B (B ^ 64) (B ^ 4096) =
      (q.shiftedCircuit C p).test id B (B ^ 64) (B ^ 4096)) : q.represented C p := by
  intro x y z
  have h := test_eq_of_base hB hb hl hr he x y z
  change (q.rawCircuit C).realValue x y z = (q.shiftedCircuit C p).realValue x y z at h
  rw [ZeroWidthComparison.rawCircuit, zeroWidthPackedChart_value _ _ _ hdeg hQ,
    ZeroWidthComparison.shiftedCircuit, realValue_mul, realValue_pow, realValue_coordinate_first,
    realValue_ofPowerBasis _ hP] at h
  exact h.symm

/-- At the physical local point the checked polynomial has exactly the
sign of the same original comparison. -/
theorem ZeroWidthComparison.represented_nonneg {q : ZeroWidthComparison} {C : ZeroPriceChart}
    {p : PowerBasis} (h : q.represented C p) {x y z : ℝ} (hx : 0 < x)
    (hQ : 0 ≤ q.power.eval (C.first x y) (C.second x y) z) : 0 ≤ p.eval x y z := by
  have he := h x y z
  have hpos : 0 ≤ (2 : ℝ) ^ (q.degree.1 + q.degree.2.1) :=
    pow_nonneg (by norm_num) _
  have hScale := mul_nonneg hpos hQ
  rw [← he] at hScale
  exact nonneg_of_mul_nonneg_right hScale (pow_pos hx _)

end SPR.N7.EndpointCertificate
