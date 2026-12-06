import SPR.N7.EndpointCertificate.ZeroWidthChartPower
import SPR.N7.EndpointCertificate.ZeroWidthChartLeafSound
import SPR.N7.EndpointCertificate.ZeroWidthCubeSignLCheck
import SPR.N7.EndpointCertificate.ZeroWidthCubeSignJCheck
import SPR.N7.EndpointCertificate.ZeroPriceCubeDataB

/-!
# The two exact alternative tests on all seven zero-width charts

The determinant is common to both alternatives. The other test is
either the affine constant or the negative of the half-distance test.
The integer chart transformations preserve both weak signs.
-/

namespace SPR.N7.EndpointCertificate

/-- The three ordinary polynomials after the positive cube denominators
have been removed. -/
inductive ZeroWidthComparison
  | determinant | affineConstant | halfDistance

/-- The source comparison on the open amplitude cube. -/
def ZeroWidthComparison.power : ZeroWidthComparison → PowerBasis
  | .determinant => zeroPriceCubeL
  | .affineConstant => zeroPriceCubeJ
  | .halfDistance => -zeroPriceCubeB

/-- Ordinary degrees before the two affine coordinate substitutions. -/
def ZeroWidthComparison.degree : ZeroWidthComparison → Index
  | .determinant => (21, 14, 3)
  | .affineConstant => (18, 12, 2)
  | .halfDistance => (34, 24, 4)

/-- The exact powers removed from the first local coordinate on each chart. -/
def ZeroWidthComparison.removed (q : ZeroWidthComparison) : ZeroPriceChart → ℕ
  | .lowerLeftFirst | .lowerLeftSecond =>
    match q with
    | .determinant => 8
    | .affineConstant => 6
    | .halfDistance => 12
  | .upperLeft => 0
  | _ =>
    match q with
    | .determinant | .halfDistance => 1
    | .affineConstant => 0

/-- This comparison is paired with the determinant for a given alternative. -/
def ZeroWidthPair.other : ZeroWidthPair → ZeroWidthComparison
  | .affineConstant => .affineConstant
  | .halfDistance => .halfDistance

/-- The genuine open domain excludes a zero first local coordinate. -/
theorem zeroPriceChart_firstLocal_pos (C : ZeroPriceChart) {x y : ℝ}
    (hx : 0 ≤ x) (hphys : C.first x y ∈ Set.Ioo 0 1) : 0 < x := by
  apply hx.lt_of_ne
  intro h
  have he : x = 0 := h.symm
  cases C <;>
    simp [ZeroPriceChart.first, he, Set.mem_Ioo] at hphys

/-- Source degrees and integrality are two closed exact obligations. -/
def ZeroWidthComparison.sourceChecked (q : ZeroWidthComparison) : Prop :=
  degreesFit q.power q.degree.1 q.degree.2.1 q.degree.2.2 = true ∧
    integerPowerBasis q.power = true

/-- The ordinary shifted polynomial in this physical chart. -/
def ZeroWidthComparison.onChart (q : ZeroWidthComparison) (C : ZeroPriceChart) : PowerBasis :=
  zeroWidthChartPower C q.degree q.power (q.removed C)

/-- The vanished preceding powers are a fixed exact check on the raw data. -/
def ZeroWidthComparison.rawChecked (q : ZeroWidthComparison) (C : ZeroPriceChart) : Bool :=
  (zeroWidthRawChartPower C q.degree q.power).terms.all fun a ↦ decide (q.removed C ≤ a.index.1)

/-- The same physical pair of signs is incompatible with a verified exact cover. -/
theorem zeroWidth_chart_pair_exclusion {C : ZeroPriceChart} {o : ZeroWidthPair}
    (ha : ZeroWidthComparison.determinant.sourceChecked)
    (hb : o.other.sourceChecked)
    (hCa : ZeroWidthComparison.determinant.rawChecked C = true)
    (hCb : o.other.rawChecked C = true)
    (hT : (zeroWidthChartTree o C).OnLeaves (zeroWidthLeafChecked C (zeroWidthChartDegree C)
      (ZeroWidthComparison.determinant.onChart C) (o.other.onChart C)) DyadicCube.unit)
    {p : CubePoint} (hp : InCube p)
    (hphys : C.first p.1 p.2.1 ∈ Set.Ioo 0 1 ∧ C.second p.1 p.2.1 ∈ Set.Ioo 0 1 ∧
      p.2.2 ∈ Set.Ioo 0 1)
    (hpa : 0 ≤ zeroPriceCubeL.eval (C.first p.1 p.2.1) (C.second p.1 p.2.1) p.2.2)
    (hpb : 0 ≤ o.other.power.eval (C.first p.1 p.2.1) (C.second p.1 p.2.1) p.2.2) : False := by
  have hx := zeroPriceChart_firstLocal_pos C (hp .first).1 hphys.1
  have h₁ (a : Term) (hm : a ∈ (zeroWidthRawChartPower C
      ZeroWidthComparison.determinant.degree ZeroWidthComparison.determinant.power).terms) :
      ZeroWidthComparison.determinant.removed C ≤ a.index.1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hCa) a hm)
  have h₂ (a : Term) (hm : a ∈ (zeroWidthRawChartPower C o.other.degree o.other.power).terms) :
      o.other.removed C ≤ a.index.1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hCb) a hm)
  exact zeroWidth_chart_pair_impossible hT hp hphys
    (zeroWidthChartPower_nonneg ha.1 ha.2 h₁ hx hpa)
    (zeroWidthChartPower_nonneg hb.1 hb.2 h₂ hx hpb)

end SPR.N7.EndpointCertificate
