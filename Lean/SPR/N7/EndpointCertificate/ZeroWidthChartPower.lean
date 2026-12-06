import SPR.N7.EndpointCertificate.BernsteinChartInterpretation
import SPR.N7.EndpointCertificate.ZeroWidthChartCertificateData

/-!
# Ordinary polynomials on the exact seven small price charts

Two half-affine integer transforms and the fixed triangular
reindexing implement the same maps used by the geometric
cover. Removing the initial power of the first coordinate
does not change a sign on the physical open chart.
-/

namespace SPR.N7.EndpointCertificate

/-- Both half-affine coordinates and the optional triangular map. -/
structure ZeroWidthChartMap where
  xOffset : ℤ
  xSign : ℤ
  yOffset : ℤ
  ySign : ℤ
  triangle : Option Bool

/-- Each chart uses the same physical maps as the closed domain cover. -/
def zeroWidthChartMap : ZeroPriceChart → ZeroWidthChartMap
  | .lowerLeftFirst => ⟨0, 1, 0, 1, some false⟩
  | .lowerLeftSecond => ⟨0, 1, 0, 1, some true⟩
  | .upperLeft => ⟨0, 1, 1, 1, none⟩
  | .lowerRightFirst => ⟨2, -1, 1, -1, some false⟩
  | .lowerRightSecond => ⟨2, -1, 1, -1, some true⟩
  | .upperRightFirst => ⟨2, -1, 1, 1, some false⟩
  | .upperRightSecond => ⟨2, -1, 1, 1, some true⟩

/-- Apply the two exact half-affine power transformations. -/
def zeroWidthRectPower (C : ZeroPriceChart) (deg : Index) (p : PowerBasis) : PowerBasis :=
  let R := zeroWidthChartMap C
  ⟨integerTensorTerms deg (affineHalfSecond deg.2.1 R.yOffset R.ySign
    (affineHalfFirst deg.1 R.xOffset R.xSign (sparseTensor deg p)))⟩

/-- Apply the triangular change when the chart has one. -/
def zeroWidthRawChartPower (C : ZeroPriceChart) (deg : Index) (p : PowerBasis) : PowerBasis :=
  let q := zeroWidthRectPower C deg p
  match (zeroWidthChartMap C).triangle with
  | none => q.trim
  | some b => (PowerBasis.mk (q.terms.map (chartTriangle b))).trim

/-- The raw chart power is the same physical function after the known
positive integer factor from both half-affine substitutions. -/
theorem zeroWidthRawChartPower_eval (C : ZeroPriceChart) {deg : Index} {p : PowerBasis}
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    (x y z : ℝ) :
    (zeroWidthRawChartPower C deg p).eval x y z =
      2 ^ (deg.1 + deg.2.1) * p.eval (C.first x y) (C.second x y) z := by
  have he (u v : ℝ) : (zeroWidthRectPower C deg p).eval u v z =
      2 ^ (deg.1 + deg.2.1) *
        p.eval (((zeroWidthChartMap C).xOffset + (zeroWidthChartMap C).xSign * u) / 2)
          (((zeroWidthChartMap C).yOffset + (zeroWidthChartMap C).ySign * v) / 2) z := by
    unfold zeroWidthRectPower
    rw [integerTensorTerms_eval, affineHalfSecond_eval, affineHalfFirst_eval,
      sparseTensor_eval hd hZ, pow_add]
    ring
  cases C <;> simp [zeroWidthRawChartPower, zeroWidthChartMap, chartTriangle_eval, he,
    ZeroPriceChart.first, ZeroPriceChart.second, sub_eq_add_neg, mul_comm x y]

/-- Remove the exact chart power of the first coordinate. -/
def zeroWidthChartPower (C : ZeroPriceChart) (deg : Index) (p : PowerBasis) (m : ℕ) : PowerBasis :=
  shiftFirstDown m (zeroWidthRawChartPower C deg p)

/-- The removed power is strictly positive at an actual point of the
open amplitude domain, leaving the tested ordinary comparison sign. -/
theorem zeroWidthChartPower_nonneg {C : ZeroPriceChart} {deg : Index} {p : PowerBasis}
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    {m : ℕ} (hm : ∀ a ∈ (zeroWidthRawChartPower C deg p).terms, m ≤ a.index.1)
    {x y z : ℝ} (hx : 0 < x) (hn : 0 ≤ p.eval (C.first x y) (C.second x y) z) :
    0 ≤ (zeroWidthChartPower C deg p m).eval x y z := by
  have he := shiftFirstDown_eval m (zeroWidthRawChartPower C deg p) hm x y z
  rw [zeroWidthRawChartPower_eval C hd hZ] at he
  have h := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (deg.1 + deg.2.1)) hn
  rw [← he] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hx m)

end SPR.N7.EndpointCertificate
