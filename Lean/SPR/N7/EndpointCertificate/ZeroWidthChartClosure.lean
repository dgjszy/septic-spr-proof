import SPR.N7.EndpointCertificate.ZeroWidthChartPriceData
import SPR.N7.EndpointCertificate.ZeroWidthCubeSignBVerified
import SPR.N7.ZeroWidthFacePriceBridge

/-!
# From the genuine constant-width face to the finite sign checks

The same three strict prices give a point in the open amplitude cube.
The original determinant sign and one of the two alternatives are
transported to one closed chart. This uses its exact dyadic leaf.
-/

namespace SPR.N7.EndpointCertificate

/-- Each alternative retains its own chart polynomial and its own width. -/
def ZeroWidthPair.chartChecked (o : ZeroWidthPair) (C : ZeroPriceChart) : Prop :=
  ZeroWidthComparison.determinant.rawChecked C = true ∧
    o.other.rawChecked C = true ∧
    (zeroWidthChartTree o C).OnLeaves (zeroWidthLeafChecked C (zeroWidthChartDegree C)
      (ZeroWidthComparison.determinant.onChart C) (o.other.onChart C)) DyadicCube.unit

/-- A point with the determinant and one of the other price signs
violates the exact local check of its actual open chart. -/
theorem zeroWidth_cube_signs_impossible
    (hsource : ∀ q : ZeroWidthComparison, q.sourceChecked)
    (hcharts : ∀ (o : ZeroWidthPair) (C : ZeroPriceChart), o.chartChecked C) {x y z : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hL : 0 ≤ zeroPriceCubeL.eval x y z)
    (hrest : 0 ≤ zeroPriceCubeJ.eval x y z ∨ zeroPriceCubeB.eval x y z ≤ 0) : False := by
  obtain ⟨C, r, s, hr, hs, he₁, he₂⟩ := zeroWidth_chart_cover hx hy
  let p : CubePoint := (r, s, z)
  have hp : InCube p := by
    intro a
    cases a
    · exact ⟨hr.1.le, hr.2⟩
    · exact hs
    · exact ⟨hz.1.le, hz.2.le⟩
  have hphys : C.first r s ∈ Set.Ioo 0 1 ∧ C.second r s ∈ Set.Ioo 0 1 ∧ z ∈ Set.Ioo 0 1 :=
    ⟨he₁ ▸ hx, he₂ ▸ hy, hz⟩
  rw [he₁, he₂] at hL hrest
  rcases hrest with hj | hb
  · have h := hcharts .affineConstant C
    exact zeroWidth_chart_pair_exclusion (hsource _) (hsource _) h.1 h.2.1 h.2.2 hp hphys hL hj
  · have h := hcharts .halfDistance C
    have hpB : 0 ≤ ZeroWidthPair.halfDistance.other.power.eval (C.first r s) (C.second r s) z := by
      change 0 ≤ (-zeroPriceCubeB).eval _ _ _
      rw [PowerBasis.eval_neg]
      exact neg_nonneg.mpr hb
    exact zeroWidth_chart_pair_exclusion (hsource _) (hsource _) h.1 h.2.1 h.2.2 hp hphys hL hpB

/-- The actual zero-constant face is empty once both exact finite chart
certificates and their coefficient bounds have been checked. -/
theorem zeroWidth_face_exclusion_of_chart_checks
    (hsource : ∀ q : ZeroWidthComparison, q.sourceChecked)
    (hcharts : ∀ (o : ZeroWidthPair) (C : ZeroPriceChart), o.chartChecked C)
    (F : SquarePriceFaceChart) (hzero : F.U.coeff 0 = 0) : False := by
  obtain ⟨R, hmax, hL, hrest⟩ := F.zero_constant_signs hzero
  obtain ⟨x, y, z, hx, hy, hz, ha, hd, hm⟩ :=
    zeroWidth_price_cube R.a_pos R.a_lt_one R.one_lt_d R.m_pos hmax
  rw [ha, hd, hm] at hL hrest
  have hdl (a : Term) (h : a ∈ zeroPriceSignL.terms) : a.index.2.1 ≤ 4 := by
    have hc : ∀ a ∈ zeroPriceSignL.terms, a.index.2.1 ≤ 4 := by decide
    exact hc a h
  have hml (a : Term) (h : a ∈ zeroPriceSignL.terms) : a.index.2.2 ≤ 3 := by
    have hc : ∀ a ∈ zeroPriceSignL.terms, a.index.2.2 ≤ 3 := by decide
    exact hc a h
  have hdj (a : Term) (h : a ∈ zeroPriceSignJ.terms) : a.index.2.1 ≤ 4 := by
    have hc : ∀ a ∈ zeroPriceSignJ.terms, a.index.2.1 ≤ 4 := by decide
    exact hc a h
  have hmj (a : Term) (h : a ∈ zeroPriceSignJ.terms) : a.index.2.2 ≤ 2 := by
    have hc : ∀ a ∈ zeroPriceSignJ.terms, a.index.2.2 ≤ 2 := by decide
    exact hc a h
  have hLpos := (priceCube_sign_equiv hdl hml zeroPriceCubeL_exact hx hy).mpr
    (by simpa only [zeroPriceSignL_eval] using hL)
  apply zeroWidth_cube_signs_impossible hsource hcharts hx hy hz hLpos
  rcases hrest with hJ | hB
  · exact Or.inl ((priceCube_sign_equiv hdj hmj zeroPriceCubeJ_exact hx hy).mpr
      (by simpa only [zeroPriceSignJ_eval] using hJ))
  · exact Or.inr (zeroPriceCubeB_nonpos hx hy hB)

end SPR.N7.EndpointCertificate
