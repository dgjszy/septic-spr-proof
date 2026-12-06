import SPR.N7.EndpointCertificate.ZeroWidthPackedSheet
import SPR.N7.EndpointCertificate.ZeroWidthChartClosure
import SPR.N7.EndpointAssembly

/-!
# Closing the actual zero-constant square end

The same three strict prices reach one of seven closed chart domains.
The two alternatives use their own certified pair and share their
actual determinant comparison.
-/

namespace SPR.N7.EndpointCertificate

/-- Certified representatives and a complete cover of each pair. -/
def ZeroWidthPackedChartChecked (o : ZeroWidthPair) (C : ZeroPriceChart) : Prop :=
  ∃ a b, ZeroWidthComparison.determinant.represented C a ∧ o.other.represented C b ∧
    (zeroWidthChartTree o C).OnLeaves (ZeroWidthPackedLeafProof C (zeroWidthChartDegree C)
      a b) DyadicCube.unit

/-- The packed checks disallow the actual price signs of any physical chart. -/
theorem zeroWidth_packed_cube_exclusion
    (H : ∀ o C, ZeroWidthPackedChartChecked o C) {x y z : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1)
    (hL : 0 ≤ zeroPriceCubeL.eval x y z)
    (hrest : 0 ≤ zeroPriceCubeJ.eval x y z ∨ zeroPriceCubeB.eval x y z ≤ 0) :
    False := by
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
  · obtain ⟨a, b, ha, hb, hc⟩ := H .affineConstant C
    exact zeroWidth_packed_pair_exclusion ha hb hc hp hphys hL hj
  · obtain ⟨a, b, ha, hb', hc⟩ := H .halfDistance C
    have hpB : 0 ≤ ZeroWidthPair.halfDistance.other.power.eval (C.first r s) (C.second r s) z := by
      change 0 ≤ (-zeroPriceCubeB).eval _ _ _
      rw [PowerBasis.eval_neg]
      exact neg_nonneg.mpr hb
    exact zeroWidth_packed_pair_exclusion ha hb' hc hp hphys hL hpB

/-- The actual open cube price exclusion disallows the zero-constant square end. -/
theorem zeroWidth_face_exclusion_of_cube_exclusion
    (hcheck : ∀ {x y z : ℝ}, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 →
      0 ≤ zeroPriceCubeL.eval x y z →
      (0 ≤ zeroPriceCubeJ.eval x y z ∨ zeroPriceCubeB.eval x y z ≤ 0) → False)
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
  apply hcheck hx hy hz hLpos
  rcases hrest with hJ | hB
  · exact Or.inl ((priceCube_sign_equiv hdj hmj zeroPriceCubeJ_exact hx hy).mpr
      (by simpa only [zeroPriceSignJ_eval] using hJ))
  · exact Or.inr (zeroPriceCubeB_nonpos hx hy hB)

/-- The packed chart checks suffice for the exact synthesis obligation. -/
theorem zeroWidth_exclusion_of_packed_charts
    (H : ∀ o C, ZeroWidthPackedChartChecked o C) : ZeroConstantSquareExclusion :=
  fun F hzero ↦ zeroWidth_face_exclusion_of_cube_exclusion (zeroWidth_packed_cube_exclusion H)
    F hzero

end SPR.N7.EndpointCertificate
