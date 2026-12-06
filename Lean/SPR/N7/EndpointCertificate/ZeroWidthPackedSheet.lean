import SPR.N7.EndpointCertificate.ZeroWidthChartAtomIdentity
import SPR.N7.EndpointCertificate.ZeroWidthPackedLeafProof

/-!
# From the exact packed checks to exclusion on the whole chart

The represented power data retain the physical signs at the same
point. The existing physical chart and dyadic leaf cover then apply
without changing the actual midpoint or comparison weights.
-/

namespace SPR.N7.EndpointCertificate

/-- The exact fused check for the two ordinary chart representatives. -/
theorem zeroWidth_packed_pair_exclusion {C : ZeroPriceChart} {o : ZeroWidthPair}
    {a b : PowerBasis} (ha : ZeroWidthComparison.determinant.represented C a)
    (hb : o.other.represented C b)
    (ht : (zeroWidthChartTree o C).OnLeaves (ZeroWidthPackedLeafProof C (zeroWidthChartDegree C)
      a b) DyadicCube.unit)
    {p : CubePoint} (hp : InCube p)
    (hphys : C.first p.1 p.2.1 ∈ Set.Ioo 0 1 ∧ C.second p.1 p.2.1 ∈ Set.Ioo 0 1 ∧
      p.2.2 ∈ Set.Ioo 0 1)
    (hpa : 0 ≤ zeroPriceCubeL.eval (C.first p.1 p.2.1) (C.second p.1 p.2.1) p.2.2)
    (hpb : 0 ≤ o.other.power.eval (C.first p.1 p.2.1) (C.second p.1 p.2.1) p.2.2) : False := by
  have h₁ := zeroPriceChart_firstLocal_pos C (hp .first).1 hphys.1
  have leaf_mono {T : CubeTree ZeroWidthWeights} {D : DyadicCube}
      (h : T.OnLeaves (ZeroWidthPackedLeafProof C (zeroWidthChartDegree C) a b) D) :
      T.OnLeaves (zeroWidthLeafChecked C (zeroWidthChartDegree C) a b) D := by
    induction T generalizing D with
    | leaf w => exact ZeroWidthPackedLeafProof.toChecked h
    | branch ax lo hi hl hr => exact ⟨hl h.1, hr h.2⟩
  exact zeroWidth_chart_pair_impossible (leaf_mono ht) hp hphys
    (ZeroWidthComparison.represented_nonneg ha h₁ hpa)
    (ZeroWidthComparison.represented_nonneg hb h₁ hpb)

end SPR.N7.EndpointCertificate
