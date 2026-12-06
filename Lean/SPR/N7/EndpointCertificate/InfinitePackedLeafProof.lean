import SPR.N7.EndpointCertificate.InfinitePackedChartAtoms
import SPR.N7.EndpointCertificate.DyadicPackedLeaf
import SPR.N7.EndpointCertificate.ZeroWidthPackedLeafProof
import SPR.N7.EndpointCertificate.ZeroWidthChartLeafSound

/-!
# Excluding the actual infinite-exterior price vector on a leaf

The coefficients use the same two nonnegative integer weights.
A positive weight on a strictly positive actual price makes the
sum strict automatically. If the leaf uses only the weak comparison,
its relevant relative-face midpoints supply the strictness.
-/

namespace SPR.N7.EndpointCertificate

/-- The comparison combination attached to one actual leaf. -/
def InfiniteSquareWeights.combine (w : InfiniteSquareWeights) (p : Fin 8 → PowerBasis) : PowerBasis :=
  zeroWidthWeight w.firstWeight (p w.first) + zeroWidthWeight w.secondWeight (p w.second)

/-- A positively weighted strict actual price on this leaf. -/
def InfiniteSquareWeights.strict (w : InfiniteSquareWeights) : Prop :=
  (0 < w.firstWeight ∧ w.first ≠ 4) ∨ (0 < w.secondWeight ∧ w.second ≠ 4)

instance (w : InfiniteSquareWeights) : Decidable w.strict := by unfold InfiniteSquareWeights.strict; infer_instance

/-- The exact integer circuit of one leaf. -/
def InfiniteSquareWeights.circuit (w : InfiniteSquareWeights) (p : Fin 8 → PowerBasis)
    (D : DyadicCube) (deg : Index) : IntegralPowerCircuit :=
  dyadicHomogeneous D deg (w.combine p).trim.terms

/-- The same pair and same physical leaf with its integer mask. -/
structure InfinitePackedLeafProof (deg : Index) (p : Fin 8 → PowerBasis)
    (w : InfiniteSquareWeights) (D : DyadicCube) : Prop where
  degrees : degreesFit (w.combine p) deg.1 deg.2.1 deg.2.2 = true
  integer : integerPowerBasis (w.combine p) = true
  radix : deg.1 < 64 ∧ deg.2.1 < 64
  base : 1 < (2 : ℕ) ^ (w.circuit p D deg).certificateBits
  budget : (w.circuit p D deg).budget +
      ((2 ^ ((w.circuit p D deg).certificateBits - 1) - 1 : ℕ) : ℤ) <
        powerSignBase (w.circuit p D deg).certificateBits
  mask : (w.circuit p D deg).signCheck
      (w.circuit p D deg).certificateBits (powerCode deg + 1) = true
  strict : w.strict ∨ ∀ f, infiniteChartFaces (D.liftFace f) = true →
    dyadicSampleValue D deg f (w.combine p).trim.terms < 0

/-- The checked leaf rules out the actual eight price signs
when evaluated at its same physical, possibly boundary, point. -/
theorem InfinitePackedLeafProof.impossible {deg : Index} {p : Fin 8 → PowerBasis}
    {w : InfiniteSquareWeights} {D : DyadicCube} (hc : InfinitePackedLeafProof deg p w D)
    (hD : D.Valid) {q r : CubePoint} (hq : InCube q) (he : D.affine.point q = r)
    (hr₁ : r.1 ∈ Set.Ioo 0 1) (hr₂ : r.2.1 ∈ Set.Ioc 0 1) (hr₃ : r.2.2 ∈ Set.Ioc 0 1)
    (hne : ∀ i, 0 ≤ (p i).eval r.1 r.2.1 r.2.2)
    (hpo : ∀ i, i ≠ 4 → 0 < (p i).eval r.1 r.2.1 r.2.2) : False := by
  have hN := dyadicPacked_nonpos D (w.combine p) hc.degrees hc.integer hc.radix
    hc.base hc.budget hc.mask
  have hsum : (w.combine p).eval r.1 r.2.1 r.2.2 =
      (w.firstWeight : ℝ) * (p w.first).eval r.1 r.2.1 r.2.2 +
        (w.secondWeight : ℝ) * (p w.second).eval r.1 r.2.1 r.2.2 := by
    simp only [InfiniteSquareWeights.combine, PowerBasis.eval_add, zeroWidthWeight_eval]
  have hfirst := mul_nonneg (Nat.cast_nonneg w.firstWeight) (hne w.first)
  have hsecond := mul_nonneg (Nat.cast_nonneg w.secondWeight) (hne w.second)
  rcases hc.strict with hstrict | hsample
  · have hl := affineCubeControl_nonpos D.affine (w.combine p) hc.degrees
      (fun i hi j hj k hk ↦ D.checkedNonpos deg (w.combine p) hc.degrees hc.integer
        (fun a b c ↦ hN a (Nat.lt_succ_iff.mp a.isLt) b (Nat.lt_succ_iff.mp b.isLt)
          c (Nat.lt_succ_iff.mp c.isLt))
        ⟨i, Nat.lt_succ_iff.mpr hi⟩ ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨k, Nat.lt_succ_iff.mpr hk⟩)
      (hq .first) (hq .second) (hq .third)
    change (w.combine p).eval (D.affine.point q).1 (D.affine.point q).2.1
      (D.affine.point q).2.2 ≤ 0 at hl
    rw [he, hsum] at hl
    rcases hstrict with ⟨ha, hi⟩ | ⟨ha, hi⟩
    · exact hl.not_gt (add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast ha) (hpo _ hi)) hsecond)
    · exact hl.not_gt (add_pos_of_nonneg_of_pos hfirst (mul_pos (by exact_mod_cast ha) (hpo _ hi)))
  · obtain ⟨f₁, hf₁⟩ := FaceCoordinate.exists_match (hq .first)
    obtain ⟨f₂, hf₂⟩ := FaceCoordinate.exists_match (hq .second)
    obtain ⟨f₃, hf₃⟩ := FaceCoordinate.exists_match (hq .third)
    let f : CubeFace := (f₁, f₂, f₃)
    have hb₁ := hD.1.bounds
    have hb₂ := hD.2.1.bounds
    have hb₃ := hD.2.2.bounds
    have hf₁' := AffineInterval.liftFace_matches hb₁.1 hb₁.2.1 hb₁.2.2 hf₁
    have hf₂' := AffineInterval.liftFace_matches hb₂.1 hb₂.2.1 hb₂.2.2 hf₂
    have hf₃' := AffineInterval.liftFace_matches hb₃.1 hb₃.2.1 hb₃.2.2 hf₃
    change (D.liftFace f).1.Matches (D.affine.point q).1 at hf₁'
    change (D.liftFace f).2.1.Matches (D.affine.point q).2.1 at hf₂'
    change (D.liftFace f).2.2.Matches (D.affine.point q).2.2 at hf₃'
    rw [he] at hf₁' hf₂' hf₃'
    have hf := infiniteChartFaces_true hr₁ hr₂ hr₃ hf₁' hf₂' hf₃'
    have hw := dyadicSample_supported_neg D (w.combine p) hc.degrees hc.integer (hsample f hf)
    have hl := D.strictlyNegativeOnFace (w.combine p) hc.degrees hc.integer hN
      (hq .first) (hq .second) (hq .third) hf₁ hf₂ hf₃ hw
    change (w.combine p).eval (D.affine.point q).1 (D.affine.point q).2.1
      (D.affine.point q).2.2 < 0 at hl
    rw [he, hsum] at hl
    exact hl.not_ge (add_nonneg hfirst hsecond)

end SPR.N7.EndpointCertificate
