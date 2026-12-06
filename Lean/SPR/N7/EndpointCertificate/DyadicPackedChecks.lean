import SPR.N7.EndpointCertificate.DyadicPackedLeaf
import SPR.N7.EndpointCertificate.BernsteinDenseStrictChecks

/-!
# Packed arithmetic implements the existing dense leaf interfaces

The decoded mask proves the same weak signs as the dense tensor.
The midpoint detects the same supported strict control on each
relevant relative face, so the earlier coverage proof is reused.
-/

namespace SPR.N7.EndpointCertificate

/-- The established dense nonpositivity test follows from the
decoded scalar integer comparisons. -/
theorem dyadicDense_nonpos_of_controls {D : DyadicCube} {deg : Index} {p : PowerBasis}
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hc : ∀ i ≤ deg.1, ∀ j ≤ deg.2.1, ∀ k ≤ deg.2.2,
      dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0) :
    checkDyadicDenseNonpos (dyadicDense D deg p) deg = true := by
  unfold checkDyadicDenseNonpos
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  let I : Index := (i,j,k)
  have hI : I.1 ≤ deg.1 ∧ I.2.1 ≤ deg.2.1 ∧ I.2.2 ≤ deg.2.2 :=
    ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hi), Nat.lt_succ_iff.mp (List.mem_range.mp hj),
      Nat.lt_succ_iff.mp (List.mem_range.mp hk)⟩
  have ht (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  apply decide_eq_true_eq.mpr
  change tensorRead (dyadicDense D deg p) I ≤ 0
  rw [dyadicDense, dyadicDense_exact D _ hI ht]
  exact hc i hI.1 j hI.2.1 k hI.2.2

/-- The established strict-face test follows from strictly negative
midpoints of exactly the indicated faces. -/
theorem dyadicDense_strict_of_samples {D : DyadicCube} {deg : Index} {p : PowerBasis}
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    {relevant : CubeFace → Bool}
    (hs : ∀ f, relevant f = true → dyadicSampleValue D deg f p.trim.terms < 0) :
    checkDenseStrictFaces (dyadicDense D deg p) deg relevant = true := by
  unfold checkDenseStrictFaces
  apply List.all_eq_true.mpr
  intro x _
  apply List.all_eq_true.mpr
  intro y _
  apply List.all_eq_true.mpr
  intro z _
  let f : CubeFace := (x,y,z)
  change (!relevant f || checkDenseFaceNegative (dyadicDense D deg p) deg f) = true
  by_cases hf : relevant f = true
  · simp only [hf, Bool.not_true, Bool.false_or]
    obtain ⟨i, hi, j, hj, k, hk, hx, hy, hz, hneg⟩ :=
      dyadicSample_supported_neg D p hp hZ (hs f hf)
    unfold checkDenseFaceNegative
    apply List.any_eq_true.mpr
    refine ⟨i, FaceCoordinate.mem_support.mpr ⟨hi,hx⟩, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨j, FaceCoordinate.mem_support.mpr ⟨hj,hy⟩, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨k, FaceCoordinate.mem_support.mpr ⟨hk,hz⟩, ?_⟩
    apply decide_eq_true_eq.mpr
    have ht (a : Term) (ha : a ∈ p.trim.terms) :
        a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
      decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
    rw [dyadicDense, dyadicDense_exact D _ ⟨hi,hj,hk⟩ ht]
    exact hneg
  · have he : relevant f = false := Bool.eq_false_of_not_eq_true hf
    simp only [he, Bool.not_false, Bool.true_or]

end SPR.N7.EndpointCertificate
