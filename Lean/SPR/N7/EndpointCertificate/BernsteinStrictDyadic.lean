import SPR.N7.EndpointCertificate.BernsteinAffineStrict

/-!
# Exact integer strict signs on dyadic relative faces

Once the ordinary coefficients are integral, the rational affine
controls use one common positive denominator. The same support
index therefore witnesses strict negativity in either basis.
-/

namespace SPR.N7.EndpointCertificate

/-- The finite list of possible one-coordinate relative faces. -/
def FaceCoordinate.all : List FaceCoordinate := [.low, .interior, .high]

@[simp] theorem FaceCoordinate.mem_all (f : FaceCoordinate) : f ∈ FaceCoordinate.all := by
  cases f <;> simp [FaceCoordinate.all]

/-- A test for whether a control is supported on a relative face. -/
def FaceCoordinate.allows (f : FaceCoordinate) (n j : ℕ) : Bool :=
  match f with
  | .low => j == 0
  | .interior => j ≤ n
  | .high => j == n

/-- The finite test expresses the exact Bernstein support condition. -/
theorem FaceCoordinate.allows_iff (f : FaceCoordinate) (n j : ℕ) :
    f.allows n j = true ↔ f.Allows n j := by
  cases f <;> simp [FaceCoordinate.allows, FaceCoordinate.Allows]

/-- Strict supported negativity follows from the corresponding
integer control after the common exact denominator is removed. -/
theorem DyadicCube.strictlyNegativeOnFace (D : DyadicCube) {deg : Index} (p : PowerBasis)
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hZ : integerPowerBasis p = true)
    (hc : ∀ i ≤ deg.1, ∀ j ≤ deg.2.1, ∀ k ≤ deg.2.2,
      dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0)
    {f : CubeFace} {x y z : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hfx : f.1.Matches x) (hfy : f.2.1.Matches y) (hfz : f.2.2.Matches z)
    (hs : ∃ i ≤ deg.1, ∃ j ≤ deg.2.1, ∃ k ≤ deg.2.2, f.1.Allows deg.1 i ∧
      f.2.1.Allows deg.2.1 j ∧ f.2.2.Allows deg.2.2 k ∧
      dyadicCubeControl D deg (i, j, k) p.trim.terms < 0) :
    p.eval (D.affine.first.point x) (D.affine.second.point y) (D.affine.third.point z) < 0 := by
  have hq := D.checkedNonpos deg p hp hZ
    (fun a b c ↦ hc a (Nat.lt_succ_iff.mp a.isLt) b (Nat.lt_succ_iff.mp b.isLt)
      c (Nat.lt_succ_iff.mp c.isLt))
  refine affineCubeControl_neg_of_face D.affine p hp ?_ hx hy hz hfx hfy hfz ?_
  · exact fun i hi j hj k hk ↦
      hq ⟨i, Nat.lt_succ_iff.mpr hi⟩ ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨k, Nat.lt_succ_iff.mpr hk⟩
  obtain ⟨i, hi, j, hj, k, hk, hix, hjy, hkz, hneg⟩ := hs
  refine ⟨i, hi, j, hj, k, hk, hix, hjy, hkz, ?_⟩
  have hd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  have hn (a : Term) (ha : a ∈ p.trim.terms) : a.coeff.den = 1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hZ) a ha)
  have hcast : (dyadicCubeControl D deg (i, j, k) p.trim.terms : ℚ) < 0 := by
    exact_mod_cast hneg
  rw [dyadicCubeControl_exact D deg (i, j, k) p.trim.terms hd hn] at hcast
  exact neg_of_mul_neg_right hcast (by unfold DyadicCube.scale; positivity)

end SPR.N7.EndpointCertificate
