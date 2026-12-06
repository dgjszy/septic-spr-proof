import SPR.N7.EndpointCertificate.BernsteinDyadicArray
import SPR.N7.EndpointCertificate.BernsteinStrictDyadic

/-!
# Finite checks for strict signs on the relevant faces

All entries must be nonpositive. A relevant face additionally
needs one negative entry supported by the face. Both checks
use the same dense integer controls.
-/

namespace SPR.N7.EndpointCertificate

/-- The three exact affine transforms for one dyadic leaf. -/
def dyadicDense (D : DyadicCube) (deg : Index) (p : PowerBasis) : DyadicTensor :=
  dyadicStep3 D deg (dyadicStep2 D deg (dyadicStep1 D deg (dyadicInputTable deg p.trim.terms)))

/-- The complete index list supported by a one-coordinate face. -/
def FaceCoordinate.support : FaceCoordinate → ℕ → List ℕ
  | .low, _ => [0]
  | .interior, n => List.range (n + 1)
  | .high, n => [n]

theorem FaceCoordinate.mem_support {f : FaceCoordinate} {n j : ℕ} :
    j ∈ f.support n ↔ j ≤ n ∧ f.Allows n j := by
  cases f <;> simp [FaceCoordinate.support, FaceCoordinate.Allows, List.mem_range] <;> omega

/-- A supported strict control at this relative face. -/
def checkDenseFaceNegative (T : DyadicTensor) (deg : Index) (f : CubeFace) : Bool :=
  (f.1.support deg.1).any fun i ↦
    (f.2.1.support deg.2.1).any fun j ↦
      (f.2.2.support deg.2.2).any fun k ↦ decide (tensorRead T (i, j, k) < 0)

/-- All relevant faces are strict on this same leaf. -/
def checkDenseStrictFaces (T : DyadicTensor) (deg : Index) (relevant : CubeFace → Bool) : Bool :=
  FaceCoordinate.all.all fun x ↦ FaceCoordinate.all.all fun y ↦ FaceCoordinate.all.all fun z ↦
    !relevant (x, y, z) || checkDenseFaceNegative T deg (x, y, z)

theorem checkDenseFaceNegative_exists {T : DyadicTensor} {deg : Index} {f : CubeFace}
    (h : checkDenseFaceNegative T deg f = true) :
    ∃ i ≤ deg.1, ∃ j ≤ deg.2.1, ∃ k ≤ deg.2.2,
      f.1.Allows deg.1 i ∧ f.2.1.Allows deg.2.1 j ∧ f.2.2.Allows deg.2.2 k ∧
      tensorRead T (i, j, k) < 0 := by
  obtain ⟨i, hi, rest⟩ := List.any_eq_true.mp h
  obtain ⟨j, hj, rest⟩ := List.any_eq_true.mp rest
  obtain ⟨k, hk, hneg⟩ := List.any_eq_true.mp rest
  have hix := FaceCoordinate.mem_support.mp hi
  have hjy := FaceCoordinate.mem_support.mp hj
  have hkz := FaceCoordinate.mem_support.mp hk
  exact ⟨i, hix.1, j, hjy.1, k, hkz.1, hix.2, hjy.2, hkz.2, decide_eq_true_eq.mp hneg⟩

theorem checkDenseStrictFaces_at {T : DyadicTensor} {deg : Index} {relevant : CubeFace → Bool}
    (h : checkDenseStrictFaces T deg relevant = true) {f : CubeFace} (hf : relevant f = true) :
    checkDenseFaceNegative T deg f = true := by
  obtain ⟨x, y, z⟩ := f
  have hx := (List.all_eq_true.mp h) x (FaceCoordinate.mem_all x)
  have hy := (List.all_eq_true.mp hx) y (FaceCoordinate.mem_all y)
  have hz := (List.all_eq_true.mp hy) z (FaceCoordinate.mem_all z)
  simpa only [hf, Bool.not_true, Bool.false_or] using hz

/-- The two finite checks prove strict negativity on an actual
affine face covered by the leaf. -/
theorem dyadicDense_strict {D : DyadicCube} {deg : Index} {p : PowerBasis}
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hZ : integerPowerBasis p = true) {relevant : CubeFace → Bool}
    (hn : checkDyadicDenseNonpos (dyadicDense D deg p) deg = true)
    (hs : checkDenseStrictFaces (dyadicDense D deg p) deg relevant = true)
    {f : CubeFace} (hr : relevant f = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hfx : f.1.Matches x) (hfy : f.2.1.Matches y) (hfz : f.2.2.Matches z) :
    p.eval (D.affine.first.point x) (D.affine.second.point y) (D.affine.third.point z) < 0 := by
  refine D.strictlyNegativeOnFace p hp hZ ?_ hx hy hz hfx hfy hfz ?_
  · intro i hi j hj k hk
    exact checkDyadicDenseNonpos_sound hp hn ⟨i, Nat.lt_succ_iff.mpr hi⟩
      ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨k, Nat.lt_succ_iff.mpr hk⟩
  obtain ⟨i, hi, j, hj, k, hk, hix, hjy, hkz, hneg⟩ :=
    checkDenseFaceNegative_exists (checkDenseStrictFaces_at hs hr)
  have hd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  unfold dyadicDense at hneg
  rw [dyadicDense_exact D _ ⟨hi, hj, hk⟩ hd] at hneg
  exact ⟨i, hi, j, hj, k, hk, hix, hjy, hkz, hneg⟩

end SPR.N7.EndpointCertificate
