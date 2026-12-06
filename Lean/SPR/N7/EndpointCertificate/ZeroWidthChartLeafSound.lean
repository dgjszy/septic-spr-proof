import SPR.N7.EndpointCertificate.BernsteinDenseStrictChecks
import SPR.N7.EndpointCertificate.BernsteinDyadicCover
import SPR.N7.EndpointCertificate.ZeroWidthChartCertificateData
import SPR.N7.ZeroWidthChartFaces

/-!
# One chart certificate excludes simultaneous nonnegative prices

At the actual point choose its exact dyadic leaf and relative face.
The strict sign is checked on that face of the same polynomial
combination whose two physical inputs are nonnegative.
-/

namespace SPR.N7.EndpointCertificate

/-- A zero weight can be omitted before constructing the ordinary table. -/
def zeroWidthWeight (w : ℕ) (p : PowerBasis) : PowerBasis :=
  if w = 0 then PowerBasis.constant 0 else PowerBasis.constant w * p

/-- The optimization has exactly the prescribed nonnegative real multiplier. -/
theorem zeroWidthWeight_eval (w : ℕ) (p : PowerBasis) (x y z : ℝ) :
    (zeroWidthWeight w p).eval x y z = (w : ℝ) * p.eval x y z := by
  by_cases hw : w = 0
  · simp [zeroWidthWeight, hw]
  · simp [zeroWidthWeight, hw]

/-- The original two nonnegative integer multipliers form one polynomial. -/
def ZeroWidthWeights.combine (w : ZeroWidthWeights) (a b : PowerBasis) : PowerBasis :=
  zeroWidthWeight w.determinant a + zeroWidthWeight w.other b

/-- The relative face of the image of a valid dyadic leaf. -/
def DyadicCube.liftFace (D : DyadicCube) (f : CubeFace) : CubeFace :=
  (D.affine.first.liftFace f.1, D.affine.second.liftFace f.2.1, D.affine.third.liftFace f.2.2)

/-- These tests pertain to the same polynomial, the same dyadic leaf
and exactly the relative faces mapping into the physical open domain. -/
def zeroWidthLeafChecked (C : ZeroPriceChart) (deg : Index) (a b : PowerBasis)
    (w : ZeroWidthWeights) (D : DyadicCube) : Prop :=
  let p := w.combine a b
  let T := dyadicDense D deg p
  degreesFit p deg.1 deg.2.1 deg.2.2 = true ∧ integerPowerBasis p = true ∧
    checkDyadicDenseNonpos T deg = true ∧
    checkDenseStrictFaces T deg (fun f ↦ C.openFaces (D.liftFace f)) = true

/-- If every exact leaf check passes, two nonnegative chart polynomials
at a physical open point are impossible. -/
theorem zeroWidth_chart_pair_impossible {C : ZeroPriceChart} {deg : Index} {a b : PowerBasis}
    {T : CubeTree ZeroWidthWeights}
    (hT : T.OnLeaves (zeroWidthLeafChecked C deg a b) DyadicCube.unit)
    {p : CubePoint} (hp : InCube p)
    (hphys : C.first p.1 p.2.1 ∈ Set.Ioo 0 1 ∧ C.second p.1 p.2.1 ∈ Set.Ioo 0 1 ∧
      p.2.2 ∈ Set.Ioo 0 1)
    (ha : 0 ≤ a.eval p.1 p.2.1 p.2.2) (hb : 0 ≤ b.eval p.1 p.2.1 p.2.2) : False := by
  obtain ⟨w, D, q, hD, hchk, hq, he⟩ := T.exists_leaf_preimage hT DyadicCube.valid_unit hp
  obtain ⟨f₁, hf₁⟩ := FaceCoordinate.exists_match (hq .first)
  obtain ⟨f₂, hf₂⟩ := FaceCoordinate.exists_match (hq .second)
  obtain ⟨f₃, hf₃⟩ := FaceCoordinate.exists_match (hq .third)
  let f : CubeFace := (f₁, f₂, f₃)
  have hpoint : D.affine.point q = p := by simpa only [DyadicCube.unit_affine,
    AffineCube.unit_point] using he
  have h₁ := hD.1.bounds
  have h₂ := hD.2.1.bounds
  have h₃ := hD.2.2.bounds
  have hf₁' := AffineInterval.liftFace_matches h₁.1 h₁.2.1 h₁.2.2 hf₁
  have hf₂' := AffineInterval.liftFace_matches h₂.1 h₂.2.1 h₂.2.2 hf₂
  have hf₃' := AffineInterval.liftFace_matches h₃.1 h₃.2.1 h₃.2.2 hf₃
  change (D.liftFace f).1.Matches (D.affine.point q).1 at hf₁'
  change (D.liftFace f).2.1.Matches (D.affine.point q).2.1 at hf₂'
  change (D.liftFace f).2.2.Matches (D.affine.point q).2.2 at hf₃'
  rw [hpoint] at hf₁' hf₂' hf₃'
  have hrel : C.openFaces (D.liftFace f) = true :=
    (C.openFaces_iff (hp .first) (hp .second) (hp .third) hf₁' hf₂' hf₃').mpr hphys
  have hneg := dyadicDense_strict hchk.1 hchk.2.1 hchk.2.2.1 hchk.2.2.2 hrel
    (hq .first) (hq .second) (hq .third) hf₁ hf₂ hf₃
  change (w.combine a b).eval (D.affine.point q).1 (D.affine.point q).2.1
    (D.affine.point q).2.2 < 0 at hneg
  rw [hpoint] at hneg
  simp only [ZeroWidthWeights.combine, PowerBasis.eval_add, zeroWidthWeight_eval] at hneg
  exact (not_lt_of_ge (add_nonneg (mul_nonneg (by positivity) ha)
    (mul_nonneg (by positivity) hb))) hneg

end SPR.N7.EndpointCertificate
