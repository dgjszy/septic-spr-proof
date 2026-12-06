import SPR.N7.EndpointCertificate.BernsteinAffineCube
import SPR.N7.EndpointCertificate.CubePartition

/-!
# Exact local coordinates for every leaf of a cube cover

A leaf checks the original power expansion on its actual
affine subbox. The split changes the coordinate intervals
only, leaving each sparse power expansion unchanged.
-/

namespace SPR.N7.EndpointCertificate

/-- One of the two dyadic halves of an affine coordinate interval. -/
def AffineInterval.half (D : AffineInterval) (upper : Bool) : AffineInterval :=
  ⟨D.left + (if upper then D.length / 2 else 0), D.length / 2⟩

/-- One half of an affine cube in a selected coordinate. -/
def AffineCube.half (D : AffineCube) (a : Axis) (upper : Bool) : AffineCube :=
  match a with
  | .first => { D with first := D.first.half upper }
  | .second => { D with second := D.second.half upper }
  | .third => { D with third := D.third.half upper }

/-- The canonical cube before any bisection. -/
def AffineCube.unit : AffineCube :=
  ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩

/-- Apply the three affine parameterizations to a local point. -/
noncomputable def AffineCube.point (D : AffineCube) (p : CubePoint) : CubePoint :=
  (D.first.point p.1, D.second.point p.2.1, D.third.point p.2.2)

@[simp] theorem AffineCube.unit_point (p : CubePoint) : AffineCube.unit.point p = p := by
  obtain ⟨x, y, z⟩ := p
  norm_num [AffineCube.point, AffineCube.unit, AffineInterval.point]

private theorem AffineInterval.half_point (D : AffineInterval) (b : Bool) (x : ℝ) :
    (D.half b).point x = D.point (if b then (1 + x) / 2 else x / 2) := by
  cases b <;> simp [AffineInterval.half, AffineInterval.point, Rat.cast_div, Rat.cast_add] <;> ring

private theorem AffineCube.half_point (D : AffineCube) (a : Axis) (b : Bool) (p : CubePoint) :
    (D.half a b).point p = D.point (halfPoint a b p) := by
  obtain ⟨x, y, z⟩ := p
  cases a <;> simp [AffineCube.point, AffineCube.half, halfPoint, Axis.replace, Axis.coord,
    AffineInterval.half_point]

/-- The controls tested at one leaf are all finite rational comparisons. -/
def AffineCube.checkedNonpos (D : AffineCube) (deg : Index) (p : PowerBasis) : Prop :=
  ∀ i : Fin (deg.1 + 1), ∀ j : Fin (deg.2.1 + 1), ∀ k : Fin (deg.2.2 + 1),
    affineCubeControl D deg (i, j, k) p.trim.terms ≤ 0

/-- The fixed leaves supply one nonpositive comparison each. -/
def CubeTree.AffineChecked {ι : Type*} (deg : Index) (p : ι → PowerBasis) :
    CubeTree ι → AffineCube → Prop
  | .leaf i, D => D.checkedNonpos deg (p i)
  | .branch a lo hi, D =>
    lo.AffineChecked deg p (D.half a false) ∧ hi.AffineChecked deg p (D.half a true)

/-- A point in the actual affine cube has a nonpositive comparison
as soon as every leaf has passed its exact rational test. -/
theorem CubeTree.affine_sound {ι : Type*} {deg : Index} {p : ι → PowerBasis}
    {T : CubeTree ι} {D : AffineCube} (hT : T.AffineChecked deg p D)
    (hp : ∀ i, degreesFit (p i) deg.1 deg.2.1 deg.2.2 = true)
    {u : CubePoint} (hu : InCube u) :
    ∃ i, let z := D.point u; (p i).eval z.1 z.2.1 z.2.2 ≤ 0 := by
  induction T generalizing D u with
  | leaf i =>
    exact ⟨i, affineCubeControl_nonpos D (p i) (hp i)
      (fun a ha b hb c hc ↦ hT ⟨a, Nat.lt_succ_iff.mpr ha⟩
        ⟨b, Nat.lt_succ_iff.mpr hb⟩ ⟨c, Nat.lt_succ_iff.mpr hc⟩)
      (hu .first) (hu .second) (hu .third)⟩
  | branch a lo hi ih₀ ih₁ =>
    obtain ⟨b, v, hv, huv⟩ := halfPoint_preimage a hu
    cases b
    · obtain ⟨i, h⟩ := ih₀ hT.1 hv
      dsimp only at h ⊢
      rw [AffineCube.half_point, huv] at h
      exact ⟨i, h⟩
    · obtain ⟨i, h⟩ := ih₁ hT.2 hv
      dsimp only at h ⊢
      rw [AffineCube.half_point, huv] at h
      exact ⟨i, h⟩

end SPR.N7.EndpointCertificate
