import SPR.N7.EndpointCertificate.BernsteinDyadicCube

/-!
# The relevant affine coordinates at each closed dyadic leaf

A certificate can impose an arbitrary property at a leaf.
The covering theorem follows exactly one branch at a point,
retaining the affine image of that point on all the edges.
-/

namespace SPR.N7.EndpointCertificate

/-- The geometric invariant of a dyadic interval inside the unit interval. -/
def DyadicInterval.Valid (D : DyadicInterval) : Prop := D.index < 2 ^ D.depth

/-- The geometric invariant in every cube coordinate. -/
def DyadicCube.Valid (D : DyadicCube) : Prop :=
  D.first.Valid ∧ D.second.Valid ∧ D.third.Valid

theorem DyadicInterval.Valid.half {D : DyadicInterval} (h : D.Valid) (b : Bool) :
    (D.half b).Valid := by
  change D.index < 2 ^ D.depth at h
  cases b <;> simp [DyadicInterval.Valid, DyadicInterval.half, pow_succ] <;> omega

theorem DyadicCube.Valid.half {D : DyadicCube} (h : D.Valid) (a : Axis) (b : Bool) :
    (D.half a b).Valid := by
  cases a
  · exact ⟨h.1.half b, h.2⟩
  · exact ⟨h.1, h.2.1.half b, h.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.half b⟩

theorem DyadicCube.valid_unit : DyadicCube.unit.Valid := by
  norm_num [DyadicCube.Valid, DyadicCube.unit, DyadicInterval.Valid]

/-- Both endpoints of a valid dyadic interval are in the unit interval. -/
theorem DyadicInterval.Valid.bounds {D : DyadicInterval} (h : D.Valid) :
    0 ≤ D.affine.left ∧ D.affine.left + D.affine.length ≤ 1 ∧ 0 < D.affine.length := by
  change D.index < 2 ^ D.depth at h
  have hi : (D.index : ℚ) + 1 ≤ 2 ^ D.depth := by
    exact_mod_cast Nat.succ_le_of_lt h
  refine ⟨by unfold DyadicInterval.affine; positivity, ?_,
    by unfold DyadicInterval.affine; positivity⟩
  change (D.index : ℚ) / 2 ^ D.depth + 1 / 2 ^ D.depth ≤ 1
  rw [← add_div]
  exact (div_le_one (by positivity)).mpr hi

/-- A local dyadic child represents exactly the corresponding
half of the parent's affine parameterization. -/
theorem DyadicCube.half_point (D : DyadicCube) (a : Axis) (b : Bool) (p : CubePoint) :
    (D.half a b).affine.point p = D.affine.point (halfPoint a b p) := by
  rw [DyadicCube.half_affine]
  obtain ⟨x, y, z⟩ := p
  have he (E : AffineInterval) (t : ℝ) :
      (E.half b).point t = E.point (if b then (1 + t) / 2 else t / 2) := by
    cases b <;> simp [AffineInterval.half, AffineInterval.point, Rat.cast_div, Rat.cast_add] <;> ring
  cases a <;> simp [AffineCube.point, AffineCube.half, halfPoint, Axis.replace, Axis.coord, he]

/-- The local property holding at every leaf in its exact dyadic coordinates. -/
def CubeTree.OnLeaves {ι : Type*} (P : ι → DyadicCube → Prop) :
    CubeTree ι → DyadicCube → Prop
  | .leaf i, D => P i D
  | .branch a lo hi, D => lo.OnLeaves P (D.half a false) ∧ hi.OnLeaves P (D.half a true)

/-- Each closed-cube point has a genuine leaf preimage with
unchanged affine image, and satisfies the predicate of that leaf. -/
theorem CubeTree.exists_leaf_preimage {ι : Type*} {P : ι → DyadicCube → Prop}
    {T : CubeTree ι} {D : DyadicCube} (hT : T.OnLeaves P D) (hD : D.Valid)
    {u : CubePoint} (hu : InCube u) :
    ∃ (i : ι) (F : DyadicCube) (p : CubePoint),
      F.Valid ∧ P i F ∧ InCube p ∧ F.affine.point p = D.affine.point u := by
  induction T generalizing D u with
  | leaf i => exact ⟨i, D, u, hD, hT, hu, rfl⟩
  | branch a lo hi ih₀ ih₁ =>
    obtain ⟨b, v, hv, huv⟩ := halfPoint_preimage a hu
    cases b
    · obtain ⟨i, F, p, hF, hP, hp, he⟩ := ih₀ hT.1 (hD.half a false) hv
      exact ⟨i, F, p, hF, hP, hp, he.trans ((D.half_point a false v).trans (congrArg _ huv))⟩
    · obtain ⟨i, F, p, hF, hP, hp, he⟩ := ih₁ hT.2 (hD.half a true) hv
      exact ⟨i, F, p, hF, hP, hp, he.trans ((D.half_point a true v).trans (congrArg _ huv))⟩

end SPR.N7.EndpointCertificate
