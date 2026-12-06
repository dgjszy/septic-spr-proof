import SPR.N7.EndpointCertificate.BernsteinDyadicCube

/-!
# Strict Bernstein signs on every relevant relative face

A negative integer coefficient certifies a strict sign exactly
when the point supports its index. The other coefficients
may vanish, including all coefficients on an excluded boundary.
-/

namespace SPR.N7.EndpointCertificate

/-- The location of a coordinate relative to the unit interval. -/
inductive FaceCoordinate
  | low | interior | high
  deriving DecidableEq

/-- The relative face of a three-coordinate cube. -/
abbrev CubeFace := FaceCoordinate × FaceCoordinate × FaceCoordinate

/-- A point belongs to the chosen relative face. -/
def FaceCoordinate.Matches : FaceCoordinate → ℝ → Prop
  | .low, x => x = 0
  | .interior, x => 0 < x ∧ x < 1
  | .high, x => x = 1

/-- Which Bernstein indices have positive weight on this face. -/
def FaceCoordinate.Allows : FaceCoordinate → ℕ → ℕ → Prop
  | .low, _, j => j = 0
  | .interior, n, j => j ≤ n
  | .high, n, j => j = n

/-- Every point in the closed unit interval is in one relative face. -/
theorem FaceCoordinate.exists_match {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ f : FaceCoordinate, f.Matches x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact ⟨.low, h.symm⟩
  rcases lt_or_eq_of_le hx.2 with h' | h'
  · exact ⟨.interior, ⟨h, h'⟩⟩
  · exact ⟨.high, h'⟩

/-- On the relative face a supported control has positive weight. -/
theorem FaceCoordinate.weight_pos {f : FaceCoordinate} {n j : ℕ} {x : ℝ}
    (hx : f.Matches x) (hj : f.Allows n j) : 0 < weight n j x := by
  cases f
  · change x = 0 at hx
    change j = 0 at hj
    simp [hx, hj, weight]
  · change 0 < x ∧ x < 1 at hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  · change x = 1 at hx
    change j = n at hj
    simp [hx, hj, weight]

private theorem sum_strict_neg {α : Type*} {s : Finset α} {f : α → ℝ}
    (hn : ∀ i ∈ s, f i ≤ 0) (hp : ∃ i ∈ s, f i < 0) : ∑ i ∈ s, f i < 0 := by
  simpa only [Finset.sum_const_zero] using (Finset.sum_lt_sum hn hp :
    ∑ i ∈ s, f i < ∑ _ ∈ s, (0 : ℝ))

/-- For a net of nonpositive controls one negative supported
control makes the entire affine relative face strictly negative. -/
theorem affineCubeControl_neg_of_face (D : AffineCube) {deg : Index} (p : PowerBasis)
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hc : ∀ i ≤ deg.1, ∀ j ≤ deg.2.1, ∀ k ≤ deg.2.2,
      affineCubeControl D deg (i, j, k) p.trim.terms ≤ 0)
    {f : CubeFace} {x y z : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hfx : f.1.Matches x) (hfy : f.2.1.Matches y) (hfz : f.2.2.Matches z)
    (hs : ∃ i ≤ deg.1, ∃ j ≤ deg.2.1, ∃ k ≤ deg.2.2, f.1.Allows deg.1 i ∧
      f.2.1.Allows deg.2.1 j ∧ f.2.2.Allows deg.2.2 k ∧
        affineCubeControl D deg (i, j, k) p.trim.terms < 0) :
    p.eval (D.first.point x) (D.second.point y) (D.third.point z) < 0 := by
  have hp (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hd) a ha)
  rw [← p.eval_trim, PowerBasis.eval, affineCubeControl_eval D _ hp]
  let v (i j k : ℕ) := (affineCubeControl D deg (i, j, k) p.trim.terms : ℝ) *
    cubeWeight deg.1 deg.2.1 deg.2.2 x y z (i, j, k)
  have hw (n a : ℕ) (u : ℝ) (hu : u ∈ Set.Icc 0 1) : 0 ≤ weight n a u :=
    mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _)
  have hv (i j k : ℕ) (hi : i < deg.1 + 1) (hj : j < deg.2.1 + 1) (hk : k < deg.2.2 + 1) :
      v i j k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (Rat.cast_nonpos.mpr (hc i (Nat.lt_succ_iff.mp hi) j (Nat.lt_succ_iff.mp hj)
        k (Nat.lt_succ_iff.mp hk)))
      (mul_nonneg (mul_nonneg (hw _ _ _ hx) (hw _ _ _ hy)) (hw _ _ _ hz))
  obtain ⟨i, hi, j, hj, k, hk, hix, hjy, hkz, hneg⟩ := hs
  have hreal : (affineCubeControl D deg (i, j, k) p.trim.terms : ℝ) < 0 := by
    exact_mod_cast hneg
  have hlt : v i j k < 0 := mul_neg_of_neg_of_pos hreal
    (mul_pos (mul_pos (FaceCoordinate.weight_pos hfx hix) (FaceCoordinate.weight_pos hfy hjy))
      (FaceCoordinate.weight_pos hfz hkz))
  apply sum_strict_neg
  · intro i hi
    exact Finset.sum_nonpos fun j hj ↦ Finset.sum_nonpos fun k hk ↦
      hv i j k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  · refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), sum_strict_neg ?_ ?_⟩
    · intro j hj
      exact Finset.sum_nonpos fun k hk ↦ hv i j k (Nat.lt_succ_iff.mpr hi)
        (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
    · refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj), sum_strict_neg ?_ ?_⟩
      · intro k hk
        exact hv i j k (Nat.lt_succ_iff.mpr hi) (Nat.lt_succ_iff.mpr hj) (Finset.mem_range.mp hk)
      · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), hlt⟩

end SPR.N7.EndpointCertificate
