import SPR.N7.EndpointCertificate.BernsteinAffineControl

/-!
# The tensor Bernstein expansion on local rectangular cells

The dense control of a fixed index is the dot product of the
ordinary terms with the three one-variable rows. No symbolic
sparse merging or runtime certificate is needed.
-/

namespace SPR.N7.EndpointCertificate

/-- A local box in three rational coordinates. -/
structure AffineCube where
  first : AffineInterval
  second : AffineInterval
  third : AffineInterval

/-- The real parameterized point of a local affine interval. -/
noncomputable def AffineInterval.point (D : AffineInterval) (x : ℝ) : ℝ :=
  (D.left : ℝ) + (D.length : ℝ) * x

/-- The contribution of one ordinary term to one dense control. -/
def affineTermControl (D : AffineCube) (deg i : Index) (a : Term) : ℚ :=
  a.coeff * (affinePowerControl D.first deg.1 a.index.1 i.1 *
    affinePowerControl D.second deg.2.1 a.index.2.1 i.2.1 *
    affinePowerControl D.third deg.2.2 a.index.2.2 i.2.2)

/-- One exact rational control of the restricted polynomial. -/
def affineCubeControl (D : AffineCube) (deg i : Index) (p : List Term) : ℚ :=
  (p.map (affineTermControl D deg i)).sum

private theorem affineTermControl_eval (D : AffineCube) {deg : Index} (a : Term)
    (ha : a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (x y z : ℝ) :
    (a.coeff : ℝ) * PowerBasis.power (D.first.point x) (D.second.point y) (D.third.point z)
      a.index =
      ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
        ∑ k ∈ Finset.range (deg.2.2 + 1),
          (affineTermControl D deg (i, j, k) a : ℝ) *
            cubeWeight deg.1 deg.2.1 deg.2.2 x y z (i, j, k) := by
  rw [PowerBasis.power, AffineInterval.point, AffineInterval.point, AffineInterval.point,
    affinePowerControl_eval D.first ha.1, affinePowerControl_eval D.second ha.2.1,
    affinePowerControl_eval D.third ha.2.2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (deg.2.2 + 1)) (t := Finset.range (deg.2.1 + 1))]
  simp_rw [Finset.sum_comm (s := Finset.range (deg.2.2 + 1)) (t := Finset.range (deg.1 + 1))]
  rw [Finset.sum_comm (s := Finset.range (deg.2.1 + 1)) (t := Finset.range (deg.1 + 1))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [affineTermControl, cubeWeight, Rat.cast_mul]
  ring

/-- Evaluation of the ordinary power sum at the affine point
equals its finite tensor expansion in local canonical coordinates. -/
theorem affineCubeControl_eval (D : AffineCube) {deg : Index} (p : List Term)
    (hp : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (x y z : ℝ) :
    weighted (PowerBasis.power (D.first.point x) (D.second.point y) (D.third.point z)) p =
      ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
        ∑ k ∈ Finset.range (deg.2.2 + 1),
          (affineCubeControl D deg (i, j, k) p : ℝ) *
            cubeWeight deg.1 deg.2.1 deg.2.2 x y z (i, j, k) := by
  induction p with
  | nil => simp [affineCubeControl]
  | cons a p ih =>
    rw [weighted_cons, affineTermControl_eval D a (hp a List.mem_cons_self),
      ih (fun b hb ↦ hp b (List.mem_cons_of_mem a hb))]
    simp only [affineCubeControl, List.map_cons, List.sum_cons, Rat.cast_add, add_mul,
      Finset.sum_add_distrib]

/-- Nonpositive controls certify the sign at any point of the
closed local cube. -/
theorem affineCubeControl_nonpos (D : AffineCube) {deg : Index} (p : PowerBasis)
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hc : ∀ i ≤ deg.1, ∀ j ≤ deg.2.1, ∀ k ≤ deg.2.2,
      affineCubeControl D deg (i, j, k) p.trim.terms ≤ 0)
    {x y z : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    p.eval (D.first.point x) (D.second.point y) (D.third.point z) ≤ 0 := by
  have hp (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hd) a ha)
  rw [← p.eval_trim, PowerBasis.eval, affineCubeControl_eval D _ hp]
  have hw (n a : ℕ) (u : ℝ) (hu : u ∈ Set.Icc 0 1) : 0 ≤ weight n a u :=
    mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _)
  apply Finset.sum_nonpos
  intro i hi
  apply Finset.sum_nonpos
  intro j hj
  apply Finset.sum_nonpos
  intro k hk
  refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
  · exact Rat.cast_nonpos.mpr (hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  · exact mul_nonneg (mul_nonneg (hw _ _ _ hx) (hw _ _ _ hy)) (hw _ _ _ hz)

end SPR.N7.EndpointCertificate
