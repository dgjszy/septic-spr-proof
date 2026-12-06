import SPR.N7.EndpointCertificate.BernsteinDyadicControl
import SPR.N7.EndpointCertificate.BernsteinAffineCover

/-!
# Exact integer controls on each subdivided cube

A sparse expansion with integer coefficients has integer
tensor controls on dyadic cubes after the common positive
scale. The test checks this condition on every retained term.
-/

namespace SPR.N7.EndpointCertificate

/-- The dyadic interval in each coordinate. -/
structure DyadicCube where
  first : DyadicInterval
  second : DyadicInterval
  third : DyadicInterval

/-- The canonical cube has index and depth zero in each direction. -/
def DyadicCube.unit : DyadicCube :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The rational representation of the same cube. -/
def DyadicCube.affine (D : DyadicCube) : AffineCube :=
  ⟨D.first.affine, D.second.affine, D.third.affine⟩

/-- An integer weight for the ordinary term at index i. -/
def dyadicTermControl (D : DyadicCube) (deg i : Index) (a : Term) : ℤ :=
  a.coeff.num * (dyadicPowerRow D.first deg.1 a.index.1 i.1 : ℤ) *
    (dyadicPowerRow D.second deg.2.1 a.index.2.1 i.2.1 : ℤ) *
    (dyadicPowerRow D.third deg.2.2 a.index.2.2 i.2.2 : ℤ)

/-- The integer control after common scaling. -/
def dyadicCubeControl (D : DyadicCube) (deg i : Index) (p : List Term) : ℤ :=
  (p.map (dyadicTermControl D deg i)).sum

/-- The common positive rational scaling factor of this net. -/
def DyadicCube.scale (D : DyadicCube) (deg : Index) : ℚ :=
  2 ^ (D.first.depth * deg.1) * 2 ^ (D.second.depth * deg.2.1) *
    2 ^ (D.third.depth * deg.2.2)

/-- Test all the integer coefficient denominators of the fixed expansion. -/
def integerPowerBasis (p : PowerBasis) : Bool :=
  p.trim.terms.all fun a ↦ decide (a.coeff.den = 1)

private theorem dyadicTermControl_exact (D : DyadicCube) (deg i : Index) (a : Term)
    (h₀ : a.coeff.den = 1)
    (ha : a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2) :
    (dyadicTermControl D deg i a : ℚ) =
      D.scale deg * affineTermControl D.affine deg i a := by
  simp only [dyadicTermControl, Int.cast_mul, Int.cast_natCast, Rat.coe_int_num_of_den_eq_one h₀,
    dyadicPowerRow_exact _ ha.1, dyadicPowerRow_exact _ ha.2.1, dyadicPowerRow_exact _ ha.2.2,
    DyadicCube.scale, DyadicCube.affine, affineTermControl]
  ring

/-- The dense integer control is exactly the original rational
control times the common positive scale. -/
theorem dyadicCubeControl_exact (D : DyadicCube) (deg i : Index) (p : List Term)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (h₀ : ∀ a ∈ p, a.coeff.den = 1) :
    (dyadicCubeControl D deg i p : ℚ) = D.scale deg * affineCubeControl D.affine deg i p := by
  induction p with
  | nil => simp [dyadicCubeControl, affineCubeControl]
  | cons a p ih =>
    simp only [dyadicCubeControl, affineCubeControl, List.map_cons, List.sum_cons, Int.cast_add]
    change (dyadicTermControl D deg i a : ℚ) + (dyadicCubeControl D deg i p : ℚ) =
      D.scale deg * (affineTermControl D.affine deg i a + affineCubeControl D.affine deg i p)
    rw [dyadicTermControl_exact _ _ _ _ (h₀ a List.mem_cons_self) (hd a List.mem_cons_self),
      ih (fun b hb ↦ hd b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ h₀ b (List.mem_cons_of_mem _ hb))]
    ring

/-- A dense net with all nonpositive integer values is a valid
rational sign proof on the same dyadic cube. -/
theorem DyadicCube.checkedNonpos (D : DyadicCube) (deg : Index) (p : PowerBasis)
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    (hc : ∀ i : Fin (deg.1 + 1), ∀ j : Fin (deg.2.1 + 1), ∀ k : Fin (deg.2.2 + 1),
      dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0) :
    D.affine.checkedNonpos deg p := by
  intro i j k
  have h := hc i j k
  have hn (a : Term) (ha : a ∈ p.trim.terms) : a.coeff.den = 1 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hZ) a ha)
  have hd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  have e := dyadicCubeControl_exact D deg (i, j, k) p.trim.terms hd hn
  have hq : (dyadicCubeControl D deg (i, j, k) p.trim.terms : ℚ) ≤ 0 := by exact_mod_cast h
  rw [e] at hq
  exact nonpos_of_mul_nonpos_right hq (by unfold DyadicCube.scale; positivity)

/-- Descend to either dyadic half of this coordinate. -/
def DyadicInterval.half (D : DyadicInterval) (upper : Bool) : DyadicInterval :=
  ⟨2 * D.index + (if upper then 1 else 0), D.depth + 1⟩

/-- Descend to either dyadic half of this cube. -/
def DyadicCube.half (D : DyadicCube) (a : Axis) (upper : Bool) : DyadicCube :=
  match a with
  | .first => { D with first := D.first.half upper }
  | .second => { D with second := D.second.half upper }
  | .third => { D with third := D.third.half upper }

private theorem DyadicInterval.half_affine (D : DyadicInterval) (upper : Bool) :
    (D.half upper).affine = D.affine.half upper := by
  cases upper <;> unfold DyadicInterval.affine DyadicInterval.half AffineInterval.half
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_zero, Nat.cast_one, pow_succ]
    congr 1 <;> ring

@[simp] theorem DyadicCube.half_affine (D : DyadicCube) (a : Axis) (upper : Bool) :
    (D.half a upper).affine = D.affine.half a upper := by
  cases a <;> simp only [DyadicCube.half, DyadicCube.affine, AffineCube.half,
    DyadicInterval.half_affine]

@[simp] theorem DyadicCube.unit_affine : DyadicCube.unit.affine = AffineCube.unit := by
  norm_num [DyadicCube.unit, DyadicCube.affine, DyadicInterval.affine, AffineCube.unit]

/-- The recursive sign check uses only closed integer comparisons. -/
def CubeTree.DyadicChecked {ι : Type*} (deg : Index) (p : ι → PowerBasis) :
    CubeTree ι → DyadicCube → Prop
  | .leaf i, D => ∀ j : Fin (deg.1 + 1), ∀ k : Fin (deg.2.1 + 1), ∀ l : Fin (deg.2.2 + 1),
      dyadicCubeControl D deg (j, k, l) (p i).trim.terms ≤ 0
  | .branch a lo hi, D =>
    lo.DyadicChecked deg p (D.half a false) ∧ hi.DyadicChecked deg p (D.half a true)

/-- Integer checks on the recursive dyadic partition suffice
for the rational affine evaluation theorem. -/
theorem CubeTree.affine_checked_of_dyadic {ι : Type*} {deg : Index} {p : ι → PowerBasis}
    {T : CubeTree ι} {D : DyadicCube} (hT : T.DyadicChecked deg p D)
    (hp : ∀ i, degreesFit (p i) deg.1 deg.2.1 deg.2.2 = true)
    (hZ : ∀ i, integerPowerBasis (p i) = true) :
    T.AffineChecked deg p D.affine := by
  induction T generalizing D with
  | leaf i => exact D.checkedNonpos deg (p i) (hp i) (hZ i) hT
  | branch a lo hi ih₀ ih₁ =>
    change lo.AffineChecked deg p (D.affine.half a false) ∧
      hi.AffineChecked deg p (D.affine.half a true)
    rw [← DyadicCube.half_affine, ← DyadicCube.half_affine]
    exact ⟨ih₀ hT.1, ih₁ hT.2⟩

end SPR.N7.EndpointCertificate
