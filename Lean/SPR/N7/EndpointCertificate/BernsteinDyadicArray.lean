import SPR.N7.EndpointCertificate.BernsteinDyadicTensor

/-!
# Finite arrays for the three exact dyadic transforms

The dense array is a finite evaluation of a scalar function.
The exact lookup theorem lets each new coordinate transform
read a previous finished table instead of redoing its arithmetic.
-/

namespace SPR.N7.EndpointCertificate

/-- One fixed-depth three-coordinate dense integer table. -/
abbrev DyadicTensor := Array (Array (Array ℤ))

/-- Tabulate any scalar function on exactly the three Bernstein ranges. -/
def tensorTable (deg : Index) (f : Index → ℤ) : DyadicTensor :=
  Array.ofFn (n := deg.1 + 1) fun i ↦
    Array.ofFn (n := deg.2.1 + 1) fun j ↦
      Array.ofFn (n := deg.2.2 + 1) fun k ↦ f (i.val, j.val, k.val)

/-- Lookup of a dense control, with no implicit index assumptions. -/
def tensorRead (T : DyadicTensor) (i : Index) : ℤ :=
  (((T[i.1]?.getD #[])[i.2.1]?.getD #[])[i.2.2]?).getD 0

/-- A true degree-bounded lookup returns the original scalar function. -/
theorem tensorRead_table {deg i : Index} (h : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2)
    (f : Index → ℤ) : tensorRead (tensorTable deg f) i = f i := by
  simp only [tensorRead, tensorTable, Array.getElem?_ofFn,
    dif_pos (Nat.lt_succ_iff.mpr h.1), dif_pos (Nat.lt_succ_iff.mpr h.2.1),
    dif_pos (Nat.lt_succ_iff.mpr h.2.2), Option.getD_some]

/-- The input table retains the coefficient of each permitted exponent. -/
def dyadicInputTable (deg : Index) (p : List Term) : DyadicTensor :=
  tensorTable deg (integerCoefficient p)

/-- The first exact transform reads the just-constructed input table. -/
def dyadicStep1 (D : DyadicCube) (deg : Index) (T : DyadicTensor) : DyadicTensor :=
  tensorTable deg (dyadicTransform1 D deg (tensorRead T))

/-- The second exact transform reads the preceding first-coordinate table. -/
def dyadicStep2 (D : DyadicCube) (deg : Index) (T : DyadicTensor) : DyadicTensor :=
  tensorTable deg (dyadicTransform2 D deg (tensorRead T))

/-- The third exact transform finishes the dyadic tensor control table. -/
def dyadicStep3 (D : DyadicCube) (deg : Index) (T : DyadicTensor) : DyadicTensor :=
  tensorTable deg (dyadicTransform3 D deg (tensorRead T))

private theorem dyadicStep1_read (D : DyadicCube) {deg i : Index} (p : List Term)
    (hi : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2) :
    tensorRead (dyadicStep1 D deg (dyadicInputTable deg p)) i =
      dyadicTransform1 D deg (integerCoefficient p) i := by
  rw [dyadicStep1, tensorRead_table hi]
  unfold dyadicTransform1
  congr 1
  apply List.map_congr_left
  intro d hd
  have hd' : d ≤ deg.1 := Nat.lt_succ_iff.mp (List.mem_range.mp hd)
  rw [dyadicInputTable, tensorRead_table (i := (d, i.2)) ⟨hd', hi.2⟩]

private theorem dyadicStep2_read (D : DyadicCube) {deg i : Index} (p : List Term)
    (hi : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2) :
    tensorRead (dyadicStep2 D deg (dyadicStep1 D deg (dyadicInputTable deg p))) i =
      dyadicTransform2 D deg (dyadicTransform1 D deg (integerCoefficient p)) i := by
  rw [dyadicStep2, tensorRead_table hi]
  unfold dyadicTransform2
  congr 1
  apply List.map_congr_left
  intro d hd
  have hd' : d ≤ deg.2.1 := Nat.lt_succ_iff.mp (List.mem_range.mp hd)
  rw [dyadicStep1_read D (i := (i.1, d, i.2.2)) p ⟨hi.1, hd', hi.2.2⟩]

/-- The finished array agrees entry by entry with the original
exact dyadic control formula for the same ordinary polynomial. -/
theorem dyadicDense_exact (D : DyadicCube) {deg i : Index} (p : List Term)
    (hi : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2) :
    tensorRead (dyadicStep3 D deg (dyadicStep2 D deg (dyadicStep1 D deg (dyadicInputTable deg p)))) i =
      dyadicCubeControl D deg i p := by
  rw [dyadicStep3, tensorRead_table hi, ← dyadicTransform_exact D p hd]
  unfold dyadicTransform3
  congr 1
  apply List.map_congr_left
  intro d hd'
  have hdn : d ≤ deg.2.2 := Nat.lt_succ_iff.mp (List.mem_range.mp hd')
  rw [dyadicStep2_read D (i := (i.1, i.2.1, d)) p ⟨hi.1, hi.2.1, hdn⟩]

/-- Read the exact signs from the completed dense tensor data. -/
def checkDyadicDenseNonpos (D : DyadicTensor) (deg : Index) : Bool :=
  (List.range (deg.1 + 1)).all fun i ↦
    (List.range (deg.2.1 + 1)).all fun j ↦
      (List.range (deg.2.2 + 1)).all fun k ↦ decide (tensorRead D (i, j, k) ≤ 0)

/-- The dense verification is a proof of the original control signs. -/
theorem checkDyadicDenseNonpos_sound {D : DyadicCube} {deg : Index} {p : PowerBasis}
    (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (hc : checkDyadicDenseNonpos
      (dyadicStep3 D deg (dyadicStep2 D deg (dyadicStep1 D deg (dyadicInputTable deg p.trim.terms))))
      deg = true)
    (i : Fin (deg.1 + 1)) (j : Fin (deg.2.1 + 1)) (k : Fin (deg.2.2 + 1)) :
    dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0 := by
  have hh := (List.all_eq_true.mp hc) i.val (List.mem_range.mpr i.isLt)
  have hh' := (List.all_eq_true.mp hh) j.val (List.mem_range.mpr j.isLt)
  have he := decide_eq_true_eq.mp ((List.all_eq_true.mp hh') k.val (List.mem_range.mpr k.isLt))
  have hd (z : Term) (hz : z ∈ p.trim.terms) :
      z.index.1 ≤ deg.1 ∧ z.index.2.1 ≤ deg.2.1 ∧ z.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) z hz)
  rwa [dyadicDense_exact D _
    ⟨Nat.lt_succ_iff.mp i.isLt, Nat.lt_succ_iff.mp j.isLt, Nat.lt_succ_iff.mp k.isLt⟩ hd] at he

end SPR.N7.EndpointCertificate
