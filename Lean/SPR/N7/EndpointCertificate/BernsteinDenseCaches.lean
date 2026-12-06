import SPR.N7.EndpointCertificate.BernsteinDenseStrictChecks

/-!
# Exact cached transformations for larger Bernstein grids

Integer input data are grouped by succeeding exponents.
Each coordinate transform looks up its own finite matrix.
The cached arrays agree entry by entry with the original
binomial expressions before any sign comparison is applied.
-/

namespace SPR.N7.EndpointCertificate

/-- Read a natural entry from a finite matrix. -/
def axisRead (M : Array (Array ℕ)) (d i : ℕ) : ℕ :=
  ((M[d]?.getD #[])[i]?).getD 0

/-- Precompute the exact transform row for each ordinary exponent. -/
def axisMatrix (D : DyadicInterval) (n : ℕ) : Array (Array ℕ) :=
  Array.ofFn (n := n + 1) fun d ↦
    Array.ofFn (n := n + 1) fun i ↦ dyadicPowerRow D n d.val i.val

/-- A degree-bounded lookup is precisely the exact integer row. -/
theorem axisRead_matrix (D : DyadicInterval) {n d i : ℕ} (hd : d ≤ n) (hi : i ≤ n) :
    axisRead (axisMatrix D n) d i = dyadicPowerRow D n d i := by
  simp only [axisRead, axisMatrix, Array.getElem?_ofFn,
    dif_pos (Nat.lt_succ_iff.mpr hd), dif_pos (Nat.lt_succ_iff.mpr hi), Option.getD_some]

/-- A filtered group alongside its two fixed indices. -/
def coefficientSlice (p : List Term) (i j : ℕ) : List Term :=
  p.filter fun a ↦ a.index.1 == i && a.index.2.1 == j

/-- The separated slices preserve the coefficient at each
index because the discarded terms cannot contribute. -/
theorem integerCoefficient_slice (p : List Term) (i j k : ℕ) :
    integerCoefficient (coefficientSlice p i j) (i, j, k) = integerCoefficient p (i, j, k) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases hi : a.index.1 = i
    · by_cases hj : a.index.2.1 = j
      · simpa only [coefficientSlice, List.filter_cons, hi, hj, beq_self_eq_true, Bool.and_self,
          if_true, integerCoefficient, List.map_cons, List.sum_cons] using
          congrArg (fun z : ℤ ↦ (if a.index = (i, j, k) then a.coeff.num else 0) + z) ih
      · have hne : a.index ≠ (i, j, k) := fun he ↦ hj (congrArg (fun q : Index ↦ q.2.1) he)
        simpa [coefficientSlice, hi, hj, hne, integerCoefficient] using ih
    · have hne : a.index ≠ (i, j, k) := fun he ↦ hi (congrArg Prod.fst he)
      simpa [coefficientSlice, hi, hne, integerCoefficient] using ih

/-- Group the input data once for each pair of fixed exponents. -/
def inputTensor (deg : Index) (p : List Term) : DyadicTensor :=
  Array.ofFn (n := deg.1 + 1) fun i ↦
    let a := p.filter fun e ↦ e.index.1 == i.val
    Array.ofFn (n := deg.2.1 + 1) fun j ↦
      let b := a.filter fun e ↦ e.index.2.1 == j.val
      Array.ofFn (n := deg.2.2 + 1) fun k ↦ integerCoefficient b (i.val, j.val, k.val)

/-- The grouped input tensor is definitionally the same three
bounded array ranges and exactly the same scalar coefficients. -/
theorem inputTensor_eq (deg : Index) (p : List Term) :
    inputTensor deg p = dyadicInputTable deg p := by
  unfold inputTensor dyadicInputTable tensorTable
  apply congrArg (Array.ofFn (n := deg.1 + 1))
  funext i
  dsimp only
  apply congrArg (Array.ofFn (n := deg.2.1 + 1))
  funext j
  dsimp only
  apply congrArg (Array.ofFn (n := deg.2.2 + 1))
  funext k
  rw [List.filter_filter]
  simpa only [coefficientSlice, Bool.and_comm] using integerCoefficient_slice p i j k

/-- A single cached matrix multiplication in the chosen coordinate. -/
def tensorTransform (a : Axis) (M : Array (Array ℕ)) (deg : Index) (T : DyadicTensor) :
    DyadicTensor :=
  tensorTable deg fun i ↦ ((List.range (a.get deg + 1)).map fun d ↦
    tensorRead T (a.set i d) * (axisRead M d (a.get i) : ℤ)).sum

/-- The dyadic interval on one of the three exact axes. -/
def DyadicCube.axisInterval (D : DyadicCube) : Axis → DyadicInterval
  | .first => D.first
  | .second => D.second
  | .third => D.third

/-- Cached stages agree with the exact original array transforms. -/
theorem tensorTransform_eq (a : Axis) (D : DyadicCube) (deg : Index) (T : DyadicTensor) :
    tensorTransform a (axisMatrix (D.axisInterval a) (a.get deg)) deg T =
      match a with
      | .first => dyadicStep1 D deg T
      | .second => dyadicStep2 D deg T
      | .third => dyadicStep3 D deg T := by
  cases a <;> unfold tensorTransform dyadicStep1 dyadicStep2 dyadicStep3 tensorTable
  all_goals
    apply congrArg (Array.ofFn (n := deg.1 + 1))
    funext i
    apply congrArg (Array.ofFn (n := deg.2.1 + 1))
    funext j
    apply congrArg (Array.ofFn (n := deg.2.2 + 1))
    funext k
    simp only [Axis.get, Axis.set, DyadicCube.axisInterval, dyadicTransform1,
      dyadicTransform2, dyadicTransform3]
    congr 1
    apply List.map_congr_left
    intro d hd
    have hd' := Nat.lt_succ_iff.mp (List.mem_range.mp hd)
    rw [axisRead_matrix _ hd' (Nat.lt_succ_iff.mp (by first | exact i.isLt | exact j.isLt | exact k.isLt))]

/-- The resulting dense net uses exactly three cached matrices. -/
def cachedDenseTensor (D : DyadicCube) (deg : Index) (p : PowerBasis) : DyadicTensor :=
  let T := inputTensor deg p.trim.terms
  let T₁ := tensorTransform .first (axisMatrix D.first deg.1) deg T
  let T₂ := tensorTransform .second (axisMatrix D.second deg.2.1) deg T₁
  tensorTransform .third (axisMatrix D.third deg.2.2) deg T₂

/-- Caching the input groups and matrices leaves the verified
dense control net unchanged. -/
theorem cachedDenseTensor_eq (D : DyadicCube) (deg : Index) (p : PowerBasis) :
    cachedDenseTensor D deg p = dyadicDense D deg p := by
  unfold cachedDenseTensor dyadicDense
  rw [inputTensor_eq]
  have h₁ (T : DyadicTensor) : tensorTransform .first (axisMatrix D.first deg.1) deg T =
      dyadicStep1 D deg T := tensorTransform_eq .first D deg T
  have h₂ (T : DyadicTensor) : tensorTransform .second (axisMatrix D.second deg.2.1) deg T =
      dyadicStep2 D deg T := tensorTransform_eq .second D deg T
  have h₃ (T : DyadicTensor) : tensorTransform .third (axisMatrix D.third deg.2.2) deg T =
      dyadicStep3 D deg T := tensorTransform_eq .third D deg T
  dsimp only
  rw [h₁, h₂, h₃]

end SPR.N7.EndpointCertificate
