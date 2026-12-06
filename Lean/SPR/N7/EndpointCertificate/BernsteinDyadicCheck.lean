import SPR.N7.EndpointCertificate.BernsteinDyadicCube

/-!
# Finite Boolean tests for dyadic control rows

Each row fixes its first Bernstein index and checks the finite
remaining two ranges. The soundness theorem expands the ranges
once, independently of any particular numerical certificate.
-/

namespace SPR.N7.EndpointCertificate

/-- The finite exact control comparisons in one coordinate row. -/
def checkDyadicRow (D : DyadicCube) (deg : Index) (i : ℕ) (p : List Term) : Bool :=
  (List.range (deg.2.1 + 1)).all fun j ↦
    (List.range (deg.2.2 + 1)).all fun k ↦ decide (dyadicCubeControl D deg (i, j, k) p ≤ 0)

/-- Every entry of a checked integer row has the certified sign. -/
theorem checkDyadicRow_sound {D : DyadicCube} {deg : Index} {i : ℕ} {p : List Term}
    (h : checkDyadicRow D deg i p = true) (j : Fin (deg.2.1 + 1)) (k : Fin (deg.2.2 + 1)) :
    dyadicCubeControl D deg (i, j, k) p ≤ 0 := by
  have hj := (List.all_eq_true.mp h) j.val (List.mem_range.mpr j.isLt)
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp hj) k.val (List.mem_range.mpr k.isLt))

/-- The finite exact test for all rows of one dyadic cube. -/
def checkDyadicCube (D : DyadicCube) (deg : Index) (p : List Term) : Bool :=
  (List.range (deg.1 + 1)).all fun i ↦ checkDyadicRow D deg i p

/-- Every tensor control of a checked cube has the certified sign. -/
theorem checkDyadicCube_sound {D : DyadicCube} {deg : Index} {p : List Term}
    (h : checkDyadicCube D deg p = true) (i : Fin (deg.1 + 1)) (j : Fin (deg.2.1 + 1))
    (k : Fin (deg.2.2 + 1)) : dyadicCubeControl D deg (i, j, k) p ≤ 0 :=
  checkDyadicRow_sound ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)) j k

end SPR.N7.EndpointCertificate
