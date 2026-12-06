import SPR.N7.EndpointCertificate.BernsteinDyadicCube

/-!
# Caching each exact integer Bernstein transform

The finite dense transform rows depend only on one coordinate.
They are evaluated once and then looked up when checking
individual dot products. The lookup theorems preserve the
exact integer control of the original sparse polynomial.
-/

namespace SPR.N7.EndpointCertificate

/-- The integer controls of all degrees and indices in one coordinate. -/
def dyadicAxisTable (D : DyadicInterval) (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).map fun d ↦ (List.range (n + 1)).map fun j ↦ dyadicPowerRow D n d j

/-- Read one cached entry. Degree and index bounds are proved
once for the ordinary polynomial and the actual control. -/
def dyadicAxisEntry (M : List (List ℕ)) (d j : ℕ) : ℕ :=
  (M[d]?.getD [])[j]?.getD 0

/-- A table lookup agrees with the exact binomial calculation. -/
theorem dyadicAxisEntry_exact (D : DyadicInterval) {n d j : ℕ} (hd : d ≤ n) (hj : j ≤ n) :
    dyadicAxisEntry (dyadicAxisTable D n) d j = dyadicPowerRow D n d j := by
  simp only [dyadicAxisEntry, dyadicAxisTable, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_iff.mpr hd), List.getElem?_range (Nat.lt_succ_iff.mpr hj),
    Option.map_some, Option.getD_some]

/-- The three tables depending only on the chosen leaf and degree tensor. -/
abbrev DyadicTables := List (List ℕ) × List (List ℕ) × List (List ℕ)

/-- Create the three exact cache tables. -/
def DyadicCube.tables (D : DyadicCube) (deg : Index) : DyadicTables :=
  (dyadicAxisTable D.first deg.1, dyadicAxisTable D.second deg.2.1, dyadicAxisTable D.third deg.2.2)

/-- A term from the original polynomial contributes its integer
coefficient times the three selected matrix entries. -/
def cachedDyadicTerm (M : DyadicTables) (i : Index) (a : Term) : ℤ :=
  a.coeff.num * (dyadicAxisEntry M.1 a.index.1 i.1 : ℤ) *
    (dyadicAxisEntry M.2.1 a.index.2.1 i.2.1 : ℤ) *
    (dyadicAxisEntry M.2.2 a.index.2.2 i.2.2 : ℤ)

/-- One integer dot product with the precomputed table. -/
def cachedDyadicControl (M : DyadicTables) (i : Index) (p : List Term) : ℤ :=
  (p.map (cachedDyadicTerm M i)).sum

/-- For terms within the tensor degree, replacing the binomial
formula by the cached tables leaves the exact control unchanged. -/
theorem cachedDyadicControl_exact (D : DyadicCube) {deg i : Index} (p : List Term)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hi : i.1 ≤ deg.1 ∧ i.2.1 ≤ deg.2.1 ∧ i.2.2 ≤ deg.2.2) :
    cachedDyadicControl (D.tables deg) i p = dyadicCubeControl D deg i p := by
  unfold cachedDyadicControl dyadicCubeControl
  congr 1
  apply List.map_congr_left
  intro a ha
  have h := hd a ha
  simp only [cachedDyadicTerm, DyadicCube.tables, dyadicTermControl,
    dyadicAxisEntry_exact _ h.1 hi.1, dyadicAxisEntry_exact _ h.2.1 hi.2.1,
    dyadicAxisEntry_exact _ h.2.2 hi.2.2]

/-- Compare every value of the two tensor ranges at a fixed first index. -/
def checkCachedDyadicRow (M : DyadicTables) (deg : Index) (i : ℕ) (p : List Term) : Bool :=
  (List.range (deg.2.1 + 1)).all fun j ↦
    (List.range (deg.2.2 + 1)).all fun k ↦ decide (cachedDyadicControl M (i, j, k) p ≤ 0)

/-- Turn the checked row into the required signs of the original control. -/
theorem checkCachedDyadicRow_sound {D : DyadicCube} {deg : Index} {i : Fin (deg.1 + 1)}
    {p : PowerBasis} (hp : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (h : checkCachedDyadicRow (D.tables deg) deg i p.trim.terms = true)
    (j : Fin (deg.2.1 + 1)) (k : Fin (deg.2.2 + 1)) :
    dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0 := by
  have hj := (List.all_eq_true.mp h) j.val (List.mem_range.mpr j.isLt)
  have hk : cachedDyadicControl (D.tables deg) (i, j, k) p.trim.terms ≤ 0 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hj) k.val (List.mem_range.mpr k.isLt))
  have hd (a : Term) (ha : a ∈ p.trim.terms) :
      a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2 :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp hp) a ha)
  rwa [cachedDyadicControl_exact D _ hd
    ⟨Nat.lt_succ_iff.mp i.isLt, Nat.lt_succ_iff.mp j.isLt, Nat.lt_succ_iff.mp k.isLt⟩] at hk

end SPR.N7.EndpointCertificate
