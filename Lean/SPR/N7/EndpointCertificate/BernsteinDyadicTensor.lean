import SPR.N7.EndpointCertificate.BernsteinDyadicCube

/-!
# Separable exact integer transforms of the three-coordinate tensor

A dense term coefficient table is transformed one coordinate
at a time. Each transform uses an ordinary finite dot product.
Finite-sum interchange proves agreement with the original
integer control, independently of the evaluation strategy.
-/

namespace SPR.N7.EndpointCertificate

/-- The coefficient at one ordinary exponent, including repeated
terms and an exponent absent from the sparse expansion. -/
def integerCoefficient (p : List Term) (i : Index) : ℤ :=
  (p.map fun a ↦ if a.index = i then a.coeff.num else 0).sum

private theorem integerCoefficient_cons (a : Term) (p : List Term) (i : Index) :
    integerCoefficient (a :: p) i = (if a.index = i then a.coeff.num else 0) +
      integerCoefficient p i := rfl

/-- The dense interpretation preserves the sparse weighted sum
when every exponent fits the declared tensor degree. -/
theorem integerCoefficient_tensor {deg : Index} (p : List Term) (f : Index → ℤ)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2) :
    ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
      ∑ k ∈ Finset.range (deg.2.2 + 1), integerCoefficient p (i, j, k) * f (i, j, k) =
      (p.map fun a ↦ a.coeff.num * f a.index).sum := by
  induction p with
  | nil => simp [integerCoefficient]
  | cons a p ih =>
    have ha := hd a List.mem_cons_self
    have hi : a.index.1 ∈ Finset.range (deg.1 + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha.1)
    have hj : a.index.2.1 ∈ Finset.range (deg.2.1 + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha.2.1)
    have hk : a.index.2.2 ∈ Finset.range (deg.2.2 + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha.2.2)
    simp only [integerCoefficient_cons, List.map_cons, List.sum_cons, add_mul,
      Finset.sum_add_distrib]
    rw [ih (fun b hb ↦ hd b (List.mem_cons_of_mem a hb))]
    congr 1
    have expand (i j k : ℕ) :
        (if a.index = (i, j, k) then a.coeff.num else 0) * f (i, j, k) =
          if a.index.1 = i then if a.index.2.1 = j then if a.index.2.2 = k
            then a.coeff.num * f (i, j, k) else 0 else 0 else 0 := by
      have he : a.index = (i, j, k) ↔
          a.index.1 = i ∧ a.index.2.1 = j ∧ a.index.2.2 = k := by
        exact ⟨fun e ↦ ⟨congrArg Prod.fst e, congrArg (fun z : Index ↦ z.2.1) e,
          congrArg (fun z : Index ↦ z.2.2) e⟩,
          fun e ↦ Prod.ext e.1 (Prod.ext e.2.1 e.2.2)⟩
      by_cases h₁ : a.index.1 = i <;> by_cases h₂ : a.index.2.1 = j <;>
        by_cases h₃ : a.index.2.2 = k <;> simp [he, h₁, h₂, h₃]
    simp_rw [expand]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, hi, hj, hk]

/-- One executable dense dot product over the first coordinate. -/
def dyadicTransform1 (D : DyadicCube) (deg : Index) (a : Index → ℤ) (i : Index) : ℤ :=
  ((List.range (deg.1 + 1)).map fun d ↦
    a (d, i.2) * (dyadicPowerRow D.first deg.1 d i.1 : ℤ)).sum

/-- One executable dense dot product over the second coordinate. -/
def dyadicTransform2 (D : DyadicCube) (deg : Index) (a : Index → ℤ) (i : Index) : ℤ :=
  ((List.range (deg.2.1 + 1)).map fun d ↦
    a (i.1, d, i.2.2) * (dyadicPowerRow D.second deg.2.1 d i.2.1 : ℤ)).sum

/-- One executable dense dot product over the third coordinate. -/
def dyadicTransform3 (D : DyadicCube) (deg : Index) (a : Index → ℤ) (i : Index) : ℤ :=
  ((List.range (deg.2.2 + 1)).map fun d ↦
    a (i.1, i.2.1, d) * (dyadicPowerRow D.third deg.2.2 d i.2.2 : ℤ)).sum

private theorem integerListRangeSum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The three dense transforms have the same integer value as
the finite-precision control computed directly from all terms. -/
theorem dyadicTransform_exact (D : DyadicCube) {deg i : Index} (p : List Term)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2) :
    dyadicTransform3 D deg (dyadicTransform2 D deg (dyadicTransform1 D deg (integerCoefficient p))) i =
      dyadicCubeControl D deg i p := by
  simp only [dyadicTransform3, dyadicTransform2, dyadicTransform1, integerListRangeSum,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (deg.2.2 + 1)) (t := Finset.range (deg.2.1 + 1))]
  simp_rw [Finset.sum_comm (s := Finset.range (deg.2.2 + 1)) (t := Finset.range (deg.1 + 1))]
  rw [Finset.sum_comm (s := Finset.range (deg.2.1 + 1)) (t := Finset.range (deg.1 + 1))]
  let f (d : Index) : ℤ := (dyadicPowerRow D.first deg.1 d.1 i.1 : ℤ) *
    (dyadicPowerRow D.second deg.2.1 d.2.1 i.2.1 : ℤ) *
    (dyadicPowerRow D.third deg.2.2 d.2.2 i.2.2 : ℤ)
  calc
    _ = ∑ a ∈ Finset.range (deg.1 + 1), ∑ b ∈ Finset.range (deg.2.1 + 1),
          ∑ c ∈ Finset.range (deg.2.2 + 1), integerCoefficient p (a, b, c) * f (a, b, c) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      unfold f
      ring
    _ = _ := by
      rw [integerCoefficient_tensor p f hd]
      unfold dyadicCubeControl
      congr 1
      apply List.map_congr_left
      intro a _
      unfold f dyadicTermControl
      ring

end SPR.N7.EndpointCertificate
