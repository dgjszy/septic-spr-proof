import SPR.N7.EndpointCertificate.BernsteinChartTransform
import SPR.N7.EndpointCertificate.BernsteinDyadicArray

/-!
# Returning exact chart arrays to their ordinary polynomial

The dense chart array is just an exact finite reindexing of
the same integer coefficients. The triangle maps and removal
of a common first-coordinate power keep this interpretation.
-/

namespace SPR.N7.EndpointCertificate

/-- Convert the three degree ranges into ordinary integer terms. -/
def integerTensorTerms (deg : Index) (p : Index → ℤ) : List Term :=
  (List.range (deg.1 + 1)).flatMap fun i ↦
    (List.range (deg.2.1 + 1)).flatMap fun j ↦
      (List.range (deg.2.2 + 1)).map fun k ↦ ⟨(i, j, k), p (i, j, k)⟩

private theorem weighted_append_of_index (f : Index → ℝ) (p q : List Term) :
    weighted f (p ++ q) = weighted f p + weighted f q := by
  simp [weighted, List.map_append, List.sum_append]

private theorem weighted_flatMap {α : Type*} (f : Index → ℝ) (L : List α) (p : α → List Term) :
    weighted f (L.flatMap p) = (L.map fun a ↦ weighted f (p a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [weighted_append_of_index, ih]

private theorem chartRealRangeSum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Dense and sparse power interpretations of the same integer table agree. -/
theorem integerTensorTerms_eval (deg : Index) (p : Index → ℤ) (x y z : ℝ) :
    (PowerBasis.mk (integerTensorTerms deg p)).eval x y z = integerTensorEval deg p x y z := by
  simp only [PowerBasis.eval, integerTensorTerms, integerTensorEval, weighted_flatMap]
  simp_rw [chartRealRangeSum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [weighted, List.map_map, Function.comp_def, Rat.cast_intCast, chartRealRangeSum]

/-- The coordinate evaluations used in the rectangular cells. -/
def sparseTensor (deg : Index) (p : PowerBasis) : Index → ℤ := integerCoefficient p.trim.terms

private theorem tensorWeights_real {deg : Index} (p : List Term) (f : Index → ℝ)
    (hd : ∀ a ∈ p, a.index.1 ≤ deg.1 ∧ a.index.2.1 ≤ deg.2.1 ∧ a.index.2.2 ≤ deg.2.2)
    (hZ : ∀ a ∈ p, a.coeff.den = 1) :
    ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.2.1 + 1),
      ∑ k ∈ Finset.range (deg.2.2 + 1), (integerCoefficient p (i, j, k) : ℝ) * f (i, j, k) =
      weighted f p := by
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
    have hc : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (hZ a List.mem_cons_self)
    have hcons (q : Index) : integerCoefficient (a :: p) q =
        (if a.index = q then a.coeff.num else 0) + integerCoefficient p q := rfl
    simp only [hcons, weighted_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ih (fun b hb ↦ hd b (List.mem_cons_of_mem a hb))
      (fun b hb ↦ hZ b (List.mem_cons_of_mem a hb))]
    congr 1
    have expand (i j k : ℕ) :
        (↑((if a.index = (i, j, k) then a.coeff.num else 0) : ℤ) : ℝ) * f (i, j, k) =
          if a.index.1 = i then if a.index.2.1 = j then if a.index.2.2 = k
            then (a.coeff : ℝ) * f (i, j, k) else 0 else 0 else 0 := by
      have he : a.index = (i, j, k) ↔
          a.index.1 = i ∧ a.index.2.1 = j ∧ a.index.2.2 = k := by
        exact ⟨fun e ↦ ⟨congrArg Prod.fst e, congrArg (fun z : Index ↦ z.2.1) e,
          congrArg (fun z : Index ↦ z.2.2) e⟩,
          fun e ↦ Prod.ext e.1 (Prod.ext e.2.1 e.2.2)⟩
      by_cases h₁ : a.index.1 = i <;> by_cases h₂ : a.index.2.1 = j <;>
        by_cases h₃ : a.index.2.2 = k <;> simp [hc, he, h₁, h₂, h₃]
    simp_rw [expand]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, hi, hj, hk]

/-- Bounded integer input terms and their dense table have the same
ordinary real evaluation. -/
theorem sparseTensor_eval {deg : Index} {p : PowerBasis}
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true) (hZ : integerPowerBasis p = true)
    (x y z : ℝ) : integerTensorEval deg (sparseTensor deg p) x y z = p.eval x y z := by
  rw [← p.eval_trim]
  exact tensorWeights_real p.trim.terms _ (fun a ha ↦ decide_eq_true_eq.mp
    ((List.all_eq_true.mp hd) a ha)) (fun a ha ↦ decide_eq_true_eq.mp ((List.all_eq_true.mp hZ) a ha))

/-- The two possible triangular substitutions have distinct and
exactly known reindexed ordinary powers. -/
def chartTriangle (second : Bool) (a : Term) : Term :=
  ⟨(a.index.1 + a.index.2.1, (if second then a.index.1 else a.index.2.1), a.index.2.2), a.coeff⟩

/-- The triangle maps compose with the two true physical coordinates. -/
theorem chartTriangle_eval (second : Bool) (p : PowerBasis) (x y z : ℝ) :
    (PowerBasis.mk (p.terms.map (chartTriangle second))).eval x y z =
      p.eval (if second then x * y else x) (if second then x else x * y) z := by
  unfold PowerBasis.eval
  simp only [weighted, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  cases second <;>
    simp only [chartTriangle, PowerBasis.power, pow_add, mul_pow, Function.comp_def,
      Bool.false_eq_true, if_false, if_true, Prod.fst, Prod.snd] <;> ring

/-- Remove the tested common first-coordinate power from each term. -/
def shiftFirstDown (m : ℕ) (p : PowerBasis) : PowerBasis :=
  ⟨p.terms.map fun a ↦ ⟨(a.index.1 - m, a.index.2), a.coeff⟩⟩

/-- Removing a common power preserves the real evaluation up
to exactly that positive factor at a physical open point. -/
theorem shiftFirstDown_eval (m : ℕ) (p : PowerBasis)
    (h : ∀ a ∈ p.terms, m ≤ a.index.1) (x y z : ℝ) :
    x ^ m * (shiftFirstDown m p).eval x y z = p.eval x y z := by
  unfold shiftFirstDown PowerBasis.eval weighted
  simp only [List.map_map]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro a ha
  have he : x ^ a.index.1 = x ^ m * x ^ (a.index.1 - m) := by
    rw [← pow_add, Nat.add_sub_cancel' (h a ha)]
  simp only [Function.comp_def, PowerBasis.power, he]
  ring

end SPR.N7.EndpointCertificate
