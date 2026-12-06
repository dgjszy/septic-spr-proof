import Mathlib

/-!
# Algebraic partial fractions at distinct real nodes

The residual after interpolation is divisible by the complete product
of the linear factors. This gives the polynomial part and produces the
residue denominator as an actual derivative of the original polynomial.
-/
namespace SPR.General.RadiusBound

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The product of all distinct node factors. -/
def nodeProduct (x : ι → K) : K[X] := ∏ i, (X-C (x i))

/-- Omit the factor at the specified node. -/
def nodeOmit (x : ι → K) (i : ι) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (X-C (x j))

theorem nodeProduct_monic (x : ι → K) : (nodeProduct x).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem nodeProduct_degree (x : ι → K) : (nodeProduct x).natDegree = Fintype.card ι := by
  rw [nodeProduct, natDegree_prod_of_monic (s := Finset.univ)
    (f := fun i ↦ X-C (x i)) (fun i _ ↦ monic_X_sub_C (x i))]
  simp

theorem nodeOmit_factor (x : ι → K) (i : ι) :
    (X-C (x i))*nodeOmit x i = nodeProduct x := by
  exact Finset.mul_prod_erase _ (fun j ↦ X-C (x j)) (Finset.mem_univ i)

theorem nodeOmit_degree_le (x : ι → K) (i : ι) :
    (nodeOmit x i).natDegree ≤ Fintype.card ι := by
  rw [nodeOmit, natDegree_prod_of_monic (s := Finset.univ.erase i)
    (f := fun j ↦ X-C (x j)) (fun j _ ↦ monic_X_sub_C (x j))]
  simpa using Finset.card_le_card (Finset.erase_subset _ _)

theorem eval_nodeProduct (x : ι → K) (z : K) :
    (nodeProduct x).eval z = ∏ i, (z-x i) := by simp [nodeProduct, eval_prod]

theorem eval_nodeOmit (x : ι → K) (z : K) (i : ι) :
    (nodeOmit x i).eval z = ∏ j ∈ Finset.univ.erase i, (z-x j) := by simp [nodeOmit, eval_prod]

theorem nodeOmit_eval_ne_zero {x : ι → K} (hx : Function.Injective x) (i : ι) :
    (nodeOmit x i).eval (x i) ≠ 0 := by
  rw [eval_nodeOmit]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he ↦ Finset.ne_of_mem_erase hj (hx he).symm)

theorem eval_nodeOmit_other {x : ι → K} {i j : ι} (h : i ≠ j) :
    (nodeOmit x i).eval (x j) = 0 := by
  rw [eval_nodeOmit]
  apply Finset.prod_eq_zero (i := j) (by simp [Ne.symm h])
  exact sub_self _

/-- At a node the derivative is the omitted-factor polynomial times the leading coefficient. -/
theorem derivative_at_node {A : K[X]} {x : ι → K}
    (hA : A = C A.leadingCoeff * nodeProduct x) (i : ι) :
    A.derivative.eval (x i) = A.leadingCoeff * (nodeOmit x i).eval (x i) := by
  conv_lhs => rw [hA, ← nodeOmit_factor x i]
  simp [derivative_mul]

/-- Distinct root factors divide every polynomial that vanishes at all their nodes. -/
theorem nodeProduct_dvd {x : ι → K} (hx : Function.Injective x) {P : K[X]}
    (h : ∀ i, P.eval (x i) = 0) : nodeProduct x ∣ P := by
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (fun e ↦ hij (hx e))).isUnit
  · intro i
    exact dvd_iff_isRoot.mpr (h i)

/-- The original residue at a simple node. -/
def residue (A B : K[X]) (x : ι → K) (i : ι) : K :=
  B.eval (x i) / A.derivative.eval (x i)

/-- Exact polynomial identity underlying partial fractions, with a bound on the polynomial part. -/
theorem partialFraction_polynomial_of_degree {A B : K[X]} (hA0 : A ≠ 0)
    {x : ι → K} (hx : Function.Injective x)
    (hA : A = C A.leadingCoeff * nodeProduct x)
    {k : ℕ} (hdeg : B.natDegree ≤ Fintype.card ι + k) :
    ∃ Q : K[X], Q.natDegree ≤ k ∧
      B = A*Q + ∑ i, C (A.leadingCoeff*residue A B x i)*nodeOmit x i := by
  classical
  let N : K[X] := ∑ i, C (A.leadingCoeff*residue A B x i)*nodeOmit x i
  have hLC : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  have hN (i : ι) : N.eval (x i) = B.eval (x i) := by
    unfold N
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, residue, derivative_at_node hA]
      field_simp [hLC, nodeOmit_eval_ne_zero hx i]
    · intro j _ hj
      rw [eval_mul, eval_nodeOmit_other hj, mul_zero]
    · simp
  obtain ⟨R, hR⟩ := nodeProduct_dvd hx
    (P := B-N) (fun i ↦ by rw [eval_sub, hN, sub_self])
  let Q := C A.leadingCoeff⁻¹ * R
  have hAQ : A*Q = B-N := by
    rw [hR]
    calc
      _ = (C A.leadingCoeff * C A.leadingCoeff⁻¹) * (nodeProduct x * R) := by
        conv_lhs => rw [hA]
        dsimp only [Q]
        ring
      _ = _ := by rw [← C_mul, mul_inv_cancel₀ hLC, map_one, one_mul]
  have hEq : B = A*Q + N := by rw [hAQ, sub_add_cancel]
  have hNdeg : N.natDegree ≤ Fintype.card ι := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (nodeOmit_degree_le x i)
  have hAdeg : A.natDegree = Fintype.card ι := by
    calc
      _ = (C A.leadingCoeff * nodeProduct x).natDegree := congrArg natDegree hA
      _ = Fintype.card ι := by rw [natDegree_C_mul hLC, nodeProduct_degree]
  refine ⟨Q, ?_, hEq⟩
  by_cases hQ : Q = 0
  · simp [hQ]
  have hQdeg := natDegree_sub_le B N
  rw [← hAQ, natDegree_mul hA0 hQ, hAdeg] at hQdeg
  exact Nat.le_of_add_le_add_left (hQdeg.trans (max_le hdeg (by omega)))


/-- The polynomial part is affine when the numerator exceeds the denominator's degree
by at most one. -/
theorem partialFraction_polynomial {A B : K[X]} (hA0 : A ≠ 0)
    {x : ι → K} (hx : Function.Injective x)
    (hA : A = C A.leadingCoeff * nodeProduct x)
    (hdeg : B.natDegree ≤ Fintype.card ι + 1) :
    ∃ Q : K[X], Q.natDegree ≤ 1 ∧
      B = A*Q + ∑ i, C (A.leadingCoeff*residue A B x i)*nodeOmit x i :=
  partialFraction_polynomial_of_degree hA0 hx hA hdeg

/-- Dividing the preceding polynomial identity recovers the genuine rational quotient. -/
theorem partialFraction_eval {A B Q : K[X]} {x : ι → K}
    (hA : A = C A.leadingCoeff * nodeProduct x)
    (hQ : B = A * Q + ∑ i, C (A.leadingCoeff * residue A B x i) * nodeOmit x i)
    {z : K} (hz : A.eval z ≠ 0) :
    B.eval z/A.eval z = Q.eval z + ∑ i, residue A B x i/(z-x i) := by
  have hLC : A.leadingCoeff ≠ 0 := by
    intro he
    have h := leadingCoeff_eq_zero.mp he
    simp [h] at hz
  conv_lhs => rw [hQ]
  rw [eval_add, eval_mul, add_div, mul_div_cancel_left₀ _ hz,
    eval_finsetSum, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : z-x i ≠ 0 := by
    intro h
    have hv : (nodeProduct x).eval z = 0 := by
      rw [← nodeOmit_factor x i, eval_mul, eval_sub, eval_X, eval_C, h, zero_mul]
    have ha := congrArg (eval z) hA
    simp [hv] at ha
    exact hz ha
  have he : A.eval z = A.leadingCoeff*(z-x i)*(nodeOmit x i).eval z := by
    conv_lhs => rw [hA, ← nodeOmit_factor x i]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [eval_mul, eval_C]
  apply (div_eq_div_iff hz hi).2
  rw [he]
  ring

end
end SPR.General.RadiusBound
