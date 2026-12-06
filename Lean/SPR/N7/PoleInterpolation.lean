import SPR.General.RadiusBound.PartialFractions
import SPR.N7.PoleExchange

/-!
# Polynomial ratios and the source-root exchange

The pole sum is the proper part of a polynomial ratio. For equal
degrees the remaining constant is the ratio of leading coefficients.
This allows the two exchanges to be used without assuming an extension
of the original coefficient box.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

private theorem nodeOmit_degree_lt {ι : Type*} [DecidableEq ι] [Fintype ι]
    (x : ι → ℝ) (i : ι) : (nodeOmit x i).natDegree < Fintype.card ι := by
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [nodeOmit, natDegree_prod_of_monic (s := Finset.univ.erase i)
    (f := fun j ↦ X - C (x j)) (fun j _ ↦ monic_X_sub_C (x j)),
    Finset.sum_congr rfl (fun j _ ↦ natDegree_X_sub_C (x j)), Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

/-- When the numerator's degree is at most the denominator's degree,
the ratio is its leading ratio plus the sum of its simple-pole terms.
The top coefficient of the numerator may vanish. -/
theorem eval_div_eq_topCoeff_add_poleSum {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : Function.Injective p) {A B : ℝ[X]} (hA0 : A ≠ 0)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hB : B.natDegree ≤ Fintype.card ι)
    {t : ℝ} (ht : A.eval t ≠ 0) :
    B.eval t / A.eval t = B.coeff (Fintype.card ι) / A.leadingCoeff +
      poleSum p (residue A B p) t := by
  classical
  obtain ⟨Q, hQ, hdecomp⟩ := partialFraction_polynomial_of_degree hA0 hp hA
    (k := 0) (by simpa using hB)
  have hconst := eq_C_of_natDegree_le_zero hQ
  have hAdeg : A.natDegree = Fintype.card ι := by
    conv_lhs => rw [hA]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hA0), nodeProduct_degree]
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (Fintype.card ι)) hdecomp
  change B.coeff _ = (A * Q + ∑ i, C (A.leadingCoeff * residue A B p i) * nodeOmit p i).coeff _
    at hcoeff
  have hterms (i : ι) :
      (C (A.leadingCoeff * residue A B p i) * nodeOmit p i).coeff (Fintype.card ι) = 0 := by
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (nodeOmit_degree_lt p i), mul_zero]
  rw [coeff_add, finsetSum_coeff, hconst, coeff_mul_C, ← hAdeg, coeff_natDegree] at hcoeff
  simp only [hAdeg, hterms, Finset.sum_const_zero, add_zero] at hcoeff
  have hratio : B.coeff (Fintype.card ι) / A.leadingCoeff = Q.coeff 0 := by
    rw [hcoeff, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hA0)]
  rw [partialFraction_eval hA hdecomp ht, hratio, show Q.eval t = Q.coeff 0 by
    conv_lhs => rw [hconst]
    rw [eval_C]]
  rfl

/-- For a proper ratio the polynomial part vanishes. -/
theorem eval_div_eq_poleSum {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : Function.Injective p) {A B : ℝ[X]} (hA0 : A ≠ 0)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hB : B.natDegree < Fintype.card ι)
    {t : ℝ} (ht : A.eval t ≠ 0) : B.eval t / A.eval t = poleSum p (residue A B p) t := by
  rw [eval_div_eq_topCoeff_add_poleSum hp hA0 hA hB.le ht, coeff_eq_zero_of_natDegree_lt hB,
    zero_div, zero_add]

/-- The secant of a quotient with affine polynomial part keeps its leading
slope and subtracts the residues divided by the two pole distances. -/
theorem secant_eval_div_eq_slope_sub_residues {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : Function.Injective p) {A B : ℝ[X]} (hA0 : A ≠ 0)
    (hA : A = C A.leadingCoeff * nodeProduct p)
    (hB : B.natDegree ≤ Fintype.card ι + 1) {x y : ℝ}
    (hx : A.eval x ≠ 0) (hy : A.eval y ≠ 0) (hxy : x ≠ y)
    (hxp : ∀ i, x ≠ p i) (hyp : ∀ i, y ≠ p i) :
    (B.eval y / A.eval y - B.eval x / A.eval x) / (y - x) =
      B.coeff (Fintype.card ι + 1) / A.leadingCoeff -
        ∑ i, residue A B p i / ((x - p i) * (y - p i)) := by
  classical
  obtain ⟨Q, hQ, hdec⟩ := partialFraction_polynomial hA0 hp hA hB
  have hform := eq_X_add_C_of_natDegree_le_one hQ
  have hAdeg : A.natDegree = Fintype.card ι := by
    conv_lhs => rw [hA]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hA0), nodeProduct_degree]
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (Fintype.card ι + 1)) hdec
  have hterms (i : ι) :
      (C (A.leadingCoeff * residue A B p i) * nodeOmit p i).coeff (Fintype.card ι + 1) = 0 := by
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((nodeOmit_degree_lt p i).trans
      (Nat.lt_succ_self _)), mul_zero]
  simp only [coeff_add, finsetSum_coeff, hterms, Finset.sum_const_zero, add_zero] at hcoeff
  have hlead : B.coeff (Fintype.card ι + 1) = A.leadingCoeff * Q.coeff 1 := by
    rw [hcoeff]
    conv_lhs =>
      rw [hform, mul_add, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul_C,
        ← hAdeg, coeff_natDegree, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
        add_zero]
  have hslope : B.coeff (Fintype.card ι + 1) / A.leadingCoeff = Q.coeff 1 := by
    rw [hlead, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hA0)]
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  rw [partialFraction_eval hA hdec hy, partialFraction_eval hA hdec hx, hslope,
    div_eq_iff hd]
  have hQeval (t : ℝ) : Q.eval t = Q.coeff 1 * t + Q.coeff 0 := by
    conv_lhs => rw [hform]
    simp
  have hsum : (∑ i, residue A B p i / (y - p i)) - (∑ i, residue A B p i / (x - p i)) =
      -((∑ i, residue A B p i / ((x - p i) * (y - p i))) * (y - x)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [sub_ne_zero.mpr (hxp i), sub_ne_zero.mpr (hyp i)]
    ring
  rw [hQeval y, hQeval x]
  linear_combination hsum

/-- Separate the residues of a product denominator into its two disjoint sets of roots. -/
theorem eval_div_mul_eq_topCoeff_add_poleSums {ι κ : Type*} [Fintype ι]
    [Fintype κ] {p : ι → ℝ} {q : κ → ℝ}
    (hp : Function.Injective p) (hq : Function.Injective q) (hd : ∀ i j, p i ≠ q j)
    {A F Q : ℝ[X]} (hA0 : A ≠ 0) (hF0 : F ≠ 0)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hF : F = C F.leadingCoeff * nodeProduct q)
    (hQ : Q.natDegree ≤ Fintype.card ι + Fintype.card κ)
    {t : ℝ} (htA : A.eval t ≠ 0) (htF : F.eval t ≠ 0) :
    Q.eval t / (A.eval t * F.eval t) = Q.coeff (Fintype.card ι + Fintype.card κ) /
      (A.leadingCoeff * F.leadingCoeff) +
      poleSum p (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * F.eval (p i))) t +
      poleSum q (fun j ↦ Q.eval (q j) / (A.eval (q j) * F.derivative.eval (q j))) t := by
  classical
  let x : ι ⊕ κ → ℝ := Sum.elim p q
  have hx : Function.Injective x := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (hp h)
    · exact ((hd i j) h).elim
    · exact ((hd j i) h.symm).elim
    · exact congrArg Sum.inr (hq h)
  have hprod : nodeProduct x = nodeProduct p * nodeProduct q := by
    simp [x, nodeProduct, Fintype.prod_sum_type]
  have hprodA : A * F = C (A * F).leadingCoeff * nodeProduct x := by
    rw [leadingCoeff_mul, C_mul, hprod]
    conv_lhs => rw [hA, hF]
    ring
  have hAp (i : ι) : A.eval (p i) = 0 := by
    conv_lhs => rw [hA, ← nodeOmit_factor p i]
    simp
  have hFq (j : κ) : F.eval (q j) = 0 := by
    conv_lhs => rw [hF, ← nodeOmit_factor q j]
    simp
  have hnt : Q.natDegree ≤ Fintype.card (ι ⊕ κ) := by simpa using hQ
  have hte : (A * F).eval t ≠ 0 := by rw [eval_mul]; exact mul_ne_zero htA htF
  have he := eval_div_eq_topCoeff_add_poleSum hx (mul_ne_zero hA0 hF0) hprodA hnt hte
  rw [eval_mul, Fintype.card_sum, leadingCoeff_mul] at he
  rw [he, poleSum, Fintype.sum_sum_type, ← add_assoc]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [residue, x, derivative_mul, eval_add, eval_mul, hAp]
  · apply Finset.sum_congr rfl
    intro j _
    simp [residue, x, derivative_mul, eval_add, eval_mul, hFq]

/-- The product partial fractions when the leading ratio is one. -/
theorem eval_div_mul_eq_one_add_poleSums {ι κ : Type*} [Fintype ι]
    [Fintype κ] {p : ι → ℝ} {q : κ → ℝ}
    (hp : Function.Injective p) (hq : Function.Injective q) (hd : ∀ i j, p i ≠ q j)
    {A F Q : ℝ[X]} (hA0 : A ≠ 0) (hF0 : F ≠ 0)
    (hA : A = C A.leadingCoeff * nodeProduct p) (hF : F = C F.leadingCoeff * nodeProduct q)
    (hQ : Q.natDegree ≤ Fintype.card ι + Fintype.card κ)
    (hc : Q.coeff (Fintype.card ι + Fintype.card κ) = A.leadingCoeff * F.leadingCoeff)
    {t : ℝ} (htA : A.eval t ≠ 0) (htF : F.eval t ≠ 0) :
    Q.eval t / (A.eval t * F.eval t) = 1 +
      poleSum p (fun i ↦ Q.eval (p i) / (A.derivative.eval (p i) * F.eval (p i))) t +
      poleSum q (fun j ↦ Q.eval (q j) / (A.eval (q j) * F.derivative.eval (q j))) t := by
  rw [eval_div_mul_eq_topCoeff_add_poleSums hp hq hd hA0 hF0 hA hF hQ htA htF, hc,
    div_self (mul_ne_zero (leadingCoeff_ne_zero.mpr hA0) (leadingCoeff_ne_zero.mpr hF0))]

end SPR.N7
