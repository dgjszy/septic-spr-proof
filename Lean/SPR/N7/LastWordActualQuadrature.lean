import SPR.N7.LastWordSevenQuadrature

/-!
# The same seven signed heights give the two upper-contact fees

The original lower source contributes three actual reference residues.
The two upper rows insert the ordinary odd widths only at those same
two nodes. Exact Lagrange identities keep the negative infinity term
on the resulting quadratic form.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The two actual upper rows add their widths to the lower source. -/
noncomputable def lastWordUpperRow (a b : ℝ) (i : Fin 7) : ℝ :=
  (if i = 2 then a else 0) + (if i = 3 then b else 0)

/-- The original seven finite contact weights expressed by their common
height scaling. Both upper coefficients use the same reference. -/
noncomputable def lastWordHeightWeight (t : Fin 7 → ℝ) (p n : Fin 3 → ℝ)
    (a b κ : ℝ) (i : Fin 7) : ℝ :=
  ((∑ j, n j / (t i - p j)) - lastWordUpperRow a b i - κ) / nodeDenominator t i

/-- The three pole terms give the exact negative referenced atoms
after the seven-node Lagrange summation. -/
theorem lastWord_height_residue_sum {t : Fin 7 → ℝ} (ht : Function.Injective t)
    (p n : Fin 3 → ℝ) (hz : ∀ i j, p j ≠ t i) {P : ℝ[X]} (hP : P.natDegree ≤ 6) :
    ∑ i, (∑ j, n j / (t i - p j)) * P.eval (t i) / nodeDenominator t i =
      ∑ j, (-(n j / (nodeProduct t).eval (p j))) * P.eval (p j) := by
  calc
    _ = ∑ i, ∑ j, n j * (P.eval (t i) / ((t i - p j) * nodeDenominator t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ j, n j * (∑ i, P.eval (t i) / ((t i - p j) * nodeDenominator t i)) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [lastWord_seven_resolvent ht hP (fun i ↦ hz i j)]
      ring

/-- Exact decomposition of the original seven-height quadratic form. -/
theorem lastWord_height_quadrature {t : Fin 7 → ℝ} (ht : Function.Injective t)
    (p n : Fin 3 → ℝ) (hz : ∀ i j, p j ≠ t i) (a b κ : ℝ)
    {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    ∑ i, lastWordHeightWeight t p n a b κ i * (P.eval (t i)) ^ 2 =
      (∑ j, (-(n j / (nodeProduct t).eval (p j))) * (P.eval (p j)) ^ 2) -
        (a / nodeDenominator t 2) * (P.eval (t 2)) ^ 2 -
        (b / nodeDenominator t 3) * (P.eval (t 3)) ^ 2 - κ * (P.coeff 3) ^ 2 := by
  let R := P ^ 2
  have hR : R.natDegree ≤ 6 := by
    unfold R
    rw [natDegree_pow]
    omega
  have hC : R.coeff 6 = (P.coeff 3) ^ 2 := by
    unfold R
    rw [pow_two, pow_two, show (6 : ℕ) = 3 + 3 from rfl,
      coeff_mul_add_eq_of_natDegree_le hP hP]
  have hE (x : ℝ) : R.eval x = (P.eval x) ^ 2 := eval_pow _
  have hU :
      ∑ i, lastWordUpperRow a b i * R.eval (t i) / nodeDenominator t i =
        a * R.eval (t 2) / nodeDenominator t 2 + b * R.eval (t 3) / nodeDenominator t 3 := by
    unfold lastWordUpperRow
    simp only [add_mul, add_div, Finset.sum_add_distrib]
    simp only [ite_mul, ite_div, zero_mul, zero_div]
    simp
  simp_rw [← hE]
  calc
    _ = (∑ i, (∑ j, n j / (t i - p j)) * R.eval (t i) / nodeDenominator t i) -
        (∑ i, lastWordUpperRow a b i * R.eval (t i) / nodeDenominator t i) -
        κ * (∑ i, R.eval (t i) / nodeDenominator t i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold lastWordHeightWeight
      ring
    _ = _ := by
      rw [hU, lastWord_height_residue_sum ht p n hz hR, lastWord_seven_coefficient ht hR, hC]
      ring

/-- The actual signed heights pay a strictly positive quadratic test
which kills both terminal reference poles. -/
theorem lastWord_height_two_atom_gate {t : Fin 7 → ℝ} (ht : Function.Injective t)
    (p n : Fin 3 → ℝ) (hz : ∀ i j, p j ≠ t i) {a b κ : ℝ} (hκ : 0 ≤ κ)
    (hw : ∀ i, 0 < lastWordHeightWeight t p n a b κ i)
    {P : ℝ[X]} (hP : P.natDegree ≤ 3) (h₀ : P.eval (p 0) = 0) (h₂ : P.eval (p 2) = 0)
    (h₁ : P.eval (p 1) ≠ 0) :
    (n 1 / (nodeProduct t).eval (p 1)) * (P.eval (p 1)) ^ 2 <
      (-(a / nodeDenominator t 2)) * (P.eval (t 2)) ^ 2 +
        (-(b / nodeDenominator t 3)) * (P.eval (t 3)) ^ 2 := by
  have hn : ∃ i, P.eval (t i) ≠ 0 := by
    by_contra! h
    have hd := nodeProduct_dvd ht h
    have hZ : (nodeProduct t).natDegree = 7 := by rw [nodeProduct_degree, Fintype.card_fin]
    have hp : P = 0 := eq_zero_of_dvd_of_natDegree_lt hd (by omega)
    exact h₁ (by simp [hp])
  obtain ⟨i, hi⟩ := hn
  have hpos : 0 < ∑ i, lastWordHeightWeight t p n a b κ i * (P.eval (t i)) ^ 2 := by
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩
  rw [lastWord_height_quadrature ht p n hz a b κ hP, Fin.sum_univ_three, h₀, h₂] at hpos
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, add_zero] at hpos
  have hf := mul_nonneg hκ (sq_nonneg (P.coeff 3))
  linarith only [hpos, hf]

end SPR.N7
