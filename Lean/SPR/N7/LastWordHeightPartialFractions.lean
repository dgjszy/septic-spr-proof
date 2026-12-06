import SPR.N7.LastWordActualQuadrature

/-!
# The original lower odd source supplies the exact height residues

The real reference has simple even roots and a strictly negative
cubic leading coefficient. The lower odd source gives the quotient
and its genuine residues. Adding the upper odd width at exactly the
two upper rows preserves the original height normalization.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The actual quotient has a nonnegative constant polynomial part. -/
theorem lastWord_source_partial_fractions {F H : ℝ[X]} {p : Fin 3 → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hp : Function.Injective p)
    (hF : F = C (-ρ) * nodeProduct p) (hH : H.natDegree ≤ 3) (hH₃ : H.coeff 3 ≤ 0) :
    let κ := H.coeff 3 / (-ρ)
    0 ≤ κ ∧ ∀ z : ℝ, F.eval z ≠ 0 →
      H.eval z / F.eval z = κ + ∑ i, residue F H p i / (z - p i) := by
  let κ := H.coeff 3 / (-ρ)
  have hF₀ : F ≠ 0 := by
    rw [hF]
    exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hρ.ne'))
      (nodeProduct_monic p).ne_zero
  have hFl : F.leadingCoeff = -ρ := by
    rw [hF, leadingCoeff_mul, leadingCoeff_C, (nodeProduct_monic p).leadingCoeff, mul_one]
  have hF' : F = C F.leadingCoeff * nodeProduct p := by rw [hFl]; exact hF
  have hdeg : H.natDegree ≤ Fintype.card (Fin 3) + 0 := by simpa using hH
  obtain ⟨Q, hQdeg, hQ⟩ := partialFraction_polynomial_of_degree hF₀ hp hF' hdeg
  have hQ₀ := eq_C_of_natDegree_le_zero hQdeg
  have hO (i : Fin 3) : (nodeOmit p i).natDegree = 2 := by
    rw [nodeOmit, natDegree_prod_of_monic (s := Finset.univ.erase i)
      (f := fun j ↦ X - C (p j)) (fun j _ ↦ monic_X_sub_C (p j))]
    simp
  have hF₃ : F.coeff 3 = -ρ := by
    have hdeg' : (nodeProduct p).natDegree = 3 := by simp [nodeProduct_degree]
    have hc : (nodeProduct p).coeff 3 = 1 :=
      (congrArg (nodeProduct p).coeff hdeg').symm.trans (nodeProduct_monic p).leadingCoeff
    rw [hF, coeff_C_mul, hc, mul_one]
  have hQread : Q.coeff 0 = κ := by
    have hread := congrArg (fun R : ℝ[X] ↦ R.coeff 3) hQ
    dsimp only at hread
    rw [coeff_add, finsetSum_coeff] at hread
    have hzero :
        (∑ i : Fin 3, (C (F.leadingCoeff * residue F H p i) * nodeOmit p i).coeff 3) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hO]; decide), mul_zero]
    rw [hzero, add_zero] at hread
    conv_rhs at hread => rw [hQ₀, coeff_mul_C, hF₃]
    apply (eq_div_iff (neg_ne_zero.mpr hρ.ne')).mpr
    simpa only [mul_comm] using hread.symm
  refine ⟨div_nonneg_of_nonpos hH₃ (neg_nonpos.mpr hρ.le), ?_⟩
  intro z hz
  rw [partialFraction_eval hF' hQ hz]
  conv_lhs => rw [hQ₀, eval_C, hQread]

/-- The actual alternating signed heights yield the genuine residue weights. -/
theorem lastWord_source_height_weights {F H V : ℝ[X]} {p : Fin 3 → ℝ}
    {t : Fin 7 → ℝ} {κ : ℝ}
    (hF : ∀ i, F.eval (t i) ≠ 0)
    (hpf : ∀ z : ℝ, F.eval z ≠ 0 →
      H.eval z / F.eval z = κ + ∑ j, residue F H p j / (z - p j))
    (hh : ∀ i, 0 < -((H.eval (t i) +
      (if i = 2 then V.eval (t 2) else 0) + (if i = 3 then V.eval (t 3) else 0)) /
        F.eval (t i)) / nodeDenominator t i) :
    let n := fun j ↦ -residue F H p j
    ∀ i, 0 < lastWordHeightWeight t p n
      (V.eval (t 2) / F.eval (t 2)) (V.eval (t 3) / F.eval (t 3)) κ i := by
  intro n i
  have h' := hh i
  rw [add_div, add_div, hpf (t i) (hF i)] at h'
  unfold lastWordHeightWeight lastWordUpperRow n
  rw [show (∑ j : Fin 3, (-residue F H p j) / (t i - p j)) =
      -(∑ j : Fin 3, residue F H p j / (t i - p j)) by
    simp only [neg_div, Finset.sum_neg_distrib]]
  convert h' using 2
  by_cases h₂ : i = 2 <;> by_cases h₃ : i = 3
  · subst i
    contradiction
  · subst i
    simp only [if_true, if_false, h₃, add_zero, zero_div]
    ring
  · subst i
    simp only [if_true, if_false, h₂, zero_add, zero_div, add_zero]
    ring
  · simp only [if_false, h₂, h₃, zero_add, zero_div, add_zero]
    ring

end SPR.N7
