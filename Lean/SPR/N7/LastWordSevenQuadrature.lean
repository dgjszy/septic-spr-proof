import SPR.General.FiniteContactMoment
import SPR.General.RadiusBound.PartialFractions

/-!
# Polynomial and resolvent quadrature on the original seven contacts

The common Lagrange denominators come from exactly the seven
finite nodes. Evaluating their partial fractions yields the
four-atom identity without a choice of interpolation weights.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The six-degree coefficient from the seven distinct contact nodes. -/
theorem lastWord_seven_coefficient {v : Fin 7 → ℝ} (hv : Function.Injective v)
    {P : ℝ[X]} (hp : P.natDegree ≤ 6) :
    ∑ i, P.eval (v i) / nodeDenominator v i = P.coeff 6 := by
  have hd : P.degree < (Finset.univ : Finset (Fin 7)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < 7 by omega))
  have h := Lagrange.coeff_eq_sum hv.injOn hd
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub, nodeDenominator] using h.symm

set_option maxHeartbeats 800000 in
/-- At any point off the seven-node support, the rational
Lagrange sum is one exact real polynomial quotient. -/
theorem lastWord_seven_resolvent {v : Fin 7 → ℝ} (hv : Function.Injective v)
    {P : ℝ[X]} (hp : P.natDegree ≤ 6) {z : ℝ} (hz : ∀ i, z ≠ v i) :
    ∑ i, P.eval (v i) / ((v i - z) * nodeDenominator v i) =
      -P.eval z / (nodeProduct v).eval z := by
  let Z := nodeProduct v
  have hZ₀ : Z ≠ 0 := (nodeProduct_monic v).ne_zero
  have hZdeg : Z.natDegree = 7 := by rw [nodeProduct_degree, Fintype.card_fin]
  have hZshape : Z = C Z.leadingCoeff * nodeProduct v := by
    rw [(nodeProduct_monic v).leadingCoeff, map_one, one_mul]
  have hzZ : Z.eval z ≠ 0 := by
    unfold Z
    rw [nodeProduct, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      simpa only [eval_sub, eval_C, eval_X] using sub_ne_zero.mpr (hz i)
  have hp' : P.natDegree ≤ Fintype.card (Fin 7) + 0 := by simp; omega
  obtain ⟨Q, _, hQ⟩ := partialFraction_polynomial_of_degree hZ₀ hv hZshape hp'
  have hN : (∑ i, C (Z.leadingCoeff * residue Z P v i) * nodeOmit v i).natDegree ≤ 6 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    unfold nodeOmit
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (v j))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hzero : Q = 0 := by
    by_contra hne
    let S := ∑ i, C (Z.leadingCoeff * residue Z P v i) * nodeOmit v i
    have hs : P - S = Z * Q := (eq_sub_iff_add_eq.mpr hQ.symm).symm
    have hd := natDegree_sub_le P S
    change S.natDegree ≤ 6 at hN
    rw [hs, natDegree_mul hZ₀ hne, hZdeg] at hd
    omega
  have he := partialFraction_eval hZshape hQ hzZ
  rw [hzero, eval_zero, zero_add] at he
  rw [neg_div, he, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hden : (nodeOmit v i).eval (v i) = nodeDenominator v i := by
    rw [eval_nodeOmit, nodeDenominator]
  have hre : residue Z P v i = P.eval (v i) / nodeDenominator v i := by
    rw [residue, derivative_at_node hZshape, hden, (nodeProduct_monic v).leadingCoeff, one_mul]
  rw [hre]
  field_simp [sub_ne_zero.mpr (hz i), sub_ne_zero.mpr (hz i).symm,
    nodeDenominator_ne_zero hv i]
  ring

/-- The exact Schur comparison on a cubic test vanishing at the
first and last reference nodes. -/
theorem lastWord_two_atom_gate {x b y c z A B η : ℝ}
    (hxb : x < b) (hby : b < y) (hyc : y < c) (hcz : c < z)
    (hA : 0 < A) (hB : 0 < B)
    (hgate : ∀ P : ℝ[X], P.natDegree ≤ 3 → P.eval x = 0 → P.eval z = 0 →
      P.eval y ≠ 0 → η * (P.eval y) ^ 2 < A * (P.eval b) ^ 2 + B * (P.eval c) ^ 2) :
    let α := ((y - x) * (z - y) * (c - y)) / ((b - x) * (z - b) * (c - b))
    let β := ((y - x) * (z - y) * (y - b)) / ((c - x) * (z - c) * (c - b))
    η * (α ^ 2 / A + β ^ 2 / B) < 1 := by
  let d₁ := (b - x) * (z - b) * (c - b)
  let d₂ := (c - x) * (z - c) * (c - b)
  let α := ((y - x) * (z - y) * (c - y)) / d₁
  let β := ((y - x) * (z - y) * (y - b)) / d₂
  have hd₁ : 0 < d₁ := mul_pos (mul_pos (sub_pos.mpr hxb)
    (sub_pos.mpr (hby.trans (hyc.trans hcz)))) (sub_pos.mpr (hby.trans hyc))
  have hd₂ : 0 < d₂ := mul_pos (mul_pos (sub_pos.mpr (hxb.trans (hby.trans hyc)))
    (sub_pos.mpr hcz)) (sub_pos.mpr (hby.trans hyc))
  have hα : 0 < α := div_pos (mul_pos (mul_pos (sub_pos.mpr (hxb.trans hby))
    (sub_pos.mpr (hyc.trans hcz))) (sub_pos.mpr hyc)) hd₁
  have hβ : 0 < β := div_pos (mul_pos (mul_pos (sub_pos.mpr (hxb.trans hby))
    (sub_pos.mpr (hyc.trans hcz))) (sub_pos.mpr hby)) hd₂
  let P : ℝ[X] := (X - C x) * (C z - X) *
    (C (α / (A * d₁)) * (C c - X) + C (β / (B * d₂)) * (X - C b))
  have hd : P.natDegree ≤ 3 := by unfold P; compute_degree
  have hx : P.eval x = 0 := by simp [P]
  have hz : P.eval z = 0 := by simp [P]
  have hb : P.eval b = α / A := by
    simp only [P, eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, mul_zero, add_zero]
    unfold d₁
    field_simp [hd₁.ne', hA.ne', (sub_pos.mpr hxb).ne',
      (sub_pos.mpr (hby.trans hyc)).ne', (sub_pos.mpr (hby.trans (hyc.trans hcz))).ne']
  have hc : P.eval c = β / B := by
    simp only [P, eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, mul_zero, zero_add]
    unfold d₂
    field_simp [hd₂.ne', hB.ne', (sub_pos.mpr (hxb.trans (hby.trans hyc))).ne',
      (sub_pos.mpr (hby.trans hyc)).ne', (sub_pos.mpr hcz).ne']
  have hy : P.eval y = α ^ 2 / A + β ^ 2 / B := by
    simp only [P, eval_mul, eval_sub, eval_add, eval_X, eval_C]
    have he₁ : α * d₁ = (y - x) * (z - y) * (c - y) := div_mul_cancel₀ _ hd₁.ne'
    have he₂ : β * d₂ = (y - x) * (z - y) * (y - b) := div_mul_cancel₀ _ hd₂.ne'
    field_simp [hA.ne', hB.ne', hd₁.ne', hd₂.ne']
    linear_combination -α * B * d₂ * he₁ - β * A * d₁ * he₂
  have hp : 0 < α ^ 2 / A + β ^ 2 / B := add_pos
    (div_pos (sq_pos_of_pos hα) hA) (div_pos (sq_pos_of_pos hβ) hB)
  have h := hgate P hd hx hz (hy.trans_ne hp.ne')
  rw [hy, hb, hc] at h
  have he : A * (α / A) ^ 2 + B * (β / B) ^ 2 = α ^ 2 / A + β ^ 2 / B := by
    field_simp [hA.ne', hB.ne'] <;> ring
  rw [he] at h
  apply lt_of_mul_lt_mul_right _ hp.le
  nlinarith only [h]

end SPR.N7
