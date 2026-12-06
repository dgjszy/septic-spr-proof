import SPR.N7.SepticAxisGeometry

/-!
# Removing the linear ordinary odd width

The width direction vanishes at both actual middle even
roots. It increases the readings on both exterior sides
and removes the original positive linear term.
-/

namespace SPR.N7

open Polynomial

/-- A quadratic ordinary width with positive linear coefficient
can remove that term while fixing both middle reference values
and increasing values outside the middle interval. -/
theorem directOddWidth_shift {V : ℝ[X]} {h j : ℝ}
    (hh : 0 < h) (hj : h < j) (hd : V.natDegree ≤ 2)
    (hV : ∀ i, 0 ≤ V.coeff i) (h₁ : 0 < V.coeff 1) :
    ∃ W : ℝ[X], W.natDegree ≤ 2 ∧ (∀ i, 0 ≤ W.coeff i) ∧ W.coeff 1 = 0 ∧
      W.eval h = V.eval h ∧ W.eval j = V.eval j ∧
      ∀ t, t < h ∨ j < t → V.eval t < W.eval t := by
  let δ := V.coeff 1 / (h + j)
  let W := V + C δ * ((X - C h) * (X - C j))
  have hp : 0 < j := hh.trans hj
  have hsum := add_pos hh hp
  have hδ : 0 < δ := div_pos h₁ hsum
  have hD : δ * (h + j) = V.coeff 1 := div_mul_cancel₀ _ hsum.ne'
  have hf : (X - C h) * (X - C j) = X ^ 2 - C (h + j) * X + C (h * j) := by
    simp only [map_add, map_mul]
    ring
  have hWd : W.natDegree ≤ 2 := by
    unfold W
    compute_degree <;> omega
  have hread (t : ℝ) : W.eval t = V.eval t + δ * ((t - h) * (t - j)) := by
    simp only [W, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have hco₀ : W.coeff 0 = V.coeff 0 + δ * (h * j) := by
    unfold W
    rw [hf]
    norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  have hco₁ : W.coeff 1 = 0 := by
    unfold W
    rw [hf]
    norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    linarith only [hD]
  have hco₂ : W.coeff 2 = V.coeff 2 + δ := by
    unfold W
    rw [hf]
    norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  refine ⟨W, hWd, ?_, hco₁, ?_, ?_, ?_⟩
  · intro i
    match i with
    | 0 =>
      rw [hco₀]
      exact add_nonneg (hV 0) (mul_nonneg hδ.le (mul_nonneg hh.le hp.le))
    | 1 => rw [hco₁]
    | 2 =>
      rw [hco₂]
      exact add_nonneg (hV 2) hδ.le
    | i + 3 => rw [coeff_eq_zero_of_natDegree_lt (hWd.trans_lt (by omega))]
  · rw [hread]; simp
  · rw [hread]; simp
  · intro t ht
    rw [hread]
    apply lt_add_of_pos_right
    apply mul_pos hδ
    rcases ht with ht | ht
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans hj))
    · exact mul_pos (sub_pos.mpr (hj.trans ht)) (sub_pos.mpr ht)

end SPR.N7
