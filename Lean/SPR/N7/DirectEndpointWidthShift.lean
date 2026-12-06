import SPR.N7.PhysicalLayouts

/-!
# The ordinary even width change for the direct last word

A cubic vanishing at both actual middle odd roots preserves
their upper-envelope margins. The same cubic increases all
three lower even readings while removing one of the two selected
ordinary coefficients.
-/

namespace SPR.N7

open Polynomial

/-- The two middle odd roots and an intermediate point define the
four exact ordinary coefficients of the width direction. -/
theorem directWidthDirection_coeff (k z e : ℝ) :
    let P := (X - C k) * (X - C z) * (X - C e)
    P.natDegree ≤ 3 ∧ P.coeff 0 = -(k * z * e) ∧
      P.coeff 1 = k * z + k * e + z * e ∧
      P.coeff 2 = -(k + z + e) ∧ P.coeff 3 = 1 := by
  let P := (X - C k) * (X - C z) * (X - C e)
  have hform : P = X ^ 3 - C (k + z + e) * X ^ 2 +
      C (k * z + k * e + z * e) * X - C (k * z * e) := by
    unfold P
    simp only [map_add, map_mul]
    ring
  change P.natDegree ≤ 3 ∧ P.coeff 0 = -(k * z * e) ∧
    P.coeff 1 = k * z + k * e + z * e ∧ P.coeff 2 = -(k + z + e) ∧ P.coeff 3 = 1
  rw [hform]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · compute_degree
  all_goals
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num

/-- The changed ordinary width has nonnegative coefficients and
kills one selected coefficient. Both middle-root values are fixed
and all three original lower even contacts retain their readings. -/
theorem directWidth_shift {W : ℝ[X]} {k m c z d : ℝ}
    (hk : 0 < k) (hkm : k < m) (hmc : m < c) (hcz : c < z) (hzd : z < d)
    (hW : W.natDegree ≤ 3) (hn : ∀ i, 0 ≤ W.coeff i)
    (h₀ : 0 < W.coeff 0) (h₂ : 0 < W.coeff 2) :
    ∃ V : ℝ[X], V.natDegree ≤ 3 ∧ (∀ i, 0 ≤ V.coeff i) ∧
      (V.coeff 0 = 0 ∨ V.coeff 2 = 0) ∧ V.eval 0 ≤ W.eval 0 ∧
      V.eval k = W.eval k ∧ V.eval z = W.eval z ∧
      W.eval m < V.eval m ∧ W.eval c < V.eval c ∧ W.eval d < V.eval d := by
  let e := (c + d) / 2
  let P := (X - C k) * (X - C z) * (X - C e)
  let p := k * z * e
  let q := k + z + e
  have hce : c < e := by unfold e; linarith only [hcz.trans hzd]
  have hed : e < d := by unfold e; linarith only [hcz.trans hzd]
  have hc := hk.trans (hkm.trans hmc)
  have hz := hc.trans hcz
  have he := hc.trans hce
  have hp : 0 < p := mul_pos (mul_pos hk hz) he
  have hq : 0 < q := add_pos (add_pos hk hz) he
  let δ := min (W.coeff 0 / p) (W.coeff 2 / q)
  let V := W + C δ * P
  have hδ : 0 < δ := lt_min (div_pos h₀ hp) (div_pos h₂ hq)
  obtain ⟨hP, hP₀, hP₁, hP₂, hP₃⟩ := directWidthDirection_coeff k z e
  have hdeg : V.natDegree ≤ 3 :=
    natDegree_add_le_of_degree_le hW ((natDegree_C_mul_le _ _).trans hP)
  have hcoef (i : ℕ) : V.coeff i = W.coeff i + δ * P.coeff i := by
    simp only [V, coeff_add, coeff_C_mul]
  have hV₀ : V.coeff 0 = W.coeff 0 - δ * p := by
    rw [hcoef, hP₀, mul_neg, sub_eq_add_neg]
  have hV₂ : V.coeff 2 = W.coeff 2 - δ * q := by
    rw [hcoef, hP₂, mul_neg, sub_eq_add_neg]
  have hδ₀ := (le_div_iff₀ hp).mp (min_le_left (W.coeff 0 / p) (W.coeff 2 / q))
  have hδ₂ := (le_div_iff₀ hq).mp (min_le_right (W.coeff 0 / p) (W.coeff 2 / q))
  change δ * p ≤ W.coeff 0 at hδ₀
  change δ * q ≤ W.coeff 2 at hδ₂
  have hnonneg (i : ℕ) : 0 ≤ V.coeff i := by
    match i with
    | 0 => rw [hV₀]; exact sub_nonneg.mpr hδ₀
    | 1 =>
      rw [hcoef, hP₁]
      exact add_nonneg (hn 1) (mul_nonneg hδ.le (add_nonneg
        (add_nonneg (mul_nonneg hk.le hz.le) (mul_nonneg hk.le he.le)) (mul_nonneg hz.le he.le)))
    | 2 => rw [hV₂]; exact sub_nonneg.mpr hδ₂
    | 3 =>
      rw [hcoef, hP₃, mul_one]
      exact add_nonneg (hn 3) hδ.le
    | i + 4 => rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))]
  have hface : V.coeff 0 = 0 ∨ V.coeff 2 = 0 := by
    rcases le_total (W.coeff 0 / p) (W.coeff 2 / q) with h | h
    · left
      rw [hV₀, show δ = W.coeff 0 / p from min_eq_left h, div_mul_cancel₀ _ hp.ne', sub_self]
    · right
      rw [hV₂, show δ = W.coeff 2 / q from min_eq_right h, div_mul_cancel₀ _ hq.ne', sub_self]
  have hval (t : ℝ) : V.eval t = W.eval t + δ * ((t - k) * (t - z) * (t - e)) := by
    simp only [V, P, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  refine ⟨V, hdeg, hnonneg, hface, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hV₀]
    exact sub_le_self _ (mul_nonneg hδ.le hp.le)
  · rw [hval]
    simp
  · rw [hval]
    simp
  · rw [hval]
    exact lt_add_of_pos_right _ (mul_pos hδ
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hkm)
        (sub_neg.mpr (hmc.trans hcz))) (sub_neg.mpr (hmc.trans hce))))
  · rw [hval]
    exact lt_add_of_pos_right _ (mul_pos hδ
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (hkm.trans hmc))
        (sub_neg.mpr hcz)) (sub_neg.mpr hce)))
  · rw [hval]
    exact lt_add_of_pos_right _ (mul_pos hδ (mul_pos
      (mul_pos (sub_pos.mpr (hkm.trans (hmc.trans (hcz.trans hzd)))) (sub_pos.mpr hzd))
      (sub_pos.mpr hed)))

end SPR.N7
