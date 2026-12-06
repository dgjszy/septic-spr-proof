import SPR.N7.DirectFiveReducedChart
import SPR.N7.DirectFiveMiddleCoefficient

/-!
# Excluding a positive double root in the reduced residual

If the double root precedes the first reference pole, the chord cost
has the opposite sign. In the only other possible window, the exact
ordinary width has strictly negative linear coefficient.
-/

namespace SPR.N7.DirectFiveGeometry.ReducedChart

open Polynomial Set SPR.General.RadiusBound

private theorem sourceTriple_degree (x y z : ℝ) : (sourceTriple x y z).natDegree = 3 := by
  rw [sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num), nodeProduct_degree]
  decide

private theorem sourceTriple_top (x y z : ℝ) : (sourceTriple x y z).coeff 3 = -1 := by
  have hd := sourceTriple_degree x y z
  calc
    _ = (sourceTriple x y z).coeff (sourceTriple x y z).natDegree :=
      congrArg (sourceTriple x y z).coeff hd.symm
    _ = -1 := by rw [coeff_natDegree, sourceTriple_lc]

set_option maxHeartbeats 1200000 in
-- The same exact polynomial factorization is evaluated in the two possible root windows.
/-- A positive double root of the reduced quadratic is incompatible
with the ordinary width and the strict chord cost. -/
theorem positive_double_root_impossible {F : DirectFiveGeometry} {w : ℝ}
    (E : F.ReducedChart w) {x : ℝ} (hx : 0 < x) (hshape : E.H = (X - C x) ^ 2) :
    False := by
  let U := E.upper
  let V := E.width
  let D := E.reference
  let A := F.jets.doubleContact
  let L := sourceTriple x F.a F.b
  have h₁v := E.first_gap.2.trans F.upper_order
  have h₁a := h₁v.trans F.contact_gap
  have h₂v := E.second_gap.1
  have h₂a := E.second_gap.2
  have h₃b := E.last_gap.1
  have h₃w := E.last_gap.2
  have h₁₂ := h₁v.trans h₂v
  have h₂₃ := h₂a.trans (F.lower_order.trans h₃b)
  have h₃v := F.contact_gap.trans (F.lower_order.trans h₃b)
  have h₂w := h₂₃.trans h₃w
  have hA (t : ℝ) : A.eval t = (t - F.a) * (t - F.b) := by
    simp only [A, DirectFiveJets.doubleContact, jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_X, eval_C]
  have hL (t : ℝ) : L.eval t = (x - t) * A.eval t := by
    rw [show L = sourceTriple x F.a F.b by rfl, sourceTriple_eval, hA]
    ring
  have hLsq : L ^ 2 = A ^ 2 * (X - C x) ^ 2 := by
    apply Polynomial.funext
    intro t
    rw [eval_pow, hL, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have hSpec : (U + L) * (U - L) = D * V := by
    have h := E.spectrum_difference
    rw [hshape, ← hLsq] at h
    change U ^ 2 - D * V = L ^ 2 at h
    linear_combination h
  have hU₁ : 0 < U.eval E.c₁ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos (sub_pos.mpr E.first_gap.2) (sub_pos.mpr h₁v))
      (sub_pos.mpr ((h₁₂.trans h₂₃).trans h₃w))
  have hU₂ : 0 < U.eval E.c₂ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans h₂v))
      (sub_neg.mpr h₂v)) (sub_pos.mpr h₂w)
  have hU₃ : 0 < U.eval E.c₃ := by
    rw [show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans h₃v))
      (sub_neg.mpr h₃v)) (sub_pos.mpr h₃w)
  have apos {t : ℝ} (ht : t < F.a) : 0 < A.eval t := by
    rw [hA]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans F.lower_order))
  have hA₃ : 0 < A.eval E.c₃ := by
    rw [hA]
    exact mul_pos (sub_pos.mpr (F.lower_order.trans h₃b)) (sub_pos.mpr h₃b)
  have hD (t : ℝ) : D.eval t = (E.c₁ - t) * (E.c₂ - t) * (E.c₃ - t) :=
    sourceTriple_eval _ _ _ _
  have hD₁ : D.eval E.c₁ = 0 := by simp [hD]
  have hD₂ : D.eval E.c₂ = 0 := by simp [hD]
  have hD₃ : D.eval E.c₃ = 0 := by simp [hD]
  have hDn : D ≠ 0 := leadingCoeff_ne_zero.mp (by
    change (sourceTriple E.c₁ E.c₂ E.c₃).leadingCoeff ≠ 0
    rw [sourceTriple_lc]
    norm_num)
  have heq {t : ℝ} (ht : D.eval t = 0) : (U.eval t) ^ 2 = (L.eval t) ^ 2 := by
    have he := congrArg (eval t) hSpec
    simp only [eval_mul, eval_add, eval_sub, ht, zero_mul] at he
    linear_combination he
  have hsum {t : ℝ} (ht : x < t) (hU : 0 < U.eval t) (hA' : 0 < A.eval t)
      (hzero : D.eval t = 0) : (U + L).eval t = 0 := by
    have hL' : L.eval t < 0 := by
      rw [hL]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) hA'
    rw [eval_add]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq hzero) with h | h
    · rw [h] at hU
      exact (hL'.not_gt hU).elim
    · rw [h, neg_add_cancel]
  have hdiff {t : ℝ} (ht : t < x) (hU : 0 < U.eval t) (hA' : 0 < A.eval t)
      (hzero : D.eval t = 0) : (U - L).eval t = 0 := by
    have hL' : 0 < L.eval t := by
      rw [hL]
      exact mul_pos (sub_pos.mpr ht) hA'
    rw [eval_sub]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq hzero) with h | h
    · exact sub_eq_zero.mpr h
    · rw [h] at hU
      exact ((neg_neg_of_pos hL').not_gt hU).elim
  have hcD := sourceTriple_top E.c₁ E.c₂ E.c₃
  have hcU := sourceTriple_top F.u F.v w
  have hcL := sourceTriple_top x F.a F.b
  have hdD := sourceTriple_degree E.c₁ E.c₂ E.c₃
  have hdU := sourceTriple_degree F.u F.v w
  have hdL := sourceTriple_degree x F.a F.b
  by_cases hx₁ : x < E.c₁
  · have hsc : U + L = C 2 * D := by
      apply sub_eq_zero.mp
      let p : Fin 3 → ℝ := ![E.c₁, E.c₂, E.c₃]
      have hp : StrictMono p := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
        · exact h₁₂
        · exact h₁₂.trans h₂₃
        · exact h₂₃
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hp.injective
      · have hs {t : ℝ} (h₀ : (U + L).eval t = 0) (h₁ : D.eval t = 0) :
            (U + L - C 2 * D).eval t = 0 := by
          rw [eval_sub, eval_mul, h₀, h₁, mul_zero, sub_zero]
        intro i
        fin_cases i
        · exact hs (hsum hx₁ hU₁ (apos h₁a) hD₁) hD₁
        · exact hs (hsum (hx₁.trans h₁₂) hU₂ (apos h₂a) hD₂) hD₂
        · exact hs (hsum (hx₁.trans (h₁₂.trans h₂₃)) hU₃ hA₃ hD₃) hD₃
      · change (U + L - C 2 * D).natDegree < 3
        apply (natDegree_le_pred ?_ ?_).trans_lt (by decide : 3 - 1 < 3)
        · exact (natDegree_sub_le _ _).trans (max_le
            (natDegree_add_le_of_degree_le hdU.le hdL.le) ((natDegree_C_mul_le _ _).trans hdD.le))
        · rw [coeff_sub, coeff_add, coeff_C_mul]
          change (sourceTriple F.u F.v w).coeff 3 + (sourceTriple x F.a F.b).coeff 3 -
            2 * (sourceTriple E.c₁ E.c₂ E.c₃).coeff 3 = _
          rw [hcU, hcL, hcD]
          norm_num
    have hV : V = C 2 * (U - L) := by
      apply mul_left_cancel₀ hDn
      rw [← hSpec, hsc]
      ring
    have hprice (t : ℝ) (ht : F.v < t) (hLt : L.eval t = 0) :
        V.eval t / F.earlyProduct t = 2 * (w - t) := by
      rw [hV, eval_mul, eval_C, eval_sub, hLt, sub_zero,
        show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
      unfold earlyProduct
      field_simp [sub_ne_zero.mpr (F.upper_order.trans ht).ne', sub_ne_zero.mpr ht.ne']
      ring
    have hVa := hprice F.a F.contact_gap (by simp [L, sourceTriple_eval])
    have hVb := hprice F.b (F.contact_gap.trans F.lower_order) (by simp [L, sourceTriple_eval])
    have h := E.chord_cost_normalized
    change 0 < 1 + (V.eval F.b / F.earlyProduct F.b - V.eval F.a / F.earlyProduct F.a) /
      (F.b - F.a) at h
    rw [hVa, hVb, show 2 * (w - F.b) - 2 * (w - F.a) = -2 * (F.b - F.a) by ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr F.lower_order.ne')] at h
    linarith only [h]
  have hDx : D.eval x ≠ 0 := by
    intro h
    have hUx := heq h
    rw [hL, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)] at hUx
    have hU0 : U.eval x = 0 := by simpa using hUx
    rw [hD, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at h
    rcases h with (h | h) | h
    · rw [← h] at hU0
      exact hU₁.ne' hU0
    · rw [← h] at hU0
      exact hU₂.ne' hU0
    · rw [← h] at hU0
      exact hU₃.ne' hU0
  have hxD : 0 < D.eval x := by
    have he := congrArg (eval x) hSpec
    simp only [eval_mul, eval_add, eval_sub, hL, sub_self, zero_mul, add_zero, sub_zero] at he
    have hn : 0 ≤ D.eval x * V.eval x := by
      rw [← he]
      exact mul_self_nonneg _
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hn (E.width_pos hx))
      (fun h ↦ hDx h.symm)
  have hx₂ : E.c₂ < x := by
    by_contra! h
    have hn : D.eval x ≤ 0 := by
      rw [hD]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hx₁)) (sub_nonneg.mpr h))
        (sub_nonneg.mpr (h.trans h₂₃.le))
    exact hn.not_gt hxD
  have hx₃ : x < E.c₃ := by
    by_contra! h
    have hn : D.eval x ≤ 0 := by
      rw [hD]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((h₁₂.trans h₂₃).le.trans h)) (sub_nonpos.mpr (h₂₃.le.trans h)))
        (sub_nonpos.mpr h)
    exact hn.not_gt hxD
  let S := (X - C E.c₁) * (X - C E.c₂)
  have hSm : S.Monic := (monic_X_sub_C E.c₁).mul (monic_X_sub_C E.c₂)
  have hSd : S.natDegree = 2 := by
    unfold S
    rw [(monic_X_sub_C E.c₁).natDegree_mul (monic_X_sub_C E.c₂)]
    simp
  have hT₁ := hdiff (h₁₂.trans hx₂) hU₁ (apos h₁a) hD₁
  have hT₂ := hdiff hx₂ hU₂ (apos h₂a) hD₂
  have hTdiv : S ∣ U - L :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h₁₂.ne).isUnit).mul_dvd
      (dvd_iff_isRoot.mpr hT₁) (dvd_iff_isRoot.mpr hT₂)
  obtain ⟨G, hG⟩ := hTdiv
  have hSa : 0 < S.eval F.a := by
    simp only [S, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr h₁a) (sub_pos.mpr h₂a)
  have hTa : 0 < (U - L).eval F.a := by
    rw [eval_sub, show L.eval F.a = 0 by simp [L, sourceTriple_eval], sub_zero,
      show U = sourceTriple F.u F.v w by rfl, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (F.upper_order.trans F.contact_gap))
      (sub_neg.mpr F.contact_gap)) (sub_pos.mpr (F.lower_order.trans (h₃b.trans h₃w)))
  have hGn : G ≠ 0 := by
    intro h
    simp [hG, h] at hTa
  have hTdeg : (U - L).natDegree ≤ 2 := by
    apply natDegree_le_pred (n := 3)
    · exact (natDegree_sub_le _ _).trans (max_le hdU.le hdL.le)
    · rw [coeff_sub]
      change (sourceTriple F.u F.v w).coeff 3 - (sourceTriple x F.a F.b).coeff 3 = _
      rw [hcU, hcL, sub_self]
  have hGd : G.natDegree ≤ 0 := by
    rw [hG, hSm.natDegree_mul' hGn, hSd] at hTdeg
    omega
  have hGform := eq_C_of_natDegree_le_zero hGd
  have hγ : 0 < G.coeff 0 := by
    rw [hG, hGform, eval_mul, eval_C] at hTa
    exact pos_of_mul_pos_right hTa hSa.le
  obtain ⟨B₀, hB₀⟩ := dvd_iff_isRoot.mpr (hsum hx₃ hU₃ hA₃ hD₃)
  let B := -B₀
  have hB : U + L = (C E.c₃ - X) * B := by rw [hB₀]; unfold B; ring
  have hDB : D = (C E.c₃ - X) * S := by
    unfold D reference sourceTriple S
    ring
  have hV : V = C (G.coeff 0) * B := by
    apply mul_left_cancel₀ hDn
    conv_lhs => rw [← hSpec, hB, hG, hGform]
    rw [hDB]
    ring
  have hcoeff : B.coeff 1 < 0 :=
    direct_middle_square_linear_coeff (F.head_pos.trans F.head_before)
      (F.head_pos.trans (F.head_before.trans F.upper_order))
      (F.head_pos.trans ((E.first_gap.1.trans h₁₂).trans h₂w))
      (F.head_pos.trans ((E.first_gap.1.trans h₁₂).trans h₂a))
      (F.head_pos.trans ((E.first_gap.1.trans h₁₂).trans (h₂a.trans F.lower_order)))
      hx (F.upper_order.trans h₃v) hx₃ hB
  have hneg : V.coeff 1 < 0 := by
    rw [hV, coeff_C_mul]
    exact mul_neg_of_pos_of_neg hγ hcoeff
  have hnonneg : 0 ≤ V.coeff 1 := by
    unfold V width
    rw [coeff_C_mul]
    exact mul_nonneg E.gain_pos.le (F.width_coeff_nonneg 1)
  exact hneg.not_ge hnonneg

end SPR.N7.DirectFiveGeometry.ReducedChart
