import SPR.N7.DirectFiveReducedChart
import SPR.N7.DirectFiveDefiniteCenter

/-!
# The signed origin head budget of the positive-definite face

The reference poles convert the strict origin comparison to a signed
three-term budget. At those same poles the two actual spectra give
the positive normalization of the budget's square-root weights.
-/

namespace SPR.N7.DirectFiveGeometry.ReducedChart

open Polynomial Set SPR.General.RadiusBound

/-- The signed head-budget weight of a reference pole. -/
noncomputable def headWeight {F : DirectFiveGeometry} {w : ℝ}
    (E : F.ReducedChart w) (t : ℝ) : ℝ :=
  -(F.jets.doubleContact.eval t / E.reference.derivative.eval t) / (F.v - t)

private theorem triple_degree (x y z : ℝ) : (sourceTriple x y z).natDegree = 3 := by
  rw [sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num), nodeProduct_degree]
  decide

private theorem triple_top (x y z : ℝ) : (sourceTriple x y z).coeff 3 = -1 := by
  have h := congrArg (sourceTriple x y z).coeff (triple_degree x y z).symm
  rwa [coeff_natDegree, sourceTriple_lc] at h

set_option maxHeartbeats 1000000 in
-- Two exact rational readouts use the same three actual poles.
/-- A positive-definite zero-shift chart has positive real center and
strictly larger origin head charge at the last pole than at the middle pole. -/
theorem definite_center_and_tail {F : DirectFiveGeometry} {w : ℝ} (E : F.ReducedChart w)
    {z ε : ℝ} (hε : 0 < ε) (hH : E.H = (X - C z) ^ 2 + C (ε ^ 2)) :
    0 < z ∧ E.headWeight E.c₂ * E.H.eval E.c₂ / E.c₂ <
      -(E.headWeight E.c₃ * E.H.eval E.c₃ / E.c₃) := by
  let A := F.jets.doubleContact
  let D := E.reference
  let V := E.width
  let U := E.upper
  let N := A * E.H
  let v := F.v
  let p : Fin 3 → ℝ := ![E.c₁, E.c₂, E.c₃]
  let φ (t : ℝ) := Real.sqrt ((t - z) ^ 2 + ε ^ 2)
  let a₁ := E.headWeight E.c₁
  let a₂ := E.headWeight E.c₂
  let a₃ := E.headWeight E.c₃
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
  have hv := F.head_pos.trans (F.head_before.trans F.upper_order)
  have h₁pos := F.head_pos.trans E.first_gap.1
  have h₂pos := hv.trans h₂v
  have h₃pos := hv.trans h₃v
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact h₁₂
    · exact h₁₂.trans h₂₃
    · exact h₂₃
  have hA (t : ℝ) : A.eval t = (t - F.a) * (t - F.b) := by
    simp only [A, DirectFiveJets.doubleContact, jets, directFiveBaseJets,
      eval_mul, eval_sub, eval_X, eval_C]
  have hapos {t : ℝ} (ht : t < F.a) : 0 < A.eval t := by
    rw [hA]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans F.lower_order))
  have hA₃ : 0 < A.eval E.c₃ := by
    rw [hA]
    exact mul_pos (sub_pos.mpr (F.lower_order.trans h₃b)) (sub_pos.mpr h₃b)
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
  have hD (t : ℝ) : D.eval t = (E.c₁ - t) * (E.c₂ - t) * (E.c₃ - t) :=
    sourceTriple_eval _ _ _ _
  have hd₁ : D.eval E.c₁ = 0 := by simp [hD]
  have hd₂ : D.eval E.c₂ = 0 := by simp [hD]
  have hd₃ : D.eval E.c₃ = 0 := by simp [hD]
  have hDc₁ : D.derivative.eval E.c₁ = -(E.c₂ - E.c₁) * (E.c₃ - E.c₁) := by
    simp [D, reference, sourceTriple, derivative_mul, derivative_sub]
  have hDc₂ : D.derivative.eval E.c₂ = -(E.c₁ - E.c₂) * (E.c₃ - E.c₂) := by
    simp [D, reference, sourceTriple, derivative_mul, derivative_sub, mul_comm]
  have ha₁ : 0 ≤ a₁ := by
    change 0 ≤ -(A.eval E.c₁ / D.derivative.eval E.c₁) / (v - E.c₁)
    rw [hDc₁]
    exact (div_pos (neg_pos.mpr (div_neg_of_pos_of_neg (hapos h₁a)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h₁₂))
        (sub_pos.mpr (h₁₂.trans h₂₃))))) (sub_pos.mpr h₁v)).le
  have ha₂ : 0 ≤ a₂ := by
    change 0 ≤ -(A.eval E.c₂ / D.derivative.eval E.c₂) / (v - E.c₂)
    rw [hDc₂]
    exact (div_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (hapos h₂a)
      (mul_pos (neg_pos.mpr (sub_neg.mpr h₁₂)) (sub_pos.mpr h₂₃))))
      (sub_neg.mpr h₂v)).le
  have hφ (t : ℝ) : 0 < φ t :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hHφ (t : ℝ) : E.H.eval t = (φ t) ^ 2 := by
    rw [hH]
    simp only [eval_add, eval_pow, eval_sub, eval_C, eval_X, φ, Real.sq_sqrt
      (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hmatch {t : ℝ} (htD : D.eval t = 0) (htU : 0 < U.eval t)
      (htA : 0 < A.eval t) : U.eval t = A.eval t * φ t := by
    have h := congrArg (eval t) E.spectrum_difference
    change (U ^ 2 - D * V).eval t = (A ^ 2 * E.H).eval t at h
    simp only [eval_sub, eval_mul, eval_pow, htD, zero_mul, sub_zero, hHφ] at h
    rw [← mul_pow] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by
      intro he
      rw [he] at htU
      exact (neg_neg_of_pos (mul_pos htA (hφ t))).not_gt htU)
  have hmatch₁ := hmatch hd₁ hU₁ (hapos h₁a)
  have hmatch₂ := hmatch hd₂ hU₂ (hapos h₂a)
  have hmatch₃ := hmatch hd₃ hU₃ hA₃
  have hDv : D.eval v < 0 := by
    rw [hD]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₁v)
      (sub_pos.mpr h₂v)) (sub_pos.mpr h₃v)
  have hD0 : 0 < D.eval 0 := by
    rw [hD]
    simp only [sub_zero]
    exact mul_pos (mul_pos h₁pos h₂pos) h₃pos
  have hDlc : D.leadingCoeff = -1 := sourceTriple_lc _ _ _
  have hDn : D ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hDlc]; norm_num)
  have hDf : D = C D.leadingCoeff * nodeProduct p := sourceTriple_factors _ _ _
  have hUd : U.natDegree ≤ Fintype.card (Fin 3) := by
    change (sourceTriple F.u F.v w).natDegree ≤ _
    rw [triple_degree]
    decide
  have hUv : U.eval v = 0 := by simp [U, upper, v, sourceTriple_eval]
  have hAv := hapos F.contact_gap
  have hTop : U.coeff (Fintype.card (Fin 3)) = -1 := triple_top _ _ _
  have hnorm : 0 < a₁ * φ E.c₁ + a₂ * φ E.c₂ + a₃ * φ E.c₃ := by
    have h := eval_div_eq_topCoeff_add_poleSum hp.injective hDn hDf hUd hDv.ne
    rw [hUv, zero_div, hTop, hDlc, div_self (by norm_num : (-1 : ℝ) ≠ 0), poleSum,
      Fin.sum_univ_three] at h
    change 0 = 1 + (U.eval E.c₁ / D.derivative.eval E.c₁ / (v - E.c₁) +
      U.eval E.c₂ / D.derivative.eval E.c₂ / (v - E.c₂) +
      U.eval E.c₃ / D.derivative.eval E.c₃ / (v - E.c₃)) at h
    rw [hmatch₁, hmatch₂, hmatch₃] at h
    dsimp only [a₁, a₂, a₃, headWeight]
    have hh : -(A.eval E.c₁ / D.derivative.eval E.c₁) / (v - E.c₁) * φ E.c₁ +
        -(A.eval E.c₂ / D.derivative.eval E.c₂) / (v - E.c₂) * φ E.c₂ +
        -(A.eval E.c₃ / D.derivative.eval E.c₃) / (v - E.c₃) * φ E.c₃ = 1 := by
      linear_combination h
    exact hh.symm ▸ zero_lt_one
  have hAm : A.Monic := (monic_X_sub_C F.a).mul (monic_X_sub_C F.b)
  have hAd : A.natDegree = 2 := by
    change ((X - C F.a) * (X - C F.b)).natDegree = 2
    rw [(monic_X_sub_C F.a).natDegree_mul (monic_X_sub_C F.b)]
    simp
  have hNm : N.Monic := hAm.mul E.residual_monic
  have hNd : N.natDegree = 4 := by
    change (A * E.H).natDegree = 4
    rw [hAm.natDegree_mul E.residual_monic, hAd, E.residual_degree]
  have hN₄ : N.coeff (Fintype.card (Fin 3) + 1) = 1 := by
    change N.coeff 4 = 1
    rw [← hNd, hNm.coeff_natDegree]
  have hrel : N.eval v / D.eval v = -(V.eval v / A.eval v) := by
    have h := congrArg (eval v) E.spectrum_difference
    change (U ^ 2 - D * V).eval v = (A ^ 2 * E.H).eval v at h
    simp only [eval_sub, eval_mul, eval_pow, hUv, zero_pow (by decide : 2 ≠ 0), zero_sub] at h
    change (A * E.H).eval v / D.eval v = _
    rw [eval_mul]
    have hAv' : 0 < A.eval v := hAv
    field_simp [hAv'.ne', hDv.ne]
    linear_combination -h
  have hN0 : N.eval 0 = A.eval 0 * E.H.eval 0 := eval_mul
  have hfee := E.head_cost_normalized
  change V.eval v / A.eval v + A.eval 0 * E.H.eval 0 / D.eval 0 < v at hfee
  have hs : -1 < (N.eval v / D.eval v - N.eval 0 / D.eval 0) / (v - 0) := by
    apply (lt_div_iff₀ (sub_pos.mpr hv)).mpr
    rw [hrel, hN0]
    linarith only [hfee]
  have hp0 (i : Fin 3) : 0 ≠ p i := by
    fin_cases i
    · exact h₁pos.ne
    · exact h₂pos.ne
    · exact h₃pos.ne
  have hpv (i : Fin 3) : v ≠ p i := by
    fin_cases i
    · exact h₁v.ne'
    · exact h₂v.ne
    · exact h₃v.ne
  have hcost : a₁ * (φ E.c₁) ^ 2 / E.c₁ + a₂ * (φ E.c₂) ^ 2 / E.c₂ +
      a₃ * (φ E.c₃) ^ 2 / E.c₃ < 0 := by
    have h := secant_eval_div_eq_slope_sub_residues hp.injective hDn hDf
      (by rw [hNd]; decide) hD0.ne' hDv.ne hv.ne hp0 hpv
    rw [hN₄, hDlc, div_neg, div_one, Fin.sum_univ_three] at h
    rw [h] at hs
    simp only [residue, N, eval_mul] at hs
    change -1 < -1 - ((A.eval E.c₁ * E.H.eval E.c₁ / D.derivative.eval E.c₁) /
        ((0 - E.c₁) * (v - E.c₁)) +
      (A.eval E.c₂ * E.H.eval E.c₂ / D.derivative.eval E.c₂) / ((0 - E.c₂) * (v - E.c₂)) +
      (A.eval E.c₃ * E.H.eval E.c₃ / D.derivative.eval E.c₃) / ((0 - E.c₃) * (v - E.c₃))) at hs
    have ht (t : ℝ) : (A.eval t * E.H.eval t / D.derivative.eval t) /
        ((0 - t) * (v - t)) = E.headWeight t * (φ t) ^ 2 / t := by
      rw [hHφ]
      unfold headWeight
      change _ = -(A.eval t / D.derivative.eval t) / (v - t) * (φ t) ^ 2 / t
      rw [div_mul_eq_div_div_swap, zero_sub, div_neg]
      simp only [div_eq_mul_inv]
      ring
    rw [ht, ht, ht] at hs
    change a₁ * (φ E.c₁) ^ 2 / E.c₁ + a₂ * (φ E.c₂) ^ 2 / E.c₂ +
      a₃ * (φ E.c₃) ^ 2 / E.c₃ < 0
    linarith only [hs]
  refine ⟨direct_definite_center_pos h₁pos h₁₂ h₂₃ hε ha₁ ha₂ hnorm hcost, ?_⟩
  rw [hHφ, hHφ]
  change a₂ * (φ E.c₂) ^ 2 / E.c₂ < -(a₃ * (φ E.c₃) ^ 2 / E.c₃)
  have hpos : 0 ≤ a₁ * (φ E.c₁) ^ 2 / E.c₁ :=
    div_nonneg (mul_nonneg ha₁ (sq_nonneg _)) h₁pos.le
  linarith only [hpos, hcost]

end SPR.N7.DirectFiveGeometry.ReducedChart
