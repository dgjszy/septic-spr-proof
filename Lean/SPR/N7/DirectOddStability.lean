import SPR.N7.DirectEvenStability

/-!
# Stability from signs at both actual even endpoint triples

For each odd endpoint, its three real roots are recovered from
the alternating signs at each fixed even endpoint. Its one
ordered root triple works with both, so the full-box even sign
criterion applies.
-/

namespace SPR.N7

open Polynomial Set Filter SPR.General SPR.General.RadiusBound

/-- The negative leading term supplies the last half-line
root after three alternating signs. -/
theorem direct_odd_roots_at_even {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    (h₃ : P.coeff 3 < 0) (e : Fin 3 → ℝ) (he : StrictMono e)
    (h₀ : 0 < P.eval (e 0)) (h₁ : P.eval (e 1) < 0) (h₂ : 0 < P.eval (e 2)) :
    ∃ r : Fin 3 → ℝ, StrictMono r ∧
      r 0 ∈ Ioo (e 0) (e 1) ∧ r 1 ∈ Ioo (e 1) (e 2) ∧ e 2 < r 2 ∧
      P = C (-P.coeff 3) * ∏ i, (C (r i) - X) := by
  have hnd : P.natDegree = 3 := hd.antisymm (le_natDegree_of_ne_zero h₃.ne)
  have hp : P ≠ 0 := fun h ↦ h₃.ne (by simp [h])
  have hlc : P.leadingCoeff = P.coeff 3 := by rw [← coeff_natDegree, hnd]
  have hdeg : 0 < P.degree := by rw [degree_eq_natDegree hp, hnd]; norm_num
  have htail := (P.tendsto_atBot_of_leadingCoeff_nonpos hdeg (hlc ▸ h₃.le)).eventually
    (eventually_lt_atBot (0 : ℝ))
  obtain ⟨G, hG⟩ := eventually_atTop.mp htail
  let w := max G (e 2) + 1
  have hew : e 2 < w := (le_max_right G (e 2)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hn : P.eval w < 0 := hG w ((le_max_left G (e 2)).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨r, hr, ha, hb, hc, _, hf⟩ := direct_cubic_roots_from_signs hd
    (he (by decide : (0 : Fin 3) < 1)) (he (by decide : (1 : Fin 3) < 2)) hew h₀ h₁ h₂ hn
  exact ⟨r, hr, ha, hb, hc.1, hf⟩

/-- A stable sign configuration at all fixed even endpoint
roots suffices for every actual septic in the closed box. -/
theorem stable_of_odd_signs_at_even_ends (K : Box 7) (r : Bool → Fin 3 → ℝ)
    (A : Bool → ℝ) (hA : ∀ e, 0 < A e)
    (hr₀ : ∀ e, 0 < r e 0) (hr : ∀ e, StrictMono (r e))
    (hEven : ∀ e, evenEnd K e = C (A e) * ∏ i, (C (r e i) - X))
    (hOdd : ∀ e o, 0 < (oddEnd K o).eval (r e 0) ∧
      (oddEnd K o).eval (r e 1) < 0 ∧ 0 < (oddEnd K o).eval (r e 2)) :
    K.Stable := by
  have hOddDegree (o : Bool) : (oddEnd K o).natDegree ≤ 3 :=
    oddAxis_degree_le (parityCorner_mem K false o).2.1.le
  have hOddCoeff (o : Bool) : (oddEnd K o).coeff 3 = -1 := by
    let C := parityCorner K false o
    have hm := parityCorner_mem K false o
    have hC : C.coeff 7 = 1 := by
      change (parityCorner K false o).coeff 7 = 1
      rw [← hm.2.1, coeff_natDegree, hm.1.leadingCoeff]
    unfold oddEnd
    rw [coeff_oddAxis]
    norm_num [show (parityCorner K false o).coeff 7 = 1 from hC]
  have he (e o : Bool) :
      ∃ q : Fin 3 → ℝ, StrictMono q ∧ q 0 ∈ Ioo (r e 0) (r e 1) ∧
        q 1 ∈ Ioo (r e 1) (r e 2) ∧ r e 2 < q 2 ∧
        oddEnd K o = C 1 * ∏ i, (C (q i) - X) := by
    obtain ⟨h0, h1, h2⟩ := hOdd e o
    obtain ⟨q, hq, hq0, hq1, hq2, hfac⟩ := direct_odd_roots_at_even
      (hOddDegree o) (by rw [hOddCoeff]; norm_num) (r e) (hr e) h0 h1 h2
    rw [hOddCoeff, neg_neg] at hfac
    exact ⟨q, hq, hq0, hq1, hq2, hfac⟩
  choose q hq hq0 hq1 hq2 hqfac using he
  let s (o : Bool) := q false o
  have hsame (e o : Bool) : q e o = s o := by
    apply ((hq e o).range_inj (hq false o)).mp
    rw [range_direct_cubic (one_ne_zero : (1 : ℝ) ≠ 0) (hqfac e o),
      range_direct_cubic (one_ne_zero : (1 : ℝ) ≠ 0) (hqfac false o)]
  apply stable_of_even_signs_at_odd_ends K s (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun o ↦ (hr₀ false).trans (hq0 false o).1) (fun o ↦ hq false o) (hqfac false)
  · rw [hEven false]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, sub_zero]
    exact mul_pos (hA false) (Finset.prod_pos fun i _ ↦
      (hr₀ false).trans_le ((hr false).monotone (Fin.zero_le i)))
  · intro e o
    have hs0 : s o 0 ∈ Ioo (r e 0) (r e 1) := hsame e o ▸ hq0 e o
    have hs1 : s o 1 ∈ Ioo (r e 1) (r e 2) := hsame e o ▸ hq1 e o
    have hs2 : r e 2 < s o 2 := hsame e o ▸ hq2 e o
    have hr01 : r e 0 < r e 1 := hr e (by decide)
    have hr12 : r e 1 < r e 2 := hr e (by decide)
    rw [hEven e]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, Fin.prod_univ_three]
    refine ⟨?_, ?_, ?_⟩
    · exact mul_neg_of_pos_of_neg (hA e) (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hs0.1) (sub_pos.mpr hs0.2))
        (sub_pos.mpr (hs0.2.trans hr12)))
    · exact mul_pos (hA e) (mul_pos
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hr01.trans hs1.1)) (sub_neg.mpr hs1.1))
        (sub_pos.mpr hs1.2))
    · exact mul_neg_of_pos_of_neg (hA e) (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (sub_neg.mpr (hr01.trans (hr12.trans hs2)))
          (sub_neg.mpr (hr12.trans hs2))) (sub_neg.mpr hs2))

end SPR.N7
