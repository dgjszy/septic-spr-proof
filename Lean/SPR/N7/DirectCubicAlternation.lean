import SPR.N7.DirectFiveRootWindow

/-!
# Three open root gaps from four alternating cubic readings

The endpoint signs give one root in each of the adjacent
windows. The cubic degree bound then identifies the full
factorization and the sign of the leading coefficient.
-/

namespace SPR.N7

open Polynomial Set

/-- Consecutive opposite evaluation signs give an open root. -/
private theorem direct_root_between_signs {P : ℝ[X]} {a b : ℝ}
    (hab : a < b) (hs : (0 < P.eval a ∧ P.eval b < 0) ∨ (P.eval a < 0 ∧ 0 < P.eval b)) :
    ∃ r ∈ Ioo a b, P.eval r = 0 := by
  have ha : P.eval a ≠ 0 := hs.elim (fun h ↦ h.1.ne') (fun h ↦ h.1.ne)
  have hb : P.eval b ≠ 0 := hs.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  have hex : ∃ r ∈ Icc a b, P.eval r = 0 := by
    rcases hs with hn | hp
    · exact intermediate_value_Icc' hab.le P.continuous.continuousOn ⟨hn.2.le, hn.1.le⟩
    · exact intermediate_value_Icc hab.le P.continuous.continuousOn ⟨hp.1.le, hp.2.le⟩
  obtain ⟨r, hr, hroot⟩ := hex
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hroot⟩
  · intro h
    exact ha (h ▸ hroot)
  · intro h
    exact hb (h ▸ hroot)

/-- A positive, negative, positive, negative sequence of strict
readings gives exactly three ordered roots and the full cubic. -/
theorem direct_cubic_roots_from_signs {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : 0 < P.eval a) (hb : P.eval b < 0) (hc : 0 < P.eval c) (hh : P.eval d < 0) :
    ∃ r : Fin 3 → ℝ, StrictMono r ∧
      r 0 ∈ Ioo a b ∧ r 1 ∈ Ioo b c ∧ r 2 ∈ Ioo c d ∧
      0 < -P.coeff 3 ∧ P = C (-P.coeff 3) * ∏ i, (C (r i) - X) := by
  obtain ⟨x, hx, hxP⟩ := direct_root_between_signs hab (Or.inl ⟨ha, hb⟩)
  obtain ⟨y, hy, hyP⟩ := direct_root_between_signs hbc (Or.inr ⟨hb, hc⟩)
  obtain ⟨z, hz, hzP⟩ := direct_root_between_signs hcd (Or.inl ⟨hc, hh⟩)
  have hxy := hx.2.trans hy.1
  have hyz := hy.2.trans hz.1
  have hP : P ≠ 0 := fun h ↦ by simp [h] at ha
  let r : Fin 3 → ℝ := ![x, y, z]
  have hr : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
    · exact hxy
    · exact hxy.trans hyz
    · exact hyz
  have hfactor : P = C (-P.coeff 3) * ∏ i, (C (r i) - X) := by
    conv_lhs => rw [cubic_eq_of_three_roots hd hP hxy hyz hxP hyP hzP]
    rw [Fin.prod_univ_three]
    change _ = C (-P.coeff 3) * ((C x - X) * (C y - X) * (C z - X))
    rw [map_neg]
    ring
  have hlead : 0 < -P.coeff 3 := by
    have he := congrArg (eval a) hfactor
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, Fin.prod_univ_three] at he
    rw [he] at ha
    exact pos_of_mul_pos_left ha (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le)
      (sub_nonneg.mpr (hx.1.trans hxy).le)) (sub_nonneg.mpr (hx.1.trans (hxy.trans hyz)).le))
  exact ⟨r, hr, hx, hy, hz, hlead, hfactor⟩

end SPR.N7
