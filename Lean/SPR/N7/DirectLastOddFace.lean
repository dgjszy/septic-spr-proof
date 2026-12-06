import SPR.N7.DirectLastRows
import SPR.N7.PhysicalLayouts
import SPR.N7.DirectOddWidthShift
import SPR.N7.DirectOddReplacement
import SPR.N7.DirectOddStability
import SPR.N7.DirectCornerSignMargins
import SPR.N7.EndpointPhysicalRowReplay

/-!
# The selected direct infinity word has no linear odd width

The same two middle even roots stay fixed under the change.
The stable replacement box admits all seven original row
readings and strictly improves the primary width score.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- At the selected width minimum, the original degree-three
coefficient interval has zero width in the direct last word. -/
theorem FiniteContactWitness.direct_last_odd_face {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hmin : ∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J)
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    width K 3 = 0 := by
  by_contra! hw
  obtain ⟨hrows, _, hspec⟩ := T.direct_last_rows hs hf D B hk hword
  let A (e o : Bool) := parityCorner K e o
  let hm (e o : Bool) := parityCorner_mem K e o
  let R (e o : Bool) := axisRoots (by decide : 1 ≤ 7) (hm e o).1 (hm e o).2.1 (hs _ (hm e o))
  let r (e : Bool) := (R e true).even
  let h := r true 1
  let j := r false 1
  let x (i : Fin 7) := T.frequency (directLastRow i) ^ 2
  have hl : x 2 < h := by
    obtain ⟨hp, _, hc, _⟩ := hspec 2
    change InPhaseCell 1 (rootPhase (A true true) (T.frequency (directLastRow 2))) at hc
    exact (septic_even_root_cell (hm true true).1 (hm true true).2.1
      (hs _ (hm true true)) 1 hp hc).2 (by decide)
  have hr : j < x 3 := by
    obtain ⟨hp, _, hc, _⟩ := hspec 3
    change InPhaseCell 4 (rootPhase (A false true) (T.frequency (directLastRow 3))) at hc
    exact (septic_even_root_cell (hm false true).1 (hm false true).2.1
      (hs _ (hm false true)) 1 hp hc).1 (by decide)
  have hAxis (t : ℝ) (ht : 0 < t) : (evenAxis (A false true)).eval t < (evenAxis (A true true)).eval t := by
    unfold A
    rw [evenAxis_parityCorner, evenAxis_parityCorner, ← sub_pos, eval_evenEnd_sub_evenEnd]
    exact (parity_widths_pos hs hf ht).1
  have hhj : h < j := (even_roots_order_of_axis_lt hs (hm false true) (hm true true)
    (R false true) (R true true) hAxis).2.1
  have hwidth : 0 < width K 3 := lt_of_le_of_ne (width_nonneg K 3) hw.symm
  have hv₁ : 0 < (oddWidth K).coeff 1 := by
    simpa [oddWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using hwidth
  obtain ⟨V, hVd, hVn, hface, hhV, hjV, hread⟩ :=
    directOddWidth_shift ((R true true).even_pos 1) hhj (oddWidth_degree K)
      (oddWidth_coeff_nonneg K) hv₁
  let J := replaceOddWidth K V hVn
  have hv (t : ℝ) (ht : 0 ≤ t) : 0 ≤ V.eval t := by
    rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hVn i) (pow_nonneg ht i)
  have hold (e o : Bool) :
      0 < (oddEnd K o).eval (r e 0) ∧ (oddEnd K o).eval (r e 1) < 0 ∧
        0 < (oddEnd K o).eval (r e 2) := by
    have he : evenAxis (A e o) = evenAxis (A e true) := by
      unfold A
      rw [evenAxis_parityCorner, evenAxis_parityCorner]
    have heq : (R e o).even = r e := evenRoots_eq_of_evenAxis_eq hs (hm e o) he
    have h := septic_odd_signs_at_even_roots (hm e o).1 (hm e o).2.1 (hs _ (hm e o))
    change 0 < (oddAxis (A e o)).eval ((R e o).even 0) ∧
      (oddAxis (A e o)).eval ((R e o).even 1) < 0 ∧
        0 < (oddAxis (A e o)).eval ((R e o).even 2) at h
    rw [heq, show oddAxis (A e o) = oddEnd K o from oddAxis_parityCorner K e o] at h
    exact h
  have hnew (e o : Bool) :
      0 < (oddEnd J o).eval (r e 0) ∧ (oddEnd J o).eval (r e 1) < 0 ∧
        0 < (oddEnd J o).eval (r e 2) := by
    cases o
    · rw [show oddEnd J false = oddEnd K false from replaceOddWidth_lower_oddEnd K V hVn]
      exact hold e false
    · have hM : V.eval (r e 1) = (oddWidth K).eval (r e 1) := by
        cases e
        · exact hjV
        · exact hhV
      have hview (t : ℝ) : (oddEnd J true).eval t = (oddEnd K false).eval t + V.eval t :=
        replaceOddWidth_upper_reading K V hVn hVd t
      rw [hview, hview, hview, hM]
      have hline := eval_oddEnd_sub_oddEnd K (r e 1)
      exact ⟨add_pos_of_pos_of_nonneg (hold e false).1 (hv _ ((R e true).even_pos 0).le),
        by linarith only [(hold e true).2.1, hline],
        add_pos_of_pos_of_nonneg (hold e false).2.2 (hv _ ((R e true).even_pos 2).le)⟩
  have hE (e : Bool) : evenEnd J e = C ((A e true).coeff 6) * ∏ i, (C (r e i) - X) := by
    rw [show evenEnd J e = evenEnd K e from replaceOddWidth_evenEnd K V hVn e,
      ← evenAxis_parityCorner K e true]
    apply Polynomial.funext
    intro t
    have h := (septic_even_axis_eval_scaled (hm e true).1 (hm e true).2.1 (hs _ (hm e true))).2 t
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    change _ = (A e true).coeff 6 * ∏ i : Fin 3, (r e i - t)
    rw [Fin.prod_univ_three]
    exact h
  have hA₆ (e : Bool) : 0 < (A e true).coeff 6 :=
    (septic_even_axis_eval_scaled (hm e true).1 (hm e true).2.1 (hs _ (hm e true))).1
  have hstable : J.Stable := stable_of_odd_signs_at_even_ends J r
    (fun e ↦ (A e true).coeff 6) hA₆ (fun e ↦ (R e true).even_pos 0)
    (fun e ↦ (R e true).even_order) hE hnew
  have hne : (finiteContactIndices (numeratorPoly D.weak)).Nonempty := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
    exact ⟨PhaseWordKind.rowIndex .infinity ⟨0, by decide⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfail : ¬ J.HasSPR := by
    apply T.noSPR_of_finite_replay hstable hne
    intro i hi
    obtain ⟨k, rfl⟩ := hrows i hi
    obtain ⟨_, _, _, heq⟩ := hspec k
    have hp := parityEnd_bounds (T.member (directLastRow k)) (sq_nonneg (T.frequency (directLastRow k)))
    apply exists_member_of_parity_readings J
    · rw [show evenEnd J false = evenEnd K false from replaceOddWidth_evenEnd K V hVn false]
      exact hp.1
    · rw [show evenEnd J true = evenEnd K true from replaceOddWidth_evenEnd K V hVn true]
      exact hp.2.1
    · rw [show oddEnd J false = oddEnd K false from replaceOddWidth_lower_oddEnd K V hVn]
      exact hp.2.2.1
    · rw [heq, oddAxis_parityCorner]
      have hc : directLastOdd k = false ∨ k = 2 ∨ k = 3 := by
        fin_cases k <;> decide +kernel
      change (oddEnd K (directLastOdd k)).eval (x k) ≤ (oddEnd J true).eval (x k)
      rw [show (oddEnd J true).eval (x k) = (oddEnd K false).eval (x k) + V.eval (x k) from
        replaceOddWidth_upper_reading K V hVn hVd (x k)]
      rcases hc with ho | rfl | rfl
      · rw [ho]
        exact le_add_of_nonneg_right (hv _ (sq_nonneg _))
      · change (oddEnd K true).eval (x 2) ≤ (oddEnd K false).eval (x 2) + V.eval (x 2)
        linarith only [hread _ (Or.inl hl), eval_oddEnd_sub_oddEnd K (x 2)]
      · change (oddEnd K true).eval (x 3) ≤ (oddEnd K false).eval (x 3) + V.eval (x 3)
        linarith only [hread _ (Or.inr hr), eval_oddEnd_sub_oddEnd K (x 3)]
  exact (replaceOddWidth_widthScore_lt K V hVn hwidth hface).not_ge (hmin J hstable hfail)

end SPR.N7
