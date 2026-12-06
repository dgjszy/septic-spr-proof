import SPR.N7.DirectLastRows
import SPR.N7.PhysicalLayouts
import SPR.N7.DirectEndpointWidthShift
import SPR.N7.DirectEvenStability
import SPR.N7.DirectCornerSignMargins
import SPR.N7.DirectEndpointWidthScore
import SPR.N7.EndpointPhysicalRowReplay

/-!
# The minimum-width direct last word lies on an even width face

The source cells locate the two middle odd roots with respect
to the three lower even contacts. The ordinary width change
preserves the strict corner margins, replays all seven original
rows, and contradicts the selected width score.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- On the selected minimum-width direct infinity word, one of
the original constant and quadratic even widths must vanish. -/
theorem FiniteContactWitness.direct_last_even_face {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hmin : ∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J)
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    width K 0 = 0 ∨ width K 4 = 0 := by
  by_contra! hz
  obtain ⟨hrows, hord, hspec⟩ := T.direct_last_rows hs hf D B hk hword
  let A (e o : Bool) := parityCorner K e o
  let hm (e o : Bool) := parityCorner_mem K e o
  let R (e o : Bool) := axisRoots (by decide : 1 ≤ 7) (hm e o).1 (hm e o).2.1 (hs _ (hm e o))
  let q (o : Bool) := (R false o).odd
  let k := q true 1
  let z := q false 1
  let x (i : Fin 7) := T.frequency (directLastRow i) ^ 2
  have hkm : k < x 3 := by
    obtain ⟨hp, _, hc, _⟩ := hspec 3
    change InPhaseCell 4 (rootPhase (A false true) (T.frequency (directLastRow 3))) at hc
    exact (septic_odd_root_cell (hm false true).1 (hm false true).2.1
      (hs _ (hm false true)) 1 hp hc).1 (by decide)
  have hcz : x 4 < z := by
    obtain ⟨hp, _, hc, _⟩ := hspec 4
    change InPhaseCell 3 (rootPhase (A false false) (T.frequency (directLastRow 4))) at hc
    exact (septic_odd_root_cell (hm false false).1 (hm false false).2.1
      (hs _ (hm false false)) 1 hp hc).2 (by decide)
  have hzd : z < x 5 := by
    obtain ⟨hp, _, hc, _⟩ := hspec 5
    change InPhaseCell 5 (rootPhase (A false false) (T.frequency (directLastRow 5))) at hc
    exact (septic_odd_root_cell (hm false false).1 (hm false false).2.1
      (hs _ (hm false false)) 1 hp hc).1 (by decide)
  have hdeg : (evenWidth K).natDegree ≤ 3 := by unfold evenWidth; compute_degree
  have hW (i : ℕ) : 0 ≤ (evenWidth K).coeff i := by
    simp only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h0 := width_nonneg K 0
    have h2 := width_nonneg K 2
    have h4 := width_nonneg K 4
    have h6 := width_nonneg K 6
    split_ifs <;> positivity
  have h₀ : 0 < width K 0 := lt_of_le_of_ne (width_nonneg K 0) hz.1.symm
  have h₄ : 0 < width K 4 := lt_of_le_of_ne (width_nonneg K 4) hz.2.symm
  have h₀' : 0 < (evenWidth K).coeff 0 := by simpa [evenWidth, coeff_add] using h₀
  have h₄' : 0 < (evenWidth K).coeff 2 := by
    simpa [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X] using h₄
  obtain ⟨W, hWd, hWn, hface, hzero, hkW, hzW, hmW, hcW, hdW⟩ :=
    directWidth_shift ((R false true).odd_pos 1) hkm (hord (by decide : (3 : Fin 7) < 4))
      hcz hzd hdeg hW h₀' h₄'
  let J := replaceEvenWidth K W hWn
  have hWval {t : ℝ} (ht : 0 ≤ t) : 0 ≤ W.eval t := by
    rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hWn j) (pow_nonneg ht j)
  have hodd (o : Bool) : oddEnd J o = C (1 : ℝ) * ∏ i, (C (q o i) - X) := by
    rw [show oddEnd J o = oddEnd K o from replaceEvenWidth_oddEnd K W hWn o, map_one, one_mul]
    apply Polynomial.funext
    intro t
    unfold oddEnd
    rw [septic_odd_axis_eval (hm false o).1 (hm false o).2.1 (hs _ (hm false o))]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    change _ = ∏ i : Fin 3, (q o i - t)
    rw [Fin.prod_univ_three]
  have hold (e o : Bool) :
      (evenEnd K e).eval (q o 0) < 0 ∧ 0 < (evenEnd K e).eval (q o 1) ∧
        (evenEnd K e).eval (q o 2) < 0 := by
    have ho : oddAxis (A e o) = oddAxis (A false o) := by
      unfold A
      rw [oddAxis_parityCorner, oddAxis_parityCorner]
    have heq : (R e o).odd = q o :=
      oddRoots_eq_of_oddAxis_eq hs (hm e o) ho
    have h := septic_even_signs_at_odd_roots (hm e o).1 (hm e o).2.1 (hs _ (hm e o))
    change (evenAxis (A e o)).eval ((R e o).odd 0) < 0 ∧
      0 < (evenAxis (A e o)).eval ((R e o).odd 1) ∧
        (evenAxis (A e o)).eval ((R e o).odd 2) < 0 at h
    rw [heq, show evenAxis (A e o) = evenEnd K e from evenAxis_parityCorner K e o] at h
    exact h
  have hconst : 0 < (evenEnd J false).eval 0 := by
    have hold₀ : 0 < (evenEnd K false).eval 0 := by
      unfold evenEnd
      rw [eval_evenAxis_seven (hm false false).2.1.le]
      norm_num
      exact Hurwitz.hurwitz_coeff_pos (hs _ (hm false false))
        (by rw [(hm false false).1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
    rw [show (evenEnd J false).eval 0 = (evenEnd K true).eval 0 - W.eval 0 from
      replaceEvenWidth_lower_reading K W hWn hWd 0]
    linarith only [hold₀, hzero, eval_evenEnd_sub_evenEnd K 0]
  have hnew (e o : Bool) :
      (evenEnd J e).eval (q o 0) < 0 ∧ 0 < (evenEnd J e).eval (q o 1) ∧
        (evenEnd J e).eval (q o 2) < 0 := by
    cases e
    · have hM : W.eval (q o 1) = (evenWidth K).eval (q o 1) := by
        cases o
        · exact hzW
        · exact hkW
      have hread (t : ℝ) : (evenEnd J false).eval t = (evenEnd K true).eval t - W.eval t :=
        replaceEvenWidth_lower_reading K W hWn hWd t
      rw [hread, hread, hread, hM]
      have hline := eval_evenEnd_sub_evenEnd K (q o 1)
      exact ⟨by linarith only [(hold true o).1, hWval ((R false o).odd_pos 0).le],
        by linarith only [(hold false o).2.1, hline],
        by linarith only [(hold true o).2.2, hWval ((R false o).odd_pos 2).le]⟩
    · rw [show evenEnd J true = evenEnd K true from replaceEvenWidth_evenEnd K W hWn]
      exact hold true o
  have hstable : J.Stable := stable_of_even_signs_at_odd_ends J q (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun o ↦ (R false o).odd_pos 0) (fun o ↦ (R false o).odd_order)
    hodd hconst hnew
  have hne : (finiteContactIndices (numeratorPoly D.weak)).Nonempty := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
    exact ⟨PhaseWordKind.rowIndex .infinity ⟨0, by decide⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfail : ¬ J.HasSPR := by
    apply T.noSPR_of_even_width_replay hWn hWd hstable hne
    intro i hi
    obtain ⟨j, rfl⟩ := hrows i hi
    obtain ⟨_, _, _, heq⟩ := hspec j
    change (evenEnd K true).eval (x j) - W.eval (x j) ≤
      (evenAxis (T.denominator (directLastRow j))).eval (x j)
    rw [heq, evenAxis_parityCorner]
    have hc : directLastEven j = true ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      fin_cases j <;> decide +kernel
    rcases hc with he | rfl | rfl | rfl
    · rw [he]
      exact sub_le_self _ (hWval (sq_nonneg _))
    · change (evenEnd K true).eval (x 3) - W.eval (x 3) ≤ (evenEnd K false).eval (x 3)
      linarith only [hmW, eval_evenEnd_sub_evenEnd K (x 3)]
    · change (evenEnd K true).eval (x 4) - W.eval (x 4) ≤ (evenEnd K false).eval (x 4)
      linarith only [hcW, eval_evenEnd_sub_evenEnd K (x 4)]
    · change (evenEnd K true).eval (x 5) - W.eval (x 5) ≤ (evenEnd K false).eval (x 5)
      linarith only [hdW, eval_evenEnd_sub_evenEnd K (x 5)]
  exact (replaceEvenWidth_widthScore_lt K W hWn h₀ h₄ hface).not_ge (hmin J hstable hfail)

end SPR.N7
