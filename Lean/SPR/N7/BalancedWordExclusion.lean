import SPR.N7.BalancedRootCharts
import SPR.N7.ReciprocalCornerSpectra
import SPR.N7.InteriorWordGeometry

/-!
# The direct balanced word 11223344

The two first lower contacts, the two middle upper contacts and the
two late upper-odd contacts come from the original eight rows. The
real roots of the remaining two corners give the two strict gates used
in the balanced cubic residual contradiction.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1600000 in
/-- An actual interior certificate with negative first height cannot read `11223344`. -/
theorem balanced_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = false)
    (hword : T.phaseWord B = [1, 1, 2, 2, 3, 3, 4, 4]) : False := by
  let rc : Fin 8 → ℕ := ![1, 1, 2, 2, 3, 3, 4, 4]
  let sc : Fin 8 → ℕ := ![0, 2, 1, 3, 2, 4, 3, 5]
  let ev : Fin 8 → Bool := ![true, true, true, true, false, false, false, false]
  let od : Fin 8 → Bool := ![false, false, true, true, true, true, false, false]
  let x (i : Fin 8) := (T.frequency i)^2
  have rows (i : Fin 8) : 0 < T.frequency i ∧ InPhaseCell (rc i) (rootPhase B.core (T.frequency i)) ∧
      InPhaseCell (sc i) (rootPhase (parityCorner K (ev i) (od i)) (T.frequency i)) ∧
      T.denominator i = parityCorner K (ev i) (od i) := by
    have hr : (T.phaseWord B)[i.val]? = some (rc i) := by rw [hword]; fin_cases i <;> rfl
    have hp : (sc i : ℤ) = sourceCellPrediction T.firstHeightPositive i.val (rc i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk i hr hp
    have he : quadrantEvenNegative (rc i) = ev i := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rc i) = od i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
  have pos (i : Fin 8) : 0 < x i := sq_pos_of_pos (rows i).1
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  let H := parityCorner K true true
  let A₀ := parityCorner K true false
  let E₀ := parityCorner K false true
  let J₀ := parityCorner K false false
  have hH := parityCorner_mem K true true
  have hA₀ := parityCorner_mem K true false
  have hE₀ := parityCorner_mem K false true
  have hJ₀ := parityCorner_mem K false false
  let F := sourceRoots hs hH
  let J := sourceRoots hs hJ₀
  let E := sourceRoots hs hE₀
  have hEOdd : E.odd = F.odd := by
    apply oddRoots_eq_of_oddAxis_eq hs hE₀
    rw [oddAxis_parityCorner, oddAxis_parityCorner]
  have rEven (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 1 ≤ rc i → R.even j < x i) ∧ (rc i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rOdd (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 2 ≤ rc i → R.odd j < x i) ∧ (rc i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have sEven (i : Fin 8) (j : Fin 3) (he : ev i = true) :
      (2 * j.val + 1 ≤ sc i → F.even j < x i) ∧ (sc i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K (ev i) (od i)
    have he' : (sourceRoots hs hc).even = F.even := by
      apply evenRoots_eq_of_evenAxis_eq hs hc
      rw [evenAxis_parityCorner, evenAxis_parityCorner, he]
    rw [← he']
    exact septic_even_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  have sOdd (i : Fin 8) (j : Fin 3) (ho : od i = true) :
      (2 * j.val + 2 ≤ sc i → F.odd j < x i) ∧ (sc i < 2 * j.val + 2 → x i < F.odd j) := by
    have hc := parityCorner_mem K (ev i) (od i)
    have ho' : (sourceRoots hs hc).odd = F.odd := by
      apply oddRoots_eq_of_oddAxis_eq hs hc
      rw [oddAxis_parityCorner, oddAxis_parityCorner, ho]
    rw [← ho']
    exact septic_odd_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  let Q := pairingSpectrum 7 H B.core
  let L := pairingSpectrum 7 A₀ B.core
  let M := pairingSpectrum 7 E₀ B.core
  let A := referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)
  let V := oddWidth K
  let U := evenEnd K false
  have hnQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t := interior_core_spectrum_nonneg hs hf D B hk hH ht
  have hnL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := interior_core_spectrum_nonneg hs hf D B hk hA₀ ht
  have hnM (t : ℝ) (ht : 0 ≤ t) : 0 ≤ M.eval t := interior_core_spectrum_nonneg hs hf D B hk hE₀ ht
  obtain ⟨hQm, hQd, hQ₀⟩ := interior_core_spectrum_shape hs hf D B hk hH
  have hcontact (i : Fin 8) :
      (pairingSpectrum 7 (parityCorner K (ev i) (od i)) B.core).eval (x i) = 0 := by
    have hz := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk i)
    rwa [(rows i).2.2.2] at hz
  have hLa : L.eval (x 0) = 0 := hcontact 0
  have hLb : L.eval (x 1) = 0 := hcontact 1
  have hQu : Q.eval (x 2) = 0 := hcontact 2
  have hQv : Q.eval (x 3) = 0 := hcontact 3
  have hA (t : ℝ) : A.eval t = t * (oddAxis B.core).eval t := by
    rw [referenceQuartic_eval, septic_odd_axis_eval B.monic hcore B.hurwitz]
    ring
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * V.eval t := by
    rw [hA]
    exact interior_corner_add_odd_width hs hf D B hk true ht
  have hep (t : ℝ) (ht : 0 ≤ t) : Q.eval t = M.eval t + (evenAxis B.core).eval t * (evenWidth K).eval t := by
    change (pairingSpectrum 7 (parityCorner K true true) B.core).eval t =
      (pairingSpectrum 7 (parityCorner K false true) B.core).eval t + _
    rw [interior_corner_spectrum_eval hs hf D B hk true true ht,
      interior_corner_spectrum_eval hs hf D B hk false true ht, ← eval_evenEnd_sub_evenEnd]
    ring
  obtain ⟨hB₆, hBe, hBo⟩ := septic_axes_as_triples B.monic hcore B.hurwitz
  obtain ⟨hH₆, hFe, hFo⟩ := septic_axes_as_triples hH.1 hH.2.1 (hs _ hH)
  have hQeval (t : ℝ) (ht : 0 ≤ t) : Q.eval t =
      (evenAxis B.core).eval t * (evenAxis H).eval t + t * (oddAxis B.core).eval t * (oddAxis H).eval t :=
    septic_spectrum_axes_of_degree hH.2.1.le hcore.le ht
  have hMeval (t : ℝ) (ht : 0 ≤ t) : M.eval t =
      (evenAxis B.core).eval t * U.eval t + t * (oddAxis B.core).eval t * (oddAxis H).eval t := by
    rw [interior_corner_spectrum_eval hs hf D B hk false true ht, oddAxis_parityCorner]
  have hez := (rEven 4 1).1 (by decide)
  have hek := (sOdd 4 1 (by decide)).2 (by decide)
  have hkf := (sOdd 5 1 (by decide)).1 (by decide)
  have hfc := (rOdd 5 1).2 (by decide)
  have hcj : R.odd 1 < J.odd 1 :=
    ((rOdd 6 1).1 (by decide)).trans
      ((septic_odd_root_cell hJ₀.1 hJ₀.2.1 (hs _ hJ₀) 1 (rows 6).1 (rows 6).2.2.1).2 (by decide))
  have hjr : J.odd 1 < R.even 2 :=
    ((septic_odd_root_cell hJ₀.1 hJ₀.2.1 (hs _ hJ₀) 1 (rows 7).1 (rows 7).2.2.1).1 (by decide)).trans
      ((rEven 7 2).2 (by decide))
  have hUdeg : U.natDegree ≤ 3 := evenAxis_degree_le hJ₀.2.1.le
  have hU₀ : 0 < U.eval 0 := by
    obtain ⟨h₆, he⟩ := septic_even_axis_eval_scaled hJ₀.1 hJ₀.2.1 (hs _ hJ₀)
    change 0 < (evenAxis J₀).eval 0
    rw [he]
    simpa only [sub_zero] using mul_pos h₆ (mul_pos (mul_pos (J.even_pos 0) (J.even_pos 1)) (J.even_pos 2))
  have hUk : 0 < U.eval (F.odd 1) := by
    rw [← hEOdd]
    change 0 < (evenEnd K false).eval (E.odd 1)
    rw [← evenAxis_parityCorner K false true]
    obtain ⟨h₆, he, _⟩ := septic_axes_as_triples hE₀.1 hE₀.2.1 (hs _ hE₀)
    exact middle_odd_eval_even_pos E h₆ he
  have hUj : 0 < U.eval (J.odd 1) := by
    obtain ⟨h₆, he, _⟩ := septic_axes_as_triples hJ₀.1 hJ₀.2.1 (hs _ hJ₀)
    exact middle_odd_eval_even_pos J h₆ he
  exact balanced_exclusion_of_root_charts R F hB₆ zero_lt_one hH₆ zero_lt_one hBe
    (by simpa only [map_one, one_mul] using hBo)
    hFe (by simpa only [map_one, one_mul] using hFo)
    ((rEven 0 0).1 (by decide)) ((sEven 0 0 (by decide)).2 (by decide))
    ((sEven 1 0 (by decide)).1 (by decide)) ((rOdd 1 0).2 (by decide)) ((rOdd 2 0).1 (by decide))
    ((sEven 2 1 (by decide)).2 (by decide)) ((sEven 3 1 (by decide)).1 (by decide))
    ((rEven 3 1).2 (by decide)) ((sOdd 2 0 (by decide)).2 (by decide))
    ((sOdd 3 0 (by decide)).1 (by decide)) hez hek hkf hfc hcj hjr
    (by rw [hQm.leadingCoeff]; exact zero_lt_one) hQd hQ₀ hLa hLb hQu hQv (hcontact 4) (hcontact 5)
    hnQ hnL hnM hQeval hMeval hdiff hep ((oddWidth_degree K).trans (by decide))
    (oddWidth_coeff_nonneg K) (fun _ ht ↦ (parity_widths_pos hs hf ht).2)
    (fun _ ht ↦ (parity_widths_pos hs hf ht).1) hUdeg hU₀ hUk hUj

end

end SPR.N7
