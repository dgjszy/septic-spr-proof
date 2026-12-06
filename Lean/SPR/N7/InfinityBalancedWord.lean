import SPR.General.RadiusBound.NominalAxes
import SPR.N7.EndpointReferenceSpectra
import SPR.N7.TwoPoleRootCharts

/-!
# The direct infinity word 1122334

Seven original finite rows determine the actual corner spectra and the
interlacing root order of the E05 chart. The last row bounds the lower
middle odd root from below. The strict sign at the last reference even
root bounds it from above.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1600000 in
-- The concrete seven rows are read together with the four actual corner spectra.
/-- The original infinity certificate cannot read `1122334`. -/
theorem infinity_balanced_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 2, 3, 3, 4]) : False := by
  let rc : Fin 7 → ℕ := ![1, 1, 2, 2, 3, 3, 4]
  let sc : Fin 7 → ℕ := ![0, 2, 1, 3, 2, 4, 3]
  let ev : Fin 7 → Bool := ![true, true, true, true, false, false, false]
  let od : Fin 7 → Bool := ![false, false, true, true, true, true, false]
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let atWord (i : Fin 7) : Fin kind.rows := ⟨i, by rw [show kind = .infinity from hk]; exact i.isLt⟩
  let row (i : Fin 7) : Fin 8 := Fin.castLE (by decide) i
  have row_eq (i : Fin 7) : kind.rowIndex (atWord i) = row i := by
    apply Fin.ext
    change kind.offset + i.val = i.val
    simp [show kind = .infinity from hk, PhaseWordKind.offset]
  have row_mem (i : Fin 7) : row i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (atWord i))
  have hfirst : T.firstHeightPositive = false :=
    decide_eq_false (not_lt.mpr ((T.first_height_at_endpoint hs hf D B).2 hk).le)
  obtain ⟨hor, hcore, _⟩ := infinity_reference_core_geometry hs hf D B hk
  let x (i : Fin 7) := (T.frequency (row i))^2
  have rows (i : Fin 7) : 0 < T.frequency (row i) ∧ InPhaseCell (rc i) (rootPhase B.core (T.frequency (row i))) ∧
      InPhaseCell (sc i) (rootPhase (parityCorner K (ev i) (od i)) (T.frequency (row i))) ∧
      T.denominator (row i) = parityCorner K (ev i) (od i) := by
    have hr : (T.phaseWord B)[i.val]? = some (rc i) := by rw [hword]; fin_cases i <;> rfl
    have hp : (sc i : ℤ) = sourceCellPrediction T.firstHeightPositive i.val (rc i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    have hh := T.word_row_geometry hs hf D B (atWord i) hr hp
    change 0 < T.frequency (kind.rowIndex (atWord i)) ∧
      InPhaseCell (rc i) (B.angle (T.frequency (kind.rowIndex (atWord i)))) ∧
      InPhaseCell (sc i) (rootPhase (T.denominator (kind.rowIndex (atWord i)))
        (T.frequency (kind.rowIndex (atWord i)))) ∧
      T.denominator (kind.rowIndex (atWord i)) =
        parityCorner K (quadrantEvenNegative (rc i)) (quadrantOddNegative (rc i)) at hh
    rw [row_eq] at hh
    obtain ⟨hw, href, hden, hc⟩ := hh
    simp only [ReferencePhase.angle, hor, Bool.false_eq_true, if_false, add_zero] at href
    have he : quadrantEvenNegative (rc i) = ev i := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rc i) = od i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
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
  have rEven (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ rc i → R.even j < x i) ∧ (rc i < 2 * j.val + 1 → x i < R.even j) :=
    sextic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rOdd (i : Fin 7) (j : Fin 2) :
      (2 * j.val + 2 ≤ rc i → R.odd j < x i) ∧ (rc i < 2 * j.val + 2 → x i < R.odd j) :=
    sextic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have sEven (i : Fin 7) (j : Fin 3) (he : ev i = true) :
      (2 * j.val + 1 ≤ sc i → F.even j < x i) ∧ (sc i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K (ev i) (od i)
    have he' : (sourceRoots hs hc).even = F.even := by
      apply evenRoots_eq_of_evenAxis_eq hs hc
      rw [evenAxis_parityCorner, evenAxis_parityCorner, he]
    rw [← he']
    exact septic_even_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  have sOdd (i : Fin 7) (j : Fin 3) (ho : od i = true) :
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
  let A := twoPoleReference (R.odd 0) (R.odd 1)
  let V := C (B.core.coeff 5) * oddWidth K
  let U := evenEnd K false
  let N := pairingSpectrum 7 J₀ B.core
  have hnQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t := infinity_core_spectrum_nonneg hs hf D B hk hH ht
  have hnL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := infinity_core_spectrum_nonneg hs hf D B hk hA₀ ht
  have hnM (t : ℝ) (ht : 0 ≤ t) : 0 ≤ M.eval t := infinity_core_spectrum_nonneg hs hf D B hk hE₀ ht
  have hnN (t : ℝ) (ht : 0 ≤ t) : 0 ≤ N.eval t :=
    infinity_core_spectrum_nonneg hs hf D B hk hJ₀ ht
  obtain ⟨hQd, hQlead⟩ := infinity_spectrum_degree_and_coeff hH.2.1.le hcore.le
  have hcore₇ : B.core.natDegree ≤ 7 := hcore.trans_le (by decide)
  have hQ₀ : 0 < Q.eval 0 := by
    rw [septic_spectrum_axes_of_degree hH.2.1.le hcore₇ le_rfl, zero_mul, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    exact mul_pos (evenAxis_coeff_zero_pos B.monic B.hurwitz)
      (evenAxis_coeff_zero_pos hH.1 (hs _ hH))
  have hcontact (i : Fin 7) :
      (pairingSpectrum 7 (parityCorner K (ev i) (od i)) B.core).eval (x i) = 0 := by
    have hz := T.infinity_core_spectrum_zero hs hf D B hk (row_mem i)
    rwa [(rows i).2.2.2] at hz
  have hLa : L.eval (x 0) = 0 := hcontact 0
  have hLb : L.eval (x 1) = 0 := hcontact 1
  have hQu : Q.eval (x 2) = 0 := hcontact 2
  have hQv : Q.eval (x 3) = 0 := hcontact 3
  obtain ⟨hr, hBe, hBo⟩ := sextic_axes_as_factors B.monic hcore B.hurwitz
  obtain ⟨hH₆, hFe, hFo⟩ := septic_axes_as_triples hH.1 hH.2.1 (hs _ hH)
  have hA (t : ℝ) : A.eval t * B.core.coeff 5 = t * (oddAxis B.core).eval t := by
    rw [twoPoleReference_eval, hBo]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  have corner (e o : Bool) (t : ℝ) (ht : 0 ≤ t) :
      (pairingSpectrum 7 (parityCorner K e o) B.core).eval t =
        (evenAxis B.core).eval t * (evenEnd K e).eval t +
        t * (oddAxis B.core).eval t * (oddEnd K o).eval t := by
    rw [septic_spectrum_axes_of_degree (parityCorner_mem K e o).2.1.le hcore₇ ht,
      evenAxis_parityCorner, oddAxis_parityCorner]
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * V.eval t := by
    change (pairingSpectrum 7 (parityCorner K true true) B.core).eval t =
      (pairingSpectrum 7 (parityCorner K true false) B.core).eval t + A.eval t * V.eval t
    rw [corner true true t ht, corner true false t ht, show V.eval t =
      B.core.coeff 5 * (oddWidth K).eval t by simp [V], ← mul_assoc (A.eval t), hA,
      ← eval_oddEnd_sub_oddEnd]
    ring
  have hep (t : ℝ) (ht : 0 ≤ t) :
      Q.eval t = M.eval t + (evenAxis B.core).eval t * (evenWidth K).eval t := by
    change (pairingSpectrum 7 (parityCorner K true true) B.core).eval t =
      (pairingSpectrum 7 (parityCorner K false true) B.core).eval t + _
    rw [corner true true t ht, corner false true t ht, ← eval_evenEnd_sub_evenEnd]
    ring
  have hQeval (t : ℝ) (ht : 0 ≤ t) : Q.eval t =
      (evenAxis B.core).eval t * (evenAxis H).eval t + t * (oddAxis B.core).eval t * (oddAxis H).eval t :=
    septic_spectrum_axes_of_degree hH.2.1.le hcore₇ ht
  have hMeval (t : ℝ) (ht : 0 ≤ t) : M.eval t =
      (evenAxis B.core).eval t * U.eval t + t * (oddAxis B.core).eval t * (oddAxis H).eval t := by
    rw [corner false true t ht, oddAxis_parityCorner]
  have hez := (rEven 4 1).1 (by decide)
  have hek := (sOdd 4 1 (by decide)).2 (by decide)
  have hkf := (sOdd 5 1 (by decide)).1 (by decide)
  have hfc := (rOdd 5 1).2 (by decide)
  have hcj : R.odd 1 < J.odd 1 :=
    ((rOdd 6 1).1 (by decide)).trans
      ((septic_odd_root_cell hJ₀.1 hJ₀.2.1 (hs _ hJ₀) 1 (rows 6).1 (rows 6).2.2.1).2 (by decide))
  have hep' (t : ℝ) (ht : 0 ≤ t) :
      L.eval t = N.eval t + (evenAxis B.core).eval t * (evenWidth K).eval t := by
    change (pairingSpectrum 7 (parityCorner K true false) B.core).eval t =
      (pairingSpectrum 7 (parityCorner K false false) B.core).eval t + _
    rw [corner true false t ht, corner false false t ht, ← eval_evenEnd_sub_evenEnd]
    ring
  have hBne : evenAxis B.core ≠ 0 := by
    intro h
    have hh := evenAxis_coeff_zero_pos B.monic B.hurwitz
    simp [h] at hh
  obtain ⟨hJ₆, hJe, hJo⟩ := septic_axes_as_triples hJ₀.1 hJ₀.2.1 (hs _ hJ₀)
  have hJodd := twoPole_source_odd_pos_at_last_even (P := A₀) R hr hBne hBo hnL hnN
    (fun _ ht ↦ septic_spectrum_axes_of_degree hA₀.2.1.le hcore₇ ht) hep'
    (parity_widths_pos hs hf (R.even_pos 2)).1
  have hJaxis : oddAxis A₀ = oddAxis J₀ := by
    rw [oddAxis_parityCorner, oddAxis_parityCorner]
  rw [hJaxis] at hJodd
  have hjr : J.odd 1 < R.even 2 := by
    have hj0 := (septic_odd_root_cell hJ₀.1 hJ₀.2.1 (hs _ hJ₀) 0 (rows 6).1
      (rows 6).2.2.1).1 (by decide)
    exact middle_source_odd_before_of_pos J zero_lt_one (by simpa only [map_one, one_mul] using hJo)
      (hj0.trans ((rEven 6 2).2 (by decide))) hJodd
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
    exact middle_odd_eval_even_pos J hJ₆ hJe
  have hB₆ : B.core.coeff 6 = 1 := hcore ▸ B.monic.coeff_natDegree
  have hH₇ : H.coeff 7 = 1 := hH.2.1 ▸ hH.1.coeff_natDegree
  change Q.coeff 6 = B.core.coeff 6 * H.coeff 6 - B.core.coeff 5 * H.coeff 7 at hQlead
  rw [hB₆, hH₇, one_mul, mul_one] at hQlead
  exact twoPole_exclusion_of_root_charts R F zero_lt_one hr hH₆ zero_lt_one
    (by simpa only [map_one, one_mul] using hBe) hBo hFe (by simpa only [map_one, one_mul] using hFo)
    ((rEven 0 0).1 (by decide)) ((sEven 0 0 (by decide)).2 (by decide))
    ((sEven 1 0 (by decide)).1 (by decide)) ((rOdd 1 0).2 (by decide)) ((rOdd 2 0).1 (by decide))
    ((sEven 2 1 (by decide)).2 (by decide)) ((sEven 3 1 (by decide)).1 (by decide))
    ((rEven 3 1).2 (by decide)) ((sOdd 2 0 (by decide)).2 (by decide))
    ((sOdd 3 0 (by decide)).1 (by decide)) hez hek hkf hfc hcj hjr
    hQd (by simpa only [one_mul, mul_one] using hQlead) hQ₀
    hLa hLb hQu hQv (hcontact 4) (hcontact 5)
    hnQ hnL hnM hQeval hMeval hdiff hep
    ((natDegree_C_mul_le _ _).trans ((oddWidth_degree K).trans (by decide)))
    (fun i ↦ by rw [coeff_C_mul]; exact mul_nonneg hr.le (oddWidth_coeff_nonneg K i))
    (fun _ ht ↦ by rw [eval_mul, eval_C]; exact mul_pos hr (parity_widths_pos hs hf ht).2)
    (fun _ ht ↦ (parity_widths_pos hs hf ht).1) hUdeg hU₀ hUk hUj

end

end SPR.N7
