import SPR.N7.EightTailSaturation
import SPR.N7.InteriorWordGeometry
import SPR.N7.SepticAxisGeometry

/-!
# Two corner spectra at five actual contacts in the direct word

Two weak corner spectra share the same upper even axis. Three contacts
saturate the upper odd corner and two others factor the lower odd corner.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The common-even spectra and reference pole order read from the direct
five-row subconfiguration of the physical word. -/
structure DirectFiveSpectra (K : Box 7) (core : ℝ[X]) where
  poles : Fin 3 → ℝ
  nodes : Fin 5 → ℝ
  referenceEvenRoots : Fin 3 → ℝ
  upperEvenRoots : Fin 3 → ℝ
  residual : ℝ[X]
  β : ℝ
  beta_pos : 0 < β
  first_pole_pos : 0 < poles 0
  first_pole_before : poles 0 < nodes 0
  nodes_order : StrictMono nodes
  late_first_gap : nodes 1 < poles 1
  early_second_gap : poles 1 < nodes 2
  late_second_gap : nodes 3 < poles 2
  early_third_gap : poles 2 < nodes 4
  reference_even_pos : 0 < referenceEvenRoots 0
  reference_interlace :
    referenceEvenRoots 0 < poles 0 ∧ poles 0 < referenceEvenRoots 1 ∧
      referenceEvenRoots 1 < poles 1 ∧ poles 1 < referenceEvenRoots 2 ∧
        referenceEvenRoots 2 < poles 2
  reference_even_v : nodes 1 < referenceEvenRoots 1
  reference_even_a : referenceEvenRoots 2 < nodes 2
  first_even_pos : 0 < upperEvenRoots 0
  second_even_gap : nodes 0 < upperEvenRoots 1 ∧ upperEvenRoots 1 < nodes 1
  third_even_gap : nodes 2 < upperEvenRoots 2 ∧ upperEvenRoots 2 < nodes 3
  spectrum_difference : ∀ t : ℝ, 0 ≤ t →
    (pairingSpectrum 7 (parityCorner K true true) core).eval t =
      (pairingSpectrum 7 (parityCorner K true false) core).eval t +
        t * (oddAxis core).eval t * (oddWidth K).eval t
  reference_odd : ∀ t, (oddAxis core).eval t = (poles 0 - t) * (poles 1 - t) * (poles 2 - t)
  reference_even_scale_pos : 0 < core.coeff 6
  reference_even : ∀ t, (evenAxis core).eval t = core.coeff 6 *
    ((referenceEvenRoots 0 - t) * (referenceEvenRoots 1 - t) * (referenceEvenRoots 2 - t))
  upper_even_scale_pos : 0 < (parityCorner K true true).coeff 6
  upper_even : ∀ t, (evenEnd K true).eval t = (parityCorner K true true).coeff 6 *
    ((upperEvenRoots 0 - t) * (upperEvenRoots 1 - t) * (upperEvenRoots 2 - t))
  upper_on_axis : ∀ t, 0 ≤ t →
    (pairingSpectrum 7 (parityCorner K true true) core).eval t =
      (evenAxis core).eval t * (evenEnd K true).eval t +
        t * (oddAxis core).eval t * (oddEnd K true).eval t
  upper_factor : ∀ t, (pairingSpectrum 7 (parityCorner K true true) core).eval t =
    (t + β) * (t - nodes 0)^2 * (t - nodes 1)^2 * (t - nodes 4)^2
  residual_monic : residual.Monic
  residual_degree : residual.natDegree = 3
  residual_pos_zero : 0 < residual.eval 0
  residual_weak : ∀ t : ℝ, 0 ≤ t → 0 ≤ residual.eval t
  lower_factor : pairingSpectrum 7 (parityCorner K true false) core =
    ((X - C (nodes 2)) * (X - C (nodes 3)))^2 * residual

set_option maxHeartbeats 1000000 in
-- The five selected rows evaluate three finite phase-cell tables.
/-- The direct word gives five original rows with the same upper even
axis and with the indicated complete spectral factorizations. -/
theorem FiniteContactWitness.directFiveSpectra_of_word {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = true)
    (hword : T.phaseWord B = [0, 2, 2, 3, 4, 5, 5, 6]) :
    Nonempty (DirectFiveSpectra K B.core) := by
  let row : Fin 5 → Fin 8 := ![1, 2, 5, 6, 7]
  let rCell : Fin 5 → ℕ := ![2, 2, 5, 5, 6]
  let sCell : Fin 5 → ℕ := ![1, 3, 4, 6, 5]
  let upper : Fin 5 → Bool := ![true, true, false, false, true]
  let ω (i : Fin 5) := T.frequency (row i)
  let x (i : Fin 5) := (ω i)^2
  have rows (i : Fin 5) : 0 < ω i ∧ InPhaseCell (rCell i) (rootPhase B.core (ω i)) ∧
      InPhaseCell (sCell i) (rootPhase (parityCorner K true (upper i)) (ω i)) ∧
      T.denominator (row i) = parityCorner K true (upper i) := by
    have hr : (T.phaseWord B)[(row i).val]? = some (rCell i) := by
      rw [hword]
      fin_cases i <;> rfl
    have hsrc : (sCell i : ℤ) = sourceCellPrediction T.firstHeightPositive (row i).val (rCell i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk (row i) hr hsrc
    have he : quadrantEvenNegative (rCell i) = true := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rCell i) = upper i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  have rOdd (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 2 ≤ rCell i → R.odd j < x i) ∧
        (rCell i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ rCell i → R.even j < x i) ∧
        (rCell i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  let F := sourceRoots hs (parityCorner_mem K true true)
  have commonEven (o : Bool) : (sourceRoots hs (parityCorner_mem K true o)).even = F.even := by
    apply evenRoots_eq_of_evenAxis_eq hs (parityCorner_mem K true o)
    rw [evenAxis_parityCorner, evenAxis_parityCorner]
  have fEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ sCell i → F.even j < x i) ∧
        (sCell i < 2 * j.val + 1 → x i < F.even j) := by
    rw [← commonEven (upper i)]
    have hmem := parityCorner_mem K true (upper i)
    exact septic_even_root_cell hmem.1 hmem.2.1 (hs _ hmem) j (rows i).1 (rows i).2.2.1
  have contactOrder : StrictMono x := by
    intro i j hij
    apply T.ordered _ (interior_word_row_mem hs hf D B hk _) _
      (interior_word_row_mem hs hf D B hk _)
    fin_cases i <;> fin_cases j <;> simp [row] at hij ⊢ <;> decide
  have hzero (i : Fin 5) :
      (pairingSpectrum 7 (parityCorner K true (upper i)) B.core).eval (x i) = 0 := by
    have hz := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk (row i))
    rwa [(rows i).2.2.2] at hz
  let Q := pairingSpectrum 7 (parityCorner K true true) B.core
  let L := pairingSpectrum 7 (parityCorner K true false) B.core
  have hnQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true true) ht
  have hnL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true false) ht
  obtain ⟨hQm, hQd, hQ₀⟩ := interior_core_spectrum_shape hs hf D B hk
    (parityCorner_mem K true true)
  obtain ⟨hLm, hLd, hL₀⟩ := interior_core_spectrum_shape hs hf D B hk
    (parityCorner_mem K true false)
  obtain ⟨r, hr, hQ⟩ := eightTail_three_contact_factor hQm hQd hQ₀ hnQ
    (sq_pos_of_pos (rows 0).1) (contactOrder (by decide : (0 : Fin 5) < 1))
    (contactOrder (by decide : (1 : Fin 5) < 4)) (hzero 0) (hzero 1) (hzero 4)
  obtain ⟨P, hPm, hPd, hP₀, hPweak, hL⟩ := eightTail_two_contact_residual hLm hLd hL₀ hnL
    (sq_pos_of_pos (rows 2).1) (contactOrder (by decide : (2 : Fin 5) < 3)) (hzero 2) (hzero 3)
  obtain ⟨hB₆, hBe⟩ := septic_even_axis_eval_scaled B.monic hcore B.hurwitz
  have hHm := parityCorner_mem K true true
  obtain ⟨hH₆, hHe⟩ := septic_even_axis_eval_scaled hHm.1 hHm.2.1 (hs _ hHm)
  exact ⟨{
    poles := R.odd
    nodes := x
    referenceEvenRoots := R.even
    upperEvenRoots := F.even
    residual := P
    β := -r
    beta_pos := neg_pos.mpr hr
    first_pole_pos := R.odd_pos 0
    first_pole_before := (rOdd 0 0).1 (by decide)
    nodes_order := contactOrder
    late_first_gap := (rOdd 1 1).2 (by decide)
    early_second_gap := (rOdd 2 1).1 (by decide)
    late_second_gap := (rOdd 3 2).2 (by decide)
    early_third_gap := (rOdd 4 2).1 (by decide)
    reference_even_pos := R.even_pos 0
    reference_interlace := ⟨R.even_before_odd 0 0 (by decide), R.odd_before_even 0 1 (by decide),
      R.even_before_odd 1 1 (by decide), R.odd_before_even 1 2 (by decide),
      R.even_before_odd 2 2 (by decide)⟩
    reference_even_v := (rEven 1 1).2 (by decide)
    reference_even_a := (rEven 2 2).1 (by decide)
    first_even_pos := F.even_pos 0
    second_even_gap := ⟨(fEven 0 1).2 (by decide), (fEven 1 1).1 (by decide)⟩
    third_even_gap := ⟨(fEven 2 2).2 (by decide), (fEven 3 2).1 (by decide)⟩
    spectrum_difference := fun _ ht ↦ interior_corner_add_odd_width hs hf D B hk true ht
    reference_odd := septic_odd_axis_eval B.monic hcore B.hurwitz
    reference_even_scale_pos := hB₆
    reference_even := hBe
    upper_even_scale_pos := hH₆
    upper_even := fun t ↦ by rw [← evenAxis_parityCorner K true true]; exact hHe t
    upper_on_axis := fun _ ht ↦ interior_corner_spectrum_eval hs hf D B hk true true ht
    upper_factor := fun t ↦ by simpa only [sub_eq_add_neg] using hQ t
    residual_monic := hPm
    residual_degree := hPd
    residual_pos_zero := hP₀
    residual_weak := hPweak
    lower_factor := hL
  }⟩

end SPR.N7
