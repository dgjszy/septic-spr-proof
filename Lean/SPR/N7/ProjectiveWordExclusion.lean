import SPR.N7.InteriorWordGeometry
import SPR.N7.SepticAxisGeometry
import SPR.N7.ProjectiveContactChart

/-!
# Exclusion of the actual word 11223345 with negative first height

The last contact now belongs to the lower odd corner. The middle
reference pole is strictly positive on both spectra, and the last
source even root precedes the last contact. These two facts select the
projective price comparison for the same original odd width.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1000000 in
-- The concrete cells select the original common even endpoint.
/-- An actual eight-positive certificate with negative first height cannot have word `11223345`. -/
theorem projective_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = false) (hword : T.phaseWord B = [1, 1, 2, 2, 3, 3, 4, 5]) :
    False := by
  let row : Fin 5 → Fin 8 := ![0, 1, 2, 3, 7]
  let rc : Fin 5 → ℕ := ![1, 1, 2, 2, 5]
  let sc : Fin 5 → ℕ := ![0, 2, 1, 3, 6]
  let upper : Fin 5 → Bool := ![false, false, true, true, false]
  let ω (i : Fin 5) := T.frequency (row i)
  let x (i : Fin 5) := (ω i)^2
  have rows (i : Fin 5) : 0 < ω i ∧ InPhaseCell (rc i) (rootPhase B.core (ω i)) ∧
      InPhaseCell (sc i) (rootPhase (parityCorner K true (upper i)) (ω i)) ∧
      T.denominator (row i) = parityCorner K true (upper i) := by
    have hr : (T.phaseWord B)[(row i).val]? = some (rc i) := by rw [hword]; fin_cases i <;> rfl
    have hp : (sc i : ℤ) = sourceCellPrediction T.firstHeightPositive (row i).val (rc i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk (row i) hr hp
    have he : quadrantEvenNegative (rc i) = true := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rc i) = upper i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  let H := parityCorner K true true
  have hH := parityCorner_mem K true true
  let F := sourceRoots hs hH
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ rc i → R.even j < x i) ∧ (rc i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rOdd (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 2 ≤ rc i → R.odd j < x i) ∧ (rc i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have fEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ sc i → F.even j < x i) ∧ (sc i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K true (upper i)
    have he : (sourceRoots hs hc).even = F.even := by
      apply evenRoots_eq_of_evenAxis_eq hs hc
      rw [evenAxis_parityCorner, evenAxis_parityCorner]
    rw [← he]
    exact septic_even_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  let Q := pairingSpectrum 7 H B.core
  let L := pairingSpectrum 7 (parityCorner K true false) B.core
  have hL := parityCorner_mem K true false
  have hnQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk hH ht
  have hnL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk hL ht
  obtain ⟨hQm, hQd, _⟩ := interior_core_spectrum_shape hs hf D B hk hH
  obtain ⟨hLm, hLd, hL₀⟩ := interior_core_spectrum_shape hs hf D B hk hL
  have hzero (i : Fin 5) :
      (pairingSpectrum 7 (parityCorner K true (upper i)) B.core).eval (x i) = 0 := by
    have hz := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk (row i))
    rwa [(rows i).2.2.2] at hz
  have hQu : Q.eval (x 2) = 0 := hzero 2
  have hQv : Q.eval (x 3) = 0 := hzero 3
  have hLa : L.eval (x 0) = 0 := hzero 0
  have hLb : L.eval (x 1) = 0 := hzero 1
  have hLw : L.eval (x 4) = 0 := hzero 4
  have hvr := (rEven 3 1).2 (by decide)
  have hvc := hvr.trans (R.even_before_odd 1 1 (by decide))
  have hf₂v := (fEven 3 1).1 (by decide)
  have hzw := (fEven 4 2).1 (by decide)
  have hwC := (rOdd 4 2).2 (by decide)
  let A := referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)
  have hA (t : ℝ) : A.eval t = t * (oddAxis B.core).eval t := by
    rw [referenceQuartic_eval, septic_odd_axis_eval B.monic hcore B.hurwitz]
    ring
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * (oddWidth K).eval t := by
    rw [hA]
    exact interior_corner_add_odd_width hs hf D B hk true ht
  have hW (t : ℝ) (ht : 0 < t) : 0 < (oddWidth K).eval t := (parity_widths_pos hs hf ht).2
  obtain ⟨hB₆, hBfac⟩ := septic_even_axis_eval_scaled B.monic hcore B.hurwitz
  obtain ⟨hH₆, hHfac⟩ := septic_even_axis_eval_scaled hH.1 hH.2.1 (hs _ hH)
  have hefactor (t : ℝ) : (evenEnd K true).eval t =
      H.coeff 6 * ((F.even 0 - t) * (F.even 1 - t) * (F.even 2 - t)) := by
    rw [← evenAxis_parityCorner K true true]
    exact hHfac t
  have atOdd (j : Fin 3) : Q.eval (R.odd j) =
      (evenAxis B.core).eval (R.odd j) * (evenEnd K true).eval (R.odd j) := by
    have h := interior_corner_spectrum_eval hs hf D B hk true true (R.odd_pos j).le
    have hz : (oddAxis B.core).eval (R.odd j) = 0 := by
      rw [septic_odd_axis_eval B.monic hcore B.hurwitz]
      change (R.odd 0 - R.odd j) * (R.odd 1 - R.odd j) * (R.odd 2 - R.odd j) = 0
      fin_cases j <;> simp
    rwa [hz, mul_zero, zero_mul, add_zero] at h
  have hcz : R.odd 1 < F.even 2 := by
    have hc₂ := R.odd_pos 1
    have hpos := upper_spectrum_pos_at_reference_middle hc₂ (R.odd_order (by decide : (0 : Fin 3) < 1))
      (R.odd_order (by decide : (1 : Fin 3) < 2)) hnL hnQ hdiff (hW _ hc₂)
    rw [atOdd 1] at hpos
    have hBpos : 0 < (evenAxis B.core).eval (R.odd 1) := by
      rw [hBfac]
      exact mul_pos hB₆ (mul_pos (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.even_before_odd 0 1 (by decide)))
        (sub_neg.mpr (R.even_before_odd 1 1 (by decide))))
        (sub_pos.mpr (R.odd_before_even 1 2 (by decide))))
    have hFpos := pos_of_mul_pos_right hpos hBpos.le
    rw [hefactor, ← mul_assoc] at hFpos
    have hf₂ := hf₂v.trans hvc
    have hf₁ := (F.even_order (by decide : (0 : Fin 3) < 1)).trans hf₂
    exact sub_pos.mp (pos_of_mul_pos_right hFpos
      (mul_pos hH₆ (mul_pos_of_neg_of_neg (sub_neg.mpr hf₁) (sub_neg.mpr hf₂))).le)
  let k := B.core.coeff 6 * H.coeff 6
  have hpoles (i : Fin 4) :
      let t := (![0, R.odd 0, R.odd 1, R.odd 2] : Fin 4 → ℝ) i
      Q.eval t = (C k * sourceTriple (R.even 0) (R.even 1) (R.even 2)).eval t *
        (sourceTriple (F.even 0) (F.even 1) (F.even 2)).eval t := by
    let t := (![0, R.odd 0, R.odd 1, R.odd 2] : Fin 4 → ℝ) i
    have h : Q.eval t = (evenAxis B.core).eval t * (evenEnd K true).eval t := by
      fin_cases i
      · change Q.eval 0 = _
        simpa using interior_corner_spectrum_eval hs hf D B hk true true (x := 0) le_rfl
      · exact atOdd 0
      · exact atOdd 1
      · exact atOdd 2
    change Q.eval t = _
    rw [h, hBfac, hefactor, eval_mul, eval_C, sourceTriple_eval, sourceTriple_eval]
    dsimp only [k]
    ring
  exact projective_exclusion_of_corner_spectra K (R.even_pos 0) ((rEven 0 0).1 (by decide))
    ((fEven 0 0).2 (by decide)) ((fEven 1 0).1 (by decide)) ((rOdd 1 0).2 (by decide))
    ((rOdd 2 0).1 (by decide)) ((fEven 2 1).2 (by decide)) hf₂v hvr
    (R.even_before_odd 1 1 (by decide)) hcz hzw hwC (R.odd_before_even 1 2 (by decide))
    (R.even_before_odd 2 2 (by decide)) (mul_pos hB₆ hH₆) hQm hQd hLm hLd hL₀
    hQu hQv hLa hLb hLw hnQ hnL hdiff hW hpoles

end

end SPR.N7
