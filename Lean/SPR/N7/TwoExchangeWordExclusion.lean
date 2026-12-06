import SPR.N7.InteriorWordGeometry
import SPR.N7.SepticAxisGeometry
import SPR.N7.TwoExchangeSpectra

/-!
# Two actual eight-contact words excluded by source-root exchange

The rows at positions 2, 3, 4, 5, and 8 of each word supply the same
five contact cells. The actual corners share their upper even axis,
and their spectra differ by the ordinary odd width of the original box.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1000000 in
-- Five concrete phase cells give the common root geometry of both words.
/-- Neither `01122346` nor `01122446` can occur in an actual eight-positive
certificate with positive first height. -/
theorem twoExchange_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = true)
    (hword : T.phaseWord B = [0, 1, 1, 2, 2, 3, 4, 6] ∨
      T.phaseWord B = [0, 1, 1, 2, 2, 4, 4, 6]) : False := by
  let row : Fin 5 → Fin 8 := ![1, 2, 3, 4, 7]
  let rCell : Fin 5 → ℕ := ![1, 1, 2, 2, 6]
  let sCell : Fin 5 → ℕ := ![0, 2, 1, 3, 5]
  let upper : Fin 5 → Bool := ![false, false, true, true, true]
  let ω (i : Fin 5) := T.frequency (row i)
  let x (i : Fin 5) := (ω i)^2
  have rows (i : Fin 5) : 0 < ω i ∧ InPhaseCell (rCell i) (rootPhase B.core (ω i)) ∧
      InPhaseCell (sCell i) (rootPhase (parityCorner K true (upper i)) (ω i)) ∧
      T.denominator (row i) = parityCorner K true (upper i) := by
    have hr : (T.phaseWord B)[(row i).val]? = some (rCell i) := by
      rcases hword with hw | hw <;> rw [hw] <;> fin_cases i <;> rfl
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
  let H := parityCorner K true true
  have hH := parityCorner_mem K true true
  let F := sourceRoots hs hH
  have hsame (o : Bool) : (sourceRoots hs (parityCorner_mem K true o)).even = F.even := by
    apply evenRoots_eq_of_evenAxis_eq hs (parityCorner_mem K true o)
    rw [evenAxis_parityCorner, evenAxis_parityCorner]
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ rCell i → R.even j < x i) ∧
        (rCell i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rOdd (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 2 ≤ rCell i → R.odd j < x i) ∧
        (rCell i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have fEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ sCell i → F.even j < x i) ∧
        (sCell i < 2 * j.val + 1 → x i < F.even j) := by
    rw [← hsame (upper i)]
    have hmem := parityCorner_mem K true (upper i)
    exact septic_even_root_cell hmem.1 hmem.2.1 (hs _ hmem) j (rows i).1 (rows i).2.2.1
  have contactOrder : StrictMono x := by
    intro i j hij
    apply T.ordered _ (interior_word_row_mem hs hf D B hk _) _
      (interior_word_row_mem hs hf D B hk _)
    fin_cases i <;> fin_cases j <;> simp [row] at hij ⊢ <;> decide
  let Q := pairingSpectrum 7 H B.core
  let L := pairingSpectrum 7 (parityCorner K true false) B.core
  have hnQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk hH ht
  have hnL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t :=
    interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true false) ht
  obtain ⟨hQm, hQd, hQ₀⟩ := interior_core_spectrum_shape hs hf D B hk hH
  have hzero (i : Fin 5) :
      (pairingSpectrum 7 (parityCorner K true (upper i)) B.core).eval (x i) = 0 := by
    have hz := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk (row i))
    rwa [(rows i).2.2.2] at hz
  have hQu : Q.eval (x 2) = 0 := hzero 2
  have hQv : Q.eval (x 3) = 0 := hzero 3
  have hQw : Q.eval (x 4) = 0 := hzero 4
  have hLa : L.eval (x 0) = 0 := hzero 0
  have hLb : L.eval (x 1) = 0 := hzero 1
  have hcu := (rOdd 2 0).1 (by decide)
  have hvr := (rEven 3 1).2 (by decide)
  have hCw := (rOdd 4 2).1 (by decide)
  have hc₂₃ := R.odd_order (show (1 : Fin 3) < 2 by decide)
  have hvc := hvr.trans (R.even_before_odd 1 1 (by decide))
  have huf₂ := (fEven 2 1).2 (by decide)
  have hf₂v := (fEven 3 1).1 (by decide)
  have hf₁b := (fEven 1 0).1 (by decide)
  let A := referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)
  have hA (t : ℝ) : A.eval t = t * (oddAxis B.core).eval t := by
    rw [referenceQuartic_eval, septic_odd_axis_eval B.monic hcore B.hurwitz]
    change t * (R.odd 0 - t) * (R.odd 1 - t) * (R.odd 2 - t) = _
    ring
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * (oddWidth K).eval t := by
    rw [hA]
    exact interior_corner_add_odd_width hs hf D B hk true ht
  obtain ⟨hB₆, hBfactor⟩ := septic_even_axis_eval_scaled B.monic hcore B.hurwitz
  obtain ⟨hH₆, hHfactor⟩ := septic_even_axis_eval_scaled hH.1 hH.2.1 (hs _ hH)
  have hefactor (t : ℝ) : (evenEnd K true).eval t =
      H.coeff 6 * ((F.even 0 - t) * (F.even 1 - t) * (F.even 2 - t)) := by
    rw [← evenAxis_parityCorner K true true]
    exact hHfactor t
  obtain ⟨β, hβ, hQfactor⟩ := eightTail_three_contact_factor hQm hQd hQ₀ hnQ
    (sq_pos_of_pos (rows 2).1) (contactOrder (by decide : (2 : Fin 5) < 3))
    (contactOrder (by decide : (3 : Fin 5) < 4)) hQu hQv hQw
  have hQpos {t : ℝ} (ht₀ : x 3 < t) (ht₁ : t < x 4) : 0 < Q.eval t := by
    have ht₂ := (contactOrder (by decide : (2 : Fin 5) < 3)).trans ht₀
    have ht := (sq_pos_of_pos (rows 3).1).trans ht₀
    rw [hQfactor]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr (hβ.trans ht))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₂.ne.symm)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₀.ne.symm))) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₁.ne))
  have atOdd (j : Fin 3) : Q.eval (R.odd j) =
      (evenAxis B.core).eval (R.odd j) * (evenEnd K true).eval (R.odd j) := by
    have h := interior_corner_spectrum_eval hs hf D B hk true true (R.odd_pos j).le
    have hz : (oddAxis B.core).eval (R.odd j) = 0 := by
      rw [septic_odd_axis_eval B.monic hcore B.hurwitz]
      change (R.odd 0 - R.odd j) * (R.odd 1 - R.odd j) * (R.odd 2 - R.odd j) = 0
      fin_cases j <;> simp
    rwa [hz, mul_zero, zero_mul, add_zero] at h
  have z_bounds : R.odd 1 < F.even 2 ∧ F.even 2 < R.odd 2 := by
    have hre : (evenAxis B.core).eval (R.odd 1) > 0 := by
      rw [hBfactor]
      exact mul_pos hB₆ (mul_pos (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.even_before_odd 0 1 (by decide)))
        (sub_neg.mpr (R.even_before_odd 1 1 (by decide))))
        (sub_pos.mpr (R.odd_before_even 1 2 (by decide))))
    have hre' : (evenAxis B.core).eval (R.odd 2) < 0 := by
      rw [hBfactor]
      exact mul_neg_of_pos_of_neg hB₆ (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (R.even_before_odd 0 2 (by decide)))
        (sub_neg.mpr (R.even_before_odd 1 2 (by decide))))
        (sub_neg.mpr (R.even_before_odd 2 2 (by decide))))
    have hfe₁ : F.even 0 < x 3 := hf₁b.trans (contactOrder (by decide : (1 : Fin 5) < 3))
    have hprod (t : ℝ) (ht : x 3 < t) :
        0 < H.coeff 6 * ((F.even 0 - t) * (F.even 1 - t)) :=
      mul_pos hH₆ (mul_pos_of_neg_of_neg (sub_neg.mpr (hfe₁.trans ht)) (sub_neg.mpr (hf₂v.trans ht)))
    have hQ₁ := hQpos hvc (hc₂₃.trans hCw)
    have hQ₂ := hQpos (hvc.trans hc₂₃) hCw
    rw [atOdd 1] at hQ₁
    rw [atOdd 2] at hQ₂
    have hE₁ : 0 < (evenEnd K true).eval (R.odd 1) := pos_of_mul_pos_right hQ₁ hre.le
    have hE₂ : (evenEnd K true).eval (R.odd 2) < 0 := neg_of_mul_pos_right hQ₂ hre'.le
    rw [hefactor, ← mul_assoc] at hE₁ hE₂
    refine ⟨sub_pos.mp (pos_of_mul_pos_right hE₁ (hprod _ hvc).le), sub_neg.mp ?_⟩
    exact ((mul_neg_iff.mp hE₂).resolve_right fun h ↦
      (hprod _ (hvc.trans hc₂₃)).not_gt h.1).2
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
    rw [h, hBfactor, hefactor, eval_mul, eval_C, sourceTriple_eval, sourceTriple_eval]
    dsimp only [k]
    ring
  exact twoExchange_exclusion_of_corner_spectra K (R.even_pos 0) ((rEven 0 0).1 (by decide))
    ((fEven 0 0).2 (by decide)) hf₁b ((rOdd 1 0).2 (by decide)) hcu huf₂ hf₂v hvr
    (R.even_before_odd 1 1 (by decide)) z_bounds.1 z_bounds.2 (R.odd_before_even 1 2 (by decide))
    (R.even_before_odd 2 2 (by decide)) hCw (mul_pos hB₆ hH₆) hQm hQd hQ₀ hQu hQv hQw hLa hLb
    hnQ hnL hdiff hpoles

end

end SPR.N7
