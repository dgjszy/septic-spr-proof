import SPR.N7.LastWordPhysicalChargeReadout
import SPR.N7.DirectLastActualChord
import SPR.N7.OriginLastActualChord

/-!
# Both original words recover their exact physical upper charges

The original square spectra and their vanishing jets use the same
ordinary odd width and the same seven contacts as the strict chord.
Both adapters retain the actual lower quadratic's real normalization.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The original direct word supplies the strict chord and both physical charges. -/
theorem FiniteContactWitness.direct_last_physical_charges {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])
    {Q : DirectLastSpectra K B.core} (R : DirectLastSourceRoots Q)
    (hx : Q.x = (fun i ↦ T.frequency (directLastRow i) ^ 2))
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    {α β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hG : Q.H = C (Q.gain * κ) * ((X - C α) ^ 2 + C (β ^ 2))) :
    Nonempty (LastWordPhysicalChargeReadout Q.p Q.x R.u R.v α β (oddWidth K)) := by
  obtain ⟨_, hdeg, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hdeg.trans_le (by decide)
  let V := oddWidth K
  have hH (t : ℝ) : 0 < Q.H.eval t := by
    rw [hG]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X]
    exact mul_pos (mul_pos Q.gain_pos hκ) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ))
  have hDelta {e : Bool} : directLastUpperSpectrum K B.core e = directLastSpectrum K B.core e +
      X * ((C R.gain * ((X - C R.u) * (X - C R.v))) * V) := by
    rw [directLastUpperSpectrum_eq K hb, R.reference_odd]
  have hearly := lastWord_physical_early_shape Q.upper_factor (hDelta (e := true))
  have hlate := lastWord_physical_late_shape Q.lower_factor (hDelta (e := false))
  obtain ⟨hB₀, hB₁, hC₀, hC₁⟩ := T.direct_last_upper_jets hs hf D B hk hw
  have hB₀' : (directLastUpperSpectrum K B.core true).eval (Q.x 2) = 0 := by
    simpa only [hx] using hB₀
  have hB₁' : (directLastUpperSpectrum K B.core true).derivative.eval (Q.x 2) = 0 := by
    simpa only [hx] using hB₁
  have hC₀' : (directLastUpperSpectrum K B.core false).eval (Q.x 3) = 0 := by
    simpa only [hx] using hC₀
  have hC₁' : (directLastUpperSpectrum K B.core false).derivative.eval (Q.x 3) = 0 := by
    simpa only [hx] using hC₁
  have hY : (Q.p 1 - Q.x 0) * (Q.p 1 - Q.x 1) * (Q.x 6 - Q.p 1) =
      (Q.x 4 - Q.p 1) * (Q.x 5 - Q.p 1) * √(Q.H.eval (Q.p 1) / Q.gain) := by
    have he := Q.signed_amplitudes hb 1
    simp only [DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair,
      eval_mul, eval_sub, eval_X, eval_C, DirectLastSpectra.residualAmplitude] at he
    linear_combination he
  have hchord := T.direct_last_actual_chord hs hf D B hk hw R hx hub hby hyc hcv hH
  exact lastWord_physical_charge_readout Q.p_pos Q.x_order Q.p_first hby hyc Q.second_p Q.p_last
    hub hcv hβ hκ Q.gain_pos R.gain_pos ((oddWidth_degree K).trans (by decide)) (oddWidth_coeff_nonneg K)
    ((parity_widths_pos hs hf (Q.x_pos 2)).2) ((parity_widths_pos hs hf (Q.x_pos 3)).2) hG hY hearly hlate hB₀' hB₁' hC₀' hC₁' hchord


/-- The original origin word supplies the strict chord and both physical charges. -/
theorem FiniteContactWitness.origin_last_physical_charges {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5])
    {Q : OriginLastSpectra K B.core} (R : OriginLastSourceRoots Q)
    (hx : Q.x = (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹))
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    {α β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hG : Q.H = C (Q.gain * κ) * ((X - C α) ^ 2 + C (β ^ 2))) :
    Nonempty (LastWordPhysicalChargeReadout Q.p Q.x R.u R.v α β (reciprocalOddWidth K)) := by
  obtain ⟨_, hdeg, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 6 := hdeg.le
  let V := reciprocalOddWidth K
  have hH (t : ℝ) : 0 < Q.H.eval t := by
    rw [hG]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X]
    exact mul_pos (mul_pos Q.gain_pos hκ) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ))
  have hDelta {e : Bool} : originLastUpperSpectrum K B.core e = originLastSpectrum K B.core e +
      X * ((C R.referenceGain * ((X - C R.u) * (X - C R.v))) * V) := by
    rw [originLastUpperSpectrum_eq K hb, R.reference_odd]
  have hearly := lastWord_physical_early_shape Q.upper_factor (hDelta (e := true))
  have hlate := lastWord_physical_late_shape Q.lower_factor (hDelta (e := false))
  obtain ⟨hB₀, hB₁, hC₀, hC₁⟩ := T.origin_last_upper_jets hs hf D B hk hw
  have hB₀' : (originLastUpperSpectrum K B.core true).eval (Q.x 2) = 0 := by
    simpa only [hx] using hB₀
  have hB₁' : (originLastUpperSpectrum K B.core true).derivative.eval (Q.x 2) = 0 := by
    simpa only [hx] using hB₁
  have hC₀' : (originLastUpperSpectrum K B.core false).eval (Q.x 3) = 0 := by
    simpa only [hx] using hC₀
  have hC₁' : (originLastUpperSpectrum K B.core false).derivative.eval (Q.x 3) = 0 := by
    simpa only [hx] using hC₁
  have hY : (Q.p 1 - Q.x 0) * (Q.p 1 - Q.x 1) * (Q.x 6 - Q.p 1) =
      (Q.x 4 - Q.p 1) * (Q.x 5 - Q.p 1) * √(Q.H.eval (Q.p 1) / Q.gain) := by
    have he := Q.signed_amplitudes hb 1
    simp only [OriginLastSpectra.upperCubic, OriginLastSpectra.lowerPair,
      eval_mul, eval_sub, eval_X, eval_C, OriginLastSpectra.residualAmplitude] at he
    linear_combination he
  have hchord := T.origin_last_actual_chord hs hf D B hk hw R hx hub hby hyc hcv hH
  exact lastWord_physical_charge_readout Q.p_pos Q.x_order Q.p_first hby hyc Q.second_p Q.p_last
    hub hcv hβ hκ Q.gain_pos R.referenceGain_pos (reciprocalOddWidth_degree K) (reciprocalOddWidth_coeff_nonneg K)
    (reciprocalOddWidth_pos hs hf (Q.x_pos 2)) (reciprocalOddWidth_pos hs hf (Q.x_pos 3)) hG hY hearly hlate hB₀' hB₁' hC₀' hC₁' hchord

end SPR.N7
