import SPR.N7.LastWordEvenPhysicalMoving
import SPR.N7.DirectLastFeeReadings
import SPR.N7.OriginLastFeeReadings

/-!
# Both endpoint witnesses supply the actual late even moving gate

The two specializations recover the same ordinary width, same squared
spectra, and same five phase-cell signs in the original or reflected
coordinate of the witness.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The actual direct lower even root occurs after any admissible trial. -/
theorem FiniteContactWitness.direct_last_even_motion {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) (Q : DirectLastSpectra K B.core)
    (hx : Q.x = (fun i ↦ T.frequency (directLastRow i) ^ 2)) :
    let x := Q.p 0
    let y := Q.p 1
    let z := Q.p 2
    let S := Q.residualAmplitude
    let d := Q.x 4
    let L := S x + ((S y - S x) / (y - x)) * (d - x)
    let j := ((S z - S y) / (z - y) - (S y - S x) / (y - x)) / (z - x)
    0 < L → ∀ t ∈ Set.Ioo y d,
      (d - y) * (j * (d - x) * (z - d) / L) ≤ d - t → t < Q.x 3 := by
  obtain ⟨A⟩ := T.direct_last_even_corner_signs hs hf D B hk hw
  obtain ⟨_, hbd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hA : LastWordEvenCornerSigns (evenWidth K) Q.x := hx.symm ▸ A
  have hP : lastWordEvenUpperCubic (Q.x 0) (Q.x 1) (Q.x 6) = -Q.upperCubic := by
    unfold lastWordEvenUpperCubic DirectLastSpectra.upperCubic
    ring
  have hSpec := Q.square_difference (hbd.trans_le (by decide))
  have hS : C Q.gain * lastWordEvenUpperCubic (Q.x 0) (Q.x 1) (Q.x 6) ^ 2 -
      ((X - C (Q.x 4)) * (X - C (Q.x 5))) ^ 2 * Q.H =
      C 1 * sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K := by
    rw [hP, neg_sq, C_1, one_mul]
    exact hSpec
  have hWdeg : (evenWidth K).natDegree ≤ 3 := by
    unfold evenWidth
    compute_degree
  have hWcoeff (i : ℕ) : 0 ≤ (evenWidth K).coeff i := by
    simp only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h₀ := width_nonneg K 0
    have h₂ := width_nonneg K 2
    have h₄ := width_nonneg K 4
    have h₆ := width_nonneg K 6
    split_ifs <;> positivity
  exact lastWordEven_actual_moving_gate hA Q.x_order (Q.x_pos 0) Q.p_first Q.first_p Q.p_second
    Q.second_p Q.p_last Q.gain_pos zero_lt_one hWdeg hWcoeff
    (fun _ ht ↦ (parity_widths_pos hs hf ht).1) hS

/-- The actual reflected lower even root occurs after an admissible
trial in the same reciprocal coordinate, with the real positive scale. -/
theorem FiniteContactWitness.origin_last_even_motion {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) (Q : OriginLastSpectra K B.core)
    (hx : Q.x = (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹)) :
    let x := Q.p 0
    let y := Q.p 1
    let z := Q.p 2
    let S := Q.residualAmplitude
    let d := Q.x 4
    let L := S x + ((S y - S x) / (y - x)) * (d - x)
    let j := ((S z - S y) / (z - y) - (S y - S x) / (y - x)) / (z - x)
    0 < L → ∀ t ∈ Set.Ioo y d,
      (d - y) * (j * (d - x) * (z - d) / L) ≤ d - t → t < Q.x 3 := by
  obtain ⟨A⟩ := T.origin_last_even_corner_signs hs hf D B hk hw
  obtain ⟨_, hbd, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hA : LastWordEvenCornerSigns (reciprocalEvenWidth K) Q.x := hx.symm ▸ A
  have hP : lastWordEvenUpperCubic (Q.x 0) (Q.x 1) (Q.x 6) = -Q.upperCubic := by
    unfold lastWordEvenUpperCubic OriginLastSpectra.upperCubic
    ring
  have hSpec := Q.square_difference hbd.le
  have hS : C Q.gain * lastWordEvenUpperCubic (Q.x 0) (Q.x 1) (Q.x 6) ^ 2 -
      ((X - C (Q.x 4)) * (X - C (Q.x 5))) ^ 2 * Q.H =
      C Q.scale * sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * reciprocalEvenWidth K := by
    rw [hP, neg_sq]
    exact hSpec
  exact lastWordEven_actual_moving_gate hA Q.x_order (Q.x_pos 0) Q.p_first Q.first_p Q.p_second
    Q.second_p Q.p_last Q.gain_pos Q.scale_pos (reciprocalEvenWidth_readout K).1
    (reciprocalEvenWidth_readout K).2.1 (fun _ ht ↦ reciprocalEvenWidth_pos hs hf ht) hS

end SPR.N7
