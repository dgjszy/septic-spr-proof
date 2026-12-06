import SPR.N7.SinglePoleOfActualSpectra
import SPR.N7.OriginGrowthPrices

/-!
# The normalized half-distance data from the six actual words

The original lower-even spectrum of the infinity chart and the
uniformly reflected lower-even spectrum of the origin chart each
retain their actual ordinary width and source roots.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Three actual infinity words produce the strict normalized
half-distance chart with their original spectral payments. -/
theorem FiniteContactWitness.infinity_growth_singlePole {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B ∈ infinityGrowthWords) :
    ∃ E : SinglePoleBaseline, E.u < 1 / 2 := by
  obtain ⟨E⟩ := T.infinity_growth_spectra hs hf D B hk hw
  obtain ⟨_, hcore, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hp : B.core.natDegree ≤ 7 := hcore.trans_le (by decide)
  let U := C (B.core.coeff 5) * oddWidth K
  have hUd : U.natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans ((oddWidth_degree K).trans (by decide))
  have hUn (i : ℕ) : 0 ≤ U.coeff i := by
    unfold U
    rw [coeff_C_mul]
    exact mul_nonneg E.gain_pos.le (oddWidth_coeff_nonneg K i)
  have hU (t : ℝ) (ht : 0 < t) : 0 < U.eval t := by
    unfold U
    rw [eval_mul, eval_C]
    exact mul_pos E.gain_pos (parity_widths_pos hs hf ht).2
  have hS : ((X - C (E.x 2)) * (X - C (E.x 3))) ^ 2 * E.H +
      X * ((X - C E.u) * (X - C E.v)) * U =
        ((X - C (E.x 0)) * (X - C (E.x 1))) ^ 2 * E.I := by
    have h := E.difference
    rw [E.early_factor, E.late_factor] at h
    change _ - _ = _ * U at h
    linear_combination -h
  exact singlePole_half_distance_of_spectra E.f_pos E.u_pos E.u_early E.middle_gap.1
    E.middle_gap.2 E.early_v E.v_late E.last_gap.1 E.last_gap.2 E.late_r E.source_gain_pos
    (evenAxis_degree_le hp) E.reference_u_neg E.reference_early_pos E.reference_late_pos
    E.source_even (E.late_spectrum_pos_at_u hs hf hp) E.late_factor
    (fun _ ht ↦ E.late_spectrum_eval_at_pole hp (by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht))
    E.H_degree E.I_degree hUd E.H_halfAxis E.I_halfAxis E.H_zero_pos hUn
    (hU _ (E.x_pos 2)) (hU _ (E.x_pos 3)) hS
    (InfinityGrowthSpectra.strict_tail_price hs hf D B hk E)

/-- Three actual origin words produce the strict normalized
half-distance chart using the same uniformly reflected data. -/
theorem FiniteContactWitness.origin_growth_singlePole {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B ∈ originGrowthWords) :
    ∃ E : SinglePoleBaseline, E.u < 1 / 2 := by
  obtain ⟨E⟩ := T.origin_growth_spectra hs hf D B hk hw
  obtain ⟨_, hcore, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hp : B.core.natDegree ≤ 6 := hcore.le
  have hp₇ : (B.core.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hp.trans (by decide)))
  let U := C E.gain * reciprocalOddWidth K
  have hUd : U.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (reciprocalOddWidth_degree K)
  have hUn (i : ℕ) : 0 ≤ U.coeff i := by
    unfold U
    rw [coeff_C_mul]
    exact mul_nonneg E.gain_pos.le (reciprocalOddWidth_coeff_nonneg K i)
  have hU (t : ℝ) (ht : 0 < t) : 0 < U.eval t := by
    unfold U
    rw [eval_mul, eval_C]
    exact mul_pos E.gain_pos (reciprocalOddWidth_pos hs hf ht)
  have hS : ((X - C (E.x 2)) * (X - C (E.x 3))) ^ 2 * E.H +
      X * ((X - C E.u) * (X - C E.v)) * U =
        ((X - C (E.x 0)) * (X - C (E.x 1))) ^ 2 * E.I := by
    have h := E.difference
    rw [E.early_factor, E.late_factor] at h
    change _ - _ = _ * U at h
    linear_combination -h
  exact singlePole_half_distance_of_spectra E.f_pos E.u_pos E.u_early E.middle_gap.1
    E.middle_gap.2 E.early_v E.v_late E.last_gap.1 E.last_gap.2 E.late_r E.source_gain_pos
    (evenAxis_degree_le hp₇) E.reference_u_neg E.reference_early_pos E.reference_late_pos
    E.source_even (E.late_spectrum_pos_at_u hs hf hp) E.late_factor
    (fun _ ht ↦ E.late_spectrum_eval_at_pole hp ht)
    E.H_degree E.I_degree hUd E.H_halfAxis E.I_halfAxis E.H_zero_pos hUn
    (hU _ (E.x_pos 2)) (hU _ (E.x_pos 3)) hS
    (OriginGrowthSpectra.strict_tail_price hs hf D B hk E)

end SPR.N7
