import SPR.N7.EndpointAssembly
import SPR.N7.LastWordZeroConstantWitnesses
import SPR.N7.LastWordZeroConstantLongExclusion

/-!
# The two actual zero-constant endpoint exclusions

The reciprocal zero-end word always has zero constant even width.
The original infinity-end word has the same exclusion on the face
where its actual constant coefficient width vanishes.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The original zero-end word is impossible on the actual stable
failing box, with all its ordinary coefficients and reciprocal rows. -/
theorem FiniteContactWitness.origin_last_impossible {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) : False := by
  obtain ⟨_, hd, _⟩ := origin_reference_core_geometry hs hf D B hk
  obtain ⟨Q, R, hx, _, hub, hby, hyc, hcv⟩ := T.origin_last_source_positions hs hf D B hk hw
  obtain ⟨N⟩ := R.zeroConstant_chart hs hf hd.le
  obtain ⟨F⟩ := N.residual_factor Q.x_order Q.p_order Q.p_pos Q.p_first Q.first_p
    Q.p_second Q.second_p Q.p_last
  have hG := N.physical_residual_of_order Q.p_order Q.x_order Q.residual_degree Q.p_second
    Q.second_p (Q.square_difference hd.le)
  obtain ⟨A⟩ := T.origin_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv
    (show 0 < 2 * N.scale by positivity [N.scale_pos]) (sq_pos_of_pos N.amp_pos) hG
  have hLong := T.origin_last_zeroConstant_long hs hf D B hk hw R hx hub hby hyc hcv N F hG
  obtain ⟨L⟩ := F.long_readout Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p
    Q.p_second Q.second_p Q.p_last hLong
  have hmove := T.origin_last_even_motion hs hf D B hk hw Q hx
  simp only [OriginLastSpectra.residualAmplitude, N.physical_amplitude Q.gain_pos hG] at hmove
  exact L.reject A Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p hby hyc
    Q.second_p Q.p_last hub hcv (reciprocalOddWidth_degree K) (reciprocalOddWidth_coeff_nonneg K)
    (reciprocalOddWidth_pos hs hf (Q.x_pos 2)) (reciprocalOddWidth_pos hs hf (Q.x_pos 3)) hmove

/-- The precise origin-word assumption in the original seven-degree assembly. -/
theorem originLastWordExclusion : OriginLastWordExclusion := by
  intro K D T B hs hf _ hk hw
  exact T.origin_last_impossible hs hf D B hk hw

/-- The exact infinity-end word is impossible when the ordinary
constant coefficient interval has zero width. -/
theorem FiniteContactWitness.direct_last_zeroConstant_impossible {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) (hwidth : width K 0 = 0) : False := by
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  obtain ⟨Q, R, hx, _, hub, hby, hyc, hcv⟩ := T.direct_last_source_positions hs hf D B hk hw
  have hW₀ : (evenWidth K).coeff 0 = 0 := by
    norm_num [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hwidth]
  have hW (i : ℕ) : 0 ≤ (evenWidth K).coeff i := by
    simp only [evenWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    have h₀ := width_nonneg K 0
    have h₂ := width_nonneg K 2
    have h₄ := width_nonneg K 4
    have h₆ := width_nonneg K 6
    split_ifs <;> positivity
  obtain ⟨N⟩ := R.zeroConstant_chart hb hW₀ (fun _ ht ↦ (parity_widths_pos hs hf ht).1) hW
  obtain ⟨F⟩ := N.residual_factor Q.x_order Q.p_order Q.p_pos Q.p_first Q.first_p
    Q.p_second Q.second_p Q.p_last
  have hSpec : C Q.gain * ((X - C (Q.x 0)) * (X - C (Q.x 1)) * (X - C (Q.x 6))) ^ 2 -
      ((X - C (Q.x 4)) * (X - C (Q.x 5))) ^ 2 * Q.H =
      C 1 * sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K := by
    simpa only [C_1, one_mul, DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair] using
      Q.square_difference hb
  have hG := N.physical_residual_of_order Q.p_order Q.x_order Q.residual_degree Q.p_second
    Q.second_p hSpec
  obtain ⟨A⟩ := T.direct_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv
    (show 0 < 2 * N.scale by positivity [N.scale_pos]) (sq_pos_of_pos N.amp_pos) hG
  have hLong := T.direct_last_zeroConstant_long hs hf D B hk hw R hx hub hby hyc hcv N F hG
  obtain ⟨L⟩ := F.long_readout Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p
    Q.p_second Q.second_p Q.p_last hLong
  have hmove := T.direct_last_even_motion hs hf D B hk hw Q hx
  simp only [DirectLastSpectra.residualAmplitude, N.physical_amplitude Q.gain_pos hG] at hmove
  exact L.reject A Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p hby hyc
    Q.second_p Q.p_last hub hcv ((oddWidth_degree K).trans (by decide)) (oddWidth_coeff_nonneg K)
    (parity_widths_pos hs hf (Q.x_pos 2)).2 (parity_widths_pos hs hf (Q.x_pos 3)).2 hmove

/-- Excluding the positive-constant face suffices for the whole
original infinity-end word, including the degenerate constant interval. -/
theorem directLastWordExclusion_of_positive_constant
    (hpos : DirectLastPositiveConstantExclusion) : DirectLastWordExclusion := by
  intro K D T B hs hf hmin hk hw hw₃ hwidth
  rcases hwidth with hzero | hw₄
  · exact T.direct_last_zeroConstant_impossible hs hf D B hk hw hzero
  rcases (width_nonneg K 0).eq_or_lt with hzero | hpos₀
  · exact T.direct_last_zeroConstant_impossible hs hf D B hk hw hzero.symm
  · exact hpos K D T B hs hf hmin hk hw hw₃ hpos₀ hw₄

end SPR.N7
