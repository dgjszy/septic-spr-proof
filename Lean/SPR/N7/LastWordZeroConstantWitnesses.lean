import SPR.N7.LastWordZeroConstantShortExclusion
import SPR.N7.LastWordWitnessCharges
import SPR.N7.LastWordEvenWitnessMotion
import SPR.N7.LastWordPhysicalResidualRecovery

/-!
# The original zero-constant witnesses have a long late window

The two adapters use the original contact certificate and the same
ordinary width on its actual physical or reciprocal frequency axis.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Recover the physical quadratic using the pole ordering of the original word. -/
theorem LastWordZeroConstantChart.physical_residual_of_order
    {p : Fin 3 → ℝ} {x : Fin 7 → ℝ} (N : LastWordZeroConstantChart p x)
    {G W : ℝ[X]} {γ ρ : ℝ}
    (hp : StrictMono p) (hx : StrictMono x) (hG : G.natDegree ≤ 2)
    (hpd : p 1 < x 4) (hez : x 5 < p 2)
    (hSpec : C γ * ((X - C (x 0)) * (X - C (x 1)) * (X - C (x 6))) ^ 2 -
      ((X - C (x 4)) * (X - C (x 5))) ^ 2 * G = C ρ * sourceTriple (p 0) (p 1) (p 2) * W) :
    G = C (γ * N.amp ^ 2) * ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2)) := by
  have hdz := (hx (show (4 : Fin 7) < 5 by decide)).trans hez
  apply N.physical_residual hp.injective hG _ _ hSpec
  · intro i
    fin_cases i
    · exact ((hp (show (0 : Fin 3) < 1 by decide)).trans hpd).ne
    · exact hpd.ne
    · exact hdz.ne'
  · intro i
    have he := (hx (show (4 : Fin 7) < 5 by decide))
    fin_cases i
    · exact ((hp (show (0 : Fin 3) < 1 by decide)).trans (hpd.trans he)).ne
    · exact (hpd.trans he).ne
    · exact hez.ne'

/-- The physical amplitude divides out exactly the original leading factor. -/
theorem LastWordZeroConstantChart.physical_amplitude {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (N : LastWordZeroConstantChart p x) {G : ℝ[X]} {γ : ℝ} (hγ : 0 < γ)
    (hG : G = C (γ * N.amp ^ 2) * ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2)))
    (t : ℝ) :
    √(G.eval t / γ) =
      √(N.amp ^ 2 * lastWordLateDistanceSq (N.scale * N.center) (2 * N.scale) t) := by
  rw [hG]
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X, lastWordLateDistanceSq]
  congr 1
  rw [mul_assoc, mul_div_cancel_left₀ _ hγ.ne']

/-- The original zero-end word in its reciprocal chart forces a long window. -/
theorem FiniteContactWitness.origin_last_zeroConstant_long {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5])
    {Q : OriginLastSpectra K B.core} (R : OriginLastSourceRoots Q)
    (hx : Q.x = fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹)
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    (N : LastWordZeroConstantChart Q.p Q.x) (F : LastWordZeroConstantFactor N)
    (hG : Q.H = C (Q.gain * N.amp ^ 2) *
      ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2))) :
    lastWordFlatPole N.center (Q.p 0 / N.scale) + lastWordFlatPole N.center (Q.p 1 / N.scale) <
      lastWordFlatFrequency N.center (Q.x 4 / N.scale) := by
  apply lt_of_not_ge
  obtain ⟨A⟩ := T.origin_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv
    (show 0 < 2 * N.scale by positivity [N.scale_pos]) (sq_pos_of_pos N.amp_pos) hG
  have hmove := T.origin_last_even_motion hs hf D B hk hw Q hx
  simp only [OriginLastSpectra.residualAmplitude, N.physical_amplitude Q.gain_pos hG] at hmove
  exact F.reject_short A Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p hyc
    Q.p_second Q.second_p Q.p_last hub hcv (reciprocalOddWidth_degree K)
    (reciprocalOddWidth_coeff_nonneg K) (reciprocalOddWidth_pos hs hf (Q.x_pos 3)) hmove

/-- The original infinity-end word on its zero-constant face also forces a long window. -/
theorem FiniteContactWitness.direct_last_zeroConstant_long {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])
    {Q : DirectLastSpectra K B.core} (R : DirectLastSourceRoots Q)
    (hx : Q.x = fun i ↦ (T.frequency (directLastRow i)) ^ 2)
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    (N : LastWordZeroConstantChart Q.p Q.x) (F : LastWordZeroConstantFactor N)
    (hG : Q.H = C (Q.gain * N.amp ^ 2) *
      ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2))) :
    lastWordFlatPole N.center (Q.p 0 / N.scale) + lastWordFlatPole N.center (Q.p 1 / N.scale) <
      lastWordFlatFrequency N.center (Q.x 4 / N.scale) := by
  apply lt_of_not_ge
  obtain ⟨A⟩ := T.direct_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv
    (show 0 < 2 * N.scale by positivity [N.scale_pos]) (sq_pos_of_pos N.amp_pos) hG
  have hmove := T.direct_last_even_motion hs hf D B hk hw Q hx
  simp only [DirectLastSpectra.residualAmplitude, N.physical_amplitude Q.gain_pos hG] at hmove
  exact F.reject_short A Q.p_order Q.x_order Q.p_pos (Q.x_pos 0) Q.p_first Q.first_p hyc
    Q.p_second Q.second_p Q.p_last hub hcv ((oddWidth_degree K).trans (by decide))
    (oddWidth_coeff_nonneg K) (parity_widths_pos hs hf (Q.x_pos 3)).2 hmove

end SPR.N7
