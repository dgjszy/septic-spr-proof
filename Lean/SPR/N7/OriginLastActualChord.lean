import SPR.N7.LastWordActualChord
import SPR.N7.LastWordOriginalSourceReadouts
import SPR.N7.LastWordPhysicalJetShapes
import SPR.N7.OriginLastFeeReadings

/-!
# The strict chord for the actual reflected seventh-order endpoint word

The original seven positions and actual positive height weights fix
the three atoms of the strict chord. The two upper contact equations
use the full cubic reflected odd width of the same stable box.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The two exact physical readings of the original reflected source. -/
theorem FiniteContactWitness.origin_last_actual_chord {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5])
    {Q : OriginLastSpectra K B.core} (R : OriginLastSourceRoots Q)
    (hx : Q.x = (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹))
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    (hG : ∀ w, 0 < Q.H.eval w) :
    let b := Q.x 2
    let y := Q.p 1
    let c := Q.x 3
    let P (w : ℝ) := (w - Q.x 0) * (w - Q.x 1) * (Q.x 6 - w)
    let A (w : ℝ) := (Q.x 4 - w) * (Q.x 5 - w)
    let Sb := P b / A b
    let Sy := Q.residualAmplitude y
    let Sc := (Q.H.eval c / Q.gain) / (P c / A c)
    let E := lastWordEarlyFactor 0 (Q.p 0) (Q.p 2) b y Sb Sy
    let L := lastWordLateFactor 0 (Q.p 0) (Q.p 2) c y Sc Sy
    lastWordOddWindow R.u R.v b * lastWordEarlyCharge R.u R.v b y E +
      lastWordOddWindow R.u R.v c * lastWordLateCharge R.u R.v c y L < 0 := by
  obtain ⟨_, hdeg, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 6 := hdeg.le
  let F := evenAxis (B.core.reflect 6)
  let H := oddAxis ((parityCorner K true false).reflect 7)
  let V := reciprocalOddWidth K
  have hRef : F = C (-Q.scale) * nodeProduct Q.p := by
    rw [show F = _ from Q.reference, lastWord_sourceTriple_nodeProduct, ← mul_assoc, ← C_mul]
    congr 1
    ring
  have hH₃deg : H.natDegree = 3 := by
    rw [show H = C R.sourceGain * sourceTriple R.g R.z R.f from R.source_odd,
      natDegree_C_mul R.sourceGain_pos.ne', sourceTriple_factors, sourceTriple_lc,
      natDegree_C_mul (by norm_num), nodeProduct_degree]
    rfl
  have hH₃ : H.coeff 3 ≤ 0 := by
    have h := (congrArg H.coeff hH₃deg).symm
    change H.coeff 3 = H.leadingCoeff at h
    rw [h, show H = C R.sourceGain * sourceTriple R.g R.z R.f from R.source_odd,
      leadingCoeff_mul, leadingCoeff_C, sourceTriple_lc, mul_neg_one]
    exact neg_nonpos.mpr R.sourceGain_pos.le
  have hpn (i : Fin 7) (j : Fin 3) : Q.p j ≠ Q.x i := by
    fin_cases j
    · exact (Q.p_first.trans_le (Q.x_order.monotone (Fin.zero_le i))).ne
    · by_cases hi : i ≤ 2
      · exact ((Q.x_order.monotone hi).trans_lt hby).ne'
      · exact (hyc.trans_le (Q.x_order.monotone (show (3 : Fin 7) ≤ i by omega))).ne
    · by_cases hi : i ≤ 5
      · exact ((Q.x_order.monotone hi).trans_lt Q.second_p).ne'
      · exact (Q.p_last.trans_le (Q.x_order.monotone (show (6 : Fin 7) ≤ i by omega))).ne
  have hFn (i : Fin 7) : F.eval (Q.x i) ≠ 0 := by
    rw [hRef, eval_mul, eval_C, eval_nodeProduct]
    exact mul_ne_zero (neg_ne_zero.mpr Q.scale_pos.ne') (Finset.prod_ne_zero_iff.mpr
      (fun j _ ↦ sub_ne_zero.mpr (hpn i j).symm))
  have hh (i : Fin 7) :
      0 < -((H.eval (Q.x i) +
        (if i = 2 then V.eval (Q.x 2) else 0) + (if i = 3 then V.eval (Q.x 3) else 0)) /
          F.eval (Q.x i)) / nodeDenominator Q.x i := by
    rw [hx]
    exact T.origin_last_source_weights hs hf D B hk hw (by simpa only [hx] using hFn) i
  have hS {e : Bool} :
      originLastUpperSpectrum K B.core e = originLastSpectrum K B.core e +
        X * ((C R.referenceGain * ((X - C R.u) * (X - C R.v))) * V) := by
    rw [originLastUpperSpectrum_eq K hb, R.reference_odd]
  have hearly := lastWord_physical_early_shape Q.upper_factor (hS (e := true))
  have hlate := lastWord_physical_late_shape Q.lower_factor (hS (e := false))
  obtain ⟨hzeroB, _, hzeroC, _⟩ := T.origin_last_upper_jets hs hf D B hk hw
  have hzeroB' : (originLastUpperSpectrum K B.core true).eval (Q.x 2) = 0 := by simpa [hx] using hzeroB
  have hzeroC' : (originLastUpperSpectrum K B.core false).eval (Q.x 3) = 0 := by simpa [hx] using hzeroC
  have hmid :
      Q.p 1 * R.referenceGain * lastWordOddWindow R.u R.v (Q.p 1) * H.eval (Q.p 1) =
        -(Q.gain * ((Q.p 1 - Q.x 0) * (Q.p 1 - Q.x 1) * (Q.x 6 - Q.p 1)) ^ 2) := by
    have h := Q.upper_at_pole hb 1
    rw [R.reference_odd] at h
    simp only [OriginLastSpectra.upperCubic, eval_mul, eval_sub, eval_X, eval_C] at h
    unfold lastWordOddWindow H
    linear_combination h
  have hsp :
      Q.gain * ((Q.p 1 - Q.x 0) * (Q.p 1 - Q.x 1) * (Q.x 6 - Q.p 1)) ^ 2 =
        ((Q.x 4 - Q.p 1) * (Q.x 5 - Q.p 1)) ^ 2 * Q.H.eval (Q.p 1) := by
    have h := congrArg (eval (Q.p 1)) (Q.square_difference hb)
    simp only [OriginLastSpectra.upperCubic, OriginLastSpectra.lowerPair, eval_mul, eval_sub,
      eval_X, eval_C, eval_pow, sourceTriple_eval, sub_self, zero_mul, mul_zero] at h
    linear_combination h
  exact lastWord_actual_chord Q.x_order Q.p_order Q.p_pos Q.p_first Q.first_p hby hyc
    (Q.x_order (by decide)) Q.second_p Q.p_last hub hcv Q.scale_pos R.referenceGain_pos Q.gain_pos
    hRef hH₃deg.le hH₃ hh hG hmid (lastWord_physical_early_value hearly hzeroB')
    (lastWord_physical_late_value hlate hzeroC') hsp

end SPR.N7
