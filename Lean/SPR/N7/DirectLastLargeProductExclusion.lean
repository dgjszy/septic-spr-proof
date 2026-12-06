import SPR.N7.DirectLargeActualBudget
import SPR.N7.DirectLargePoleScales
import SPR.N7.DirectLargePhysicalAngle
import SPR.N7.LastWordWitnessCharges
import SPR.N7.LastWordEvenWitnessMotion
import SPR.N7.LastWordPhysicalResidualRecovery
import SPR.N7.LastWordPhysicalChargeGate
import SPR.N7.DirectLastCayleyReadouts

/-!
# The actual direct last word at large first-two-pole product

All three lower prices and the two upper charges come from the
original witness. The large-product budget is applied with the
exact residual amplitude and physical move of those rows.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- On the genuine positive-constant chart, the large original
pole product cannot carry both upper contacts. -/
theorem FiniteContactWitness.direct_last_large_product_impossible {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])
    {Q : DirectLastSpectra K B.core} (R : DirectLastSourceRoots Q)
    (hx : Q.x = fun i ↦ (T.frequency (directLastRow i)) ^ 2)
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    (N : DirectLastNormalizedChart Q) (hα : N.scale * N.center < Q.x 0)
    (hP : 13 / 2 ≤ lastWordCayleyCoordinate N.center (Q.p 0 / N.scale) *
      lastWordCayleyCoordinate N.center (Q.p 1 / N.scale)) : False := by
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  let l := N.scale
  let α := N.scale * N.center
  let β := 2 * N.scale
  let κ := N.amp ^ 2
  let S (t : ℝ) := √(lastWordLateDistanceSq α β t)
  let u (i : Fin 3) := lastWordCayleyCoordinate N.center (Q.p i / l)
  have hl : 0 < l := N.scale_pos
  have hβ : 0 < β := by unfold β; positivity [N.scale_pos]
  have hκ : 0 < κ := sq_pos_of_pos N.amp_pos
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have huOrd : StrictMono u := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono _
    (div_lt_div_of_pos_right (Q.p_order hi) hl)
  have hp₀₁ := huOrd (show (0 : Fin 3) < 1 by decide)
  have hp₁₂ := huOrd (show (1 : Fin 3) < 2 by decide)
  have hRead (i : Fin 3) : Q.p i = α + l * (u i - (u i)⁻¹) := by
    have h := lastWordCayleyFrequency_coordinate N.center (Q.p i / l)
    change N.center + u i - (u i)⁻¹ = Q.p i / l at h
    have h₁ := (eq_div_iff hl.ne').mp h
    change Q.p i = l * N.center + l * (u i - (u i)⁻¹)
    linear_combination -h₁
  have hDist (i : Fin 3) : S (Q.p i) = l * (u i + (u i)⁻¹) := by
    change √(lastWordLateDistanceSq α (2 * l) (Q.p i)) = _
    rw [hRead]
    exact lastWord_physical_cayley_distance hl (hu i)
  have hM : (S (Q.p 1) - S (Q.p 0)) / (Q.p 1 - Q.p 0) =
      (u 0 * u 1 - 1) / (u 0 * u 1 + 1) := by
    simp only [hRead, S, show β = 2 * l from rfl]
    exact lastWord_physical_cayley_slope hl (hu 0) hp₀₁
  have hM₁ : (S (Q.p 2) - S (Q.p 1)) / (Q.p 2 - Q.p 1) =
      (u 1 * u 2 - 1) / (u 1 * u 2 + 1) := by
    simp only [hRead, S, show β = 2 * l from rfl]
    exact lastWord_physical_cayley_slope hl (hu 1) hp₁₂
  have hM₀ : (S (Q.p 1) - S (Q.p 0)) / (Q.p 1 - Q.p 0) ≤
      (S (Q.p 2) - S (Q.p 1)) / (Q.p 2 - Q.p 1) := by
    rw [hM, hM₁]
    apply (div_le_div_iff₀ (by positivity [hu 0, hu 1]) (by positivity [hu 1, hu 2])).mpr
    nlinarith only [mul_pos (hu 1) (sub_pos.mpr (hp₀₁.trans hp₁₂))]
  have hM₂ : (S (Q.p 2) - S (Q.p 1)) / (Q.p 2 - Q.p 1) ≤ 1 := by
    rw [hM₁]
    exact (div_le_one (by positivity [hu 1, hu 2])).mpr (by linarith)
  obtain ⟨hv, hr, hKread⟩ := directLast_large_pole_ratio (hu 0) hp₀₁ hP
  let r := S (Q.p 0) / S (Q.p 1)
  let p := u 0 * u 1
  let K₀ := 1 / 2 + 2 * (p * r - 1) / (p ^ 2 - 1)
  have hr' : r = (u 0 + (u 0)⁻¹) / (u 1 + (u 1)⁻¹) := by
    unfold r
    rw [hDist 0, hDist 1, mul_div_mul_left _ _ hl.ne']
  change p⁻¹ < (u 0 + (u 0)⁻¹) / (u 1 + (u 1)⁻¹) at hr
  rw [← hr'] at hr
  have hK₀ : K₀ = 1 / 2 + 2 / ((u 1) ^ 2 + 1) := by
    unfold K₀
    rw [hr']
    exact congrArg ((1 / 2 : ℝ) + ·) hKread
  have hd₄ (i : Fin 3) : Q.p i ≠ Q.x 4 := by
    fin_cases i
    · exact ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans Q.p_second).ne
    · exact Q.p_second.ne
    · exact ((Q.x_order (by decide : (4 : Fin 7) < 5)).trans Q.second_p).ne'
  have hd₅ (i : Fin 3) : Q.p i ≠ Q.x 5 := by
    fin_cases i
    · exact ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans
        (Q.p_second.trans (Q.x_order (by decide : (4 : Fin 7) < 5)))).ne
    · exact (Q.p_second.trans (Q.x_order (by decide : (4 : Fin 7) < 5))).ne
    · exact Q.second_p.ne'
  have hG := N.physical_residual hb hd₄ hd₅
  have hAmp (t : ℝ) : Q.residualAmplitude t = N.amp * S t := by
    unfold DirectLastSpectra.residualAmplitude
    rw [hG]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X]
    rw [mul_assoc, mul_div_cancel_left₀ _ Q.gain_pos.ne', Real.sqrt_mul (sq_nonneg N.amp),
      Real.sqrt_sq N.amp_pos.le]
    rfl
  have hX := Q.signed_amplitudes hb 0
  have hY := Q.signed_amplitudes hb 1
  simp only [DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair,
    eval_mul, eval_X, eval_C, eval_sub, hAmp] at hX hY
  have hX' : (Q.x 0 - Q.p 0) * (Q.x 1 - Q.p 0) * (Q.x 6 - Q.p 0) =
      N.amp * (Q.x 4 - Q.p 0) * (Q.x 5 - Q.p 0) * S (Q.p 0) := by linear_combination hX
  have hY' : (Q.p 1 - Q.x 0) * (Q.p 1 - Q.x 1) * (Q.x 6 - Q.p 1) =
      N.amp * (Q.x 4 - Q.p 1) * (Q.x 5 - Q.p 1) * S (Q.p 1) := by linear_combination hY
  have hThird := (R.strict_physical_prices hb).2.2
  simp only [hAmp] at hThird
  have hScaleDD :
      lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
        (fun t ↦ (Q.x 6 - t) * (Q.x 5 - t) * (N.amp * S t) / t) =
        N.amp * lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
          (fun t ↦ (Q.x 6 - t) * (Q.x 5 - t) * S t / t) := by
    unfold lastWordDD
    ring
  rw [hScaleDD] at hThird
  have hThird' := pos_of_mul_pos_right hThird N.amp_pos.le
  obtain ⟨hlate, hK, hJ, hPay⟩ := directLast_large_actual_budget Q.p_pos Q.p_first
    (Q.x_order (by decide : (0 : Fin 7) < 1)) Q.first_p Q.p_second
    (Q.x_order (by decide : (4 : Fin 7) < 5)) Q.second_p Q.p_last hβ hP N.amp_pos
    hM hr hM₀ hM₂ hThird' hX' hY'
  obtain ⟨F⟩ := T.direct_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv hβ hκ hG
  have hmove := T.direct_last_even_motion hs hf D B hk hw Q hx
  let m := (S (Q.p 1) - S (Q.p 0)) / (Q.p 1 - Q.p 0)
  let L := S (Q.p 0) + m * (Q.x 4 - Q.p 0)
  let J := ((S (Q.p 2) - S (Q.p 1)) / (Q.p 2 - Q.p 1) - m) / (Q.p 2 - Q.p 0)
  have hL : 0 < L := hlate
  dsimp only at hmove
  simp only [hAmp] at hmove
  have hScale₁ : N.amp * S (Q.p 0) + (N.amp * S (Q.p 1) - N.amp * S (Q.p 0)) /
      (Q.p 1 - Q.p 0) * (Q.x 4 - Q.p 0) = N.amp * L := by unfold L m; ring
  have hScale₂ : ((N.amp * S (Q.p 2) - N.amp * S (Q.p 1)) / (Q.p 2 - Q.p 1) -
      (N.amp * S (Q.p 1) - N.amp * S (Q.p 0)) / (Q.p 1 - Q.p 0)) / (Q.p 2 - Q.p 0) =
      N.amp * J := by unfold J m; ring
  rw [hScale₁, hScale₂] at hmove
  have hScale₃ : N.amp * J * (Q.x 4 - Q.p 0) * (Q.p 2 - Q.x 4) / (N.amp * L) =
      J * (Q.x 4 - Q.p 0) * (Q.p 2 - Q.x 4) / L := by
    field_simp [N.amp_pos.ne', hL.ne'] <;> ring
  rw [hScale₃] at hmove
  have hMphys := F.late_margin Q.p_pos Q.x_order Q.p_first Q.first_p hyc Q.second_p Q.p_last hα hβ hK
    hJ hPay (hmove (mul_pos N.amp_pos hL))
  have hAngle : 3 / 2 ≤ K₀ + Q.x 3 * (Q.x 3 - α) / lastWordLateDistanceSq α β (Q.x 3) := by
    have late := N.cayley_late_fee
    change 2 * (u 1 + u 2) < N.center * (u 1 * u 2 - 1) at late
    have hvp : N.center * u 1 > 2 := by
      have h := mul_pos N.center_pos (show 0 < 1 by norm_num)
      have h₁ : 2 * u 2 < N.center * u 1 * u 2 := by nlinarith only [late, hu 1, h]
      exact lt_of_mul_lt_mul_right h₁ (hu 2).le
    have hB₂ : β / u 1 < α := by
      apply (div_lt_iff₀ (hu 1)).mpr
      exact (show β < α * u 1 by unfold β α; nlinarith only [mul_lt_mul_of_pos_left hvp hl])
    have hq : (β / 2) * (u 1 - (u 1)⁻¹) ≤ Q.x 3 - α := by
      have h := hRead 1
      have he : β / 2 = l := by unfold β l; ring
      rw [he]
      linarith only [h, hyc]
    have ha := directLast_large_angle (mul_pos N.scale_pos N.center_pos) hβ hv hB₂ hq
    rw [hK₀]
    have he : 2 / ((u 1) ^ 2 + 1) + ((u 1) ^ 2 - 1) / ((u 1) ^ 2 + 1) = 1 := by
      rw [← add_div]
      rw [show (2 : ℝ) + ((u 1) ^ 2 - 1) = (u 1) ^ 2 + 1 by ring, div_self (by positivity)]
    linarith only [ha, he]
  have hj := (lastWord_odd_width_order (oddWidth_coeff_nonneg K) (oddWidth_degree K)
    (Q.x_pos 3) ((parity_widths_pos hs hf (Q.x_pos 3)).2)).2
  apply F.contradiction_of_late_margin Q.x_order (Q.x_pos 2) hub hcv (K := K₀)
  · norm_num at hj
    linarith only [hj, hAngle]
  · exact hMphys
  · exact hyc

end SPR.N7
