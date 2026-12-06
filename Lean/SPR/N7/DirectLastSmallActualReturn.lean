import SPR.N7.LastWordFlatQuadraticOdd
import SPR.N7.LastWordPhysicalPoleProduct
import SPR.N7.LastWordZeroConstantLongExclusion
import SPR.N7.DirectLastLargeProductExclusion

/-!
# The physical return of a direct small-product payment

The normalizing scale may differ between the two late windows.
Both windows keep the same original five lower contacts and odd
width. The exact signed products share a single positive constant.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The exact even residual, with no change in the original contact points. -/
theorem DirectLastNormalizedChart.actual_residual {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) (hb : b.natDegree ≤ 7) :
    Q.H = C (Q.gain * N.amp ^ 2) * ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2)) := by
  have h₄ (i : Fin 3) : Q.p i ≠ Q.x 4 := by
    fin_cases i
    · exact ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans Q.p_second).ne
    · exact Q.p_second.ne
    · exact ((Q.x_order (by decide : (4 : Fin 7) < 5)).trans Q.second_p).ne'
  have h₅ (i : Fin 3) : Q.p i ≠ Q.x 5 := by
    fin_cases i
    · exact ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans
        (Q.p_second.trans (Q.x_order (by decide : (4 : Fin 7) < 5)))).ne
    · exact (Q.p_second.trans (Q.x_order (by decide : (4 : Fin 7) < 5))).ne
    · exact Q.second_p.ne'
  exact N.physical_residual hb h₄ h₅

/-- A positive flat scale preserves all strict comparisons at the original points. -/
theorem DirectLastNormalizedChart.flat_order {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    {l a d : ℝ} (hl : 0 < l) (ha : 0 < a) (had : a < d) :
    lastWordLongNode N.center N.scale l a < lastWordLongNode N.center N.scale l d := by
  unfold lastWordLongNode
  exact div_lt_div_of_pos_right
    (lastWordFlatFrequency_strictMonoOn N.center (div_pos ha N.scale_pos)
      (div_pos (ha.trans had) N.scale_pos) (div_lt_div_of_pos_right had N.scale_pos)) hl

/-- Every original positive point lies below the flat cutoff. -/
theorem DirectLastNormalizedChart.flat_cutoff {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q)
    {l a : ℝ} (hl : 0 < l) (ha : 0 < a) :
    lastWordLongNode N.center N.scale l a < N.center / l :=
  div_lt_div_of_pos_right (lastWordFlatFrequency_lt (div_pos ha N.scale_pos)) hl

/-- The physical residual ratio at both early poles has one
common strictly positive constant on the same flat chart. -/
theorem DirectLastNormalizedChart.flat_signed_products {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) (hb : b.natDegree ≤ 7)
    {l : ℝ} (hl : 0 < l) :
    let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
    let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
    let S (a : ℝ) := √(a ^ 2 + 4 * (1 / l ^ 2))
    ∃ r > 0,
      (t 0 - p 0) * (t 1 - p 0) * (t 6 - p 0) =
        r * (t 4 - p 0) * (t 5 - p 0) * S (p 0) ∧
      (p 1 - t 0) * (p 1 - t 1) * (t 6 - p 1) =
        r * (t 4 - p 1) * (t 5 - p 1) * S (p 1) := by
  let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
  let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
  let h := 1 / l ^ 2
  let T := N.center / l
  let m := N.scale * (N.center ^ 2 + 4) / l
  let κ := N.amp ^ 2
  let α := N.scale * N.center
  let β := 2 * N.scale
  let R := lastWordLatePhysical m T
  have hm : 0 < m := by unfold m; positivity [N.scale_pos]
  have hh : 0 < h := by unfold h; positivity
  have hκ : 0 < κ := sq_pos_of_pos N.amp_pos
  have hp (i : Fin 3) : 0 < Q.p i := Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))
  have hpInv (i : Fin 3) : R (p i) = Q.p i := lastWord_long_chart_inverse N.scale_pos hl (hp i)
  have htInv (i : Fin 7) : R (t i) = Q.x i := lastWord_long_chart_inverse N.scale_pos hl (Q.x_pos i)
  have hα : lastWordLatePhysicalCenter m T h = α := by
    simpa only [h, one_div] using (lastWord_long_chart_residual (T := N.center) (μ := N.scale) hl).1
  have hβ : lastWordLatePhysicalRadius m T h = β := by
    simpa only [h, one_div] using (lastWord_long_chart_residual (T := N.center) (μ := N.scale) hl).2
  have hpT (i : Fin 3) : p i < T := N.flat_cutoff hl (hp i)
  have hxT (i : Fin 7) : t i < T := N.flat_cutoff hl (Q.x_pos i)
  have he (a : ℝ) : Q.residualAmplitude a = √(κ * lastWordLateDistanceSq α β a) := by
    unfold DirectLastSpectra.residualAmplitude
    rw [N.actual_residual hb]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X]
    rw [mul_assoc, mul_div_cancel_left₀ _ Q.gain_pos.ne']
    rfl
  have hP (i : Fin 3) := Q.signed_amplitudes hb i
  simp only [DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair, eval_mul, eval_X,
    eval_C, eval_sub, he] at hP
  let r := √κ * ((T - t 0) * (T - t 1) * (T - t 6)) /
    (√(T ^ 2 + 4 * h) * (T - t 4) * (T - t 5))
  have hF (i : Fin 3) : 0 < r ∧
      (p i - t 0) * (p i - t 1) * (t 6 - p i) =
        r * (p i - t 4) * (p i - t 5) * √((p i) ^ 2 + 4 * h) := by
    apply lastWord_physical_pole_product hm hh hκ (hxT 0) (hxT 1) (hxT 4) (hxT 5) (hxT 6) (hpT i)
    rw [hα, hβ]
    change (R (p i) - R (t 0)) * (R (p i) - R (t 1)) * (R (t 6) - R (p i)) =
      (R (p i) - R (t 4)) * (R (p i) - R (t 5)) * √(κ * lastWordLateDistanceSq α β (R (p i)))
    rw [hpInv i, htInv 0, htInv 1, htInv 4, htInv 5, htInv 6]
    linear_combination hP i
  refine ⟨r, (hF 0).1, ?_, ?_⟩
  · dsimp only
    linear_combination (hF 0).2
  · dsimp only
    linear_combination (hF 1).2

/-- Return a certified short or long payment to the actual direct
finite witness, allowing the first flat position to be negative. -/
theorem FiniteContactWitness.direct_last_flat_paid_impossible {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])
    {Q : DirectLastSpectra K B.core} (R : DirectLastSourceRoots Q)
    (hx : Q.x = fun i ↦ (T.frequency (directLastRow i)) ^ 2)
    (hub : R.u < Q.x 2) (hby : Q.x 2 < Q.p 1) (hyc : Q.p 1 < Q.x 3) (hcv : Q.x 3 < R.v)
    (N : DirectLastNormalizedChart Q) (hα : N.scale * N.center < Q.x 0)
    {l A : ℝ} (hl : 0 < l) (hA : 0 ≤ A)
    (hPaid : let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
      let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
      LastWordLongPayment p t (N.center / l) (1 / l ^ 2) A ∧
        3 / 2 ≤ A + (1 + lastWordFlatAngleIncrement (N.center / l) (1 / l ^ 2) (t 3))) : False := by
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
  let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
  let h := 1 / l ^ 2
  let τ := N.center / l
  let m := N.scale * (N.center ^ 2 + 4) / l
  let κ := N.amp ^ 2
  let α := N.scale * N.center
  let β := 2 * N.scale
  let q := lastWordLatePhysical m τ
  have hm : 0 < m := by unfold m; positivity [N.scale_pos]
  have hh : 0 < h := by unfold h; positivity
  have hκ : 0 < κ := sq_pos_of_pos N.amp_pos
  have hβ : 0 < β := by unfold β; positivity [N.scale_pos]
  have hp (i : Fin 3) : 0 < Q.p i := Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))
  have hpInv (i : Fin 3) : lastWordLatePhysical m τ (p i) = Q.p i := lastWord_long_chart_inverse N.scale_pos hl (hp i)
  have htInv (i : Fin 7) : lastWordLatePhysical m τ (t i) = Q.x i := lastWord_long_chart_inverse N.scale_pos hl (Q.x_pos i)
  have hα' : lastWordLatePhysicalCenter m τ h = α := by
    simpa only [h, one_div] using (lastWord_long_chart_residual (T := N.center) (μ := N.scale) hl).1
  have hβ' : lastWordLatePhysicalRadius m τ h = β := by
    simpa only [h, one_div] using (lastWord_long_chart_residual (T := N.center) (μ := N.scale) hl).2
  have hG := N.actual_residual hb
  obtain ⟨F⟩ := T.direct_last_physical_charges hs hf D B hk hw R hx hub hby hyc hcv hβ hκ hG
  have F' : LastWordPhysicalChargeReadout (fun i ↦ q (p i)) (fun i ↦ q (t i)) R.u R.v
      (lastWordLatePhysicalCenter m τ h) (lastWordLatePhysicalRadius m τ h) (oddWidth K) := by
    rw [show (fun i ↦ q (p i)) = Q.p from funext hpInv,
      show (fun i ↦ q (t i)) = Q.x from funext htInv, hα', hβ']
    exact F
  have hmove := T.direct_last_even_motion hs hf D B hk hw Q hx
  have hAmp (a : ℝ) : Q.residualAmplitude a = √(κ * lastWordLateDistanceSq α β a) := by
    unfold DirectLastSpectra.residualAmplitude
    rw [hG]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X]
    rw [mul_assoc, mul_div_cancel_left₀ _ Q.gain_pos.ne']
    rfl
  have hpOrd : StrictMono p := fun i _ hi ↦ N.flat_order hl (hp i) (Q.p_order hi)
  have htOrd : StrictMono t := fun i _ hi ↦ N.flat_order hl (Q.x_pos i) (Q.x_order hi)
  have hV := (parity_widths_pos hs hf (Q.x_pos 3)).2
  apply lastWord_flat_quadratic_odd_impossible (κ := κ) F' hm hh hκ hA hpOrd htOrd
    (by simpa only [hα', htInv] using hα)
    (N.flat_order hl (hp 0) Q.p_first) (N.flat_order hl (Q.x_pos 1) Q.first_p)
    (N.flat_order hl (hp 1) hyc) (N.flat_order hl (Q.x_pos 5) Q.second_p)
    (N.flat_order hl (hp 2) Q.p_last) (N.flat_cutoff hl (Q.x_pos 6))
    (by simpa only [htInv] using hub) (by simpa only [htInv] using hcv)
    (oddWidth_degree K) (oddWidth_coeff_nonneg K) (by simpa only [htInv] using hV)
    _ hPaid.1 hPaid.2
  dsimp only at hmove ⊢
  simp only [hpInv, htInv, hα', hβ']
  simpa only [hAmp] using hmove

end SPR.N7
