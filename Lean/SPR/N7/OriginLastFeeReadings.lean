import SPR.N7.OriginLastSourceRoots
import SPR.N7.OriginLastResidualReadings
import SPR.N7.LastWordReferenceResolvent

/-!
# The fixed price chart of the reflected last source

The source and reference keep their actual two gains. The
five-contact fee calculation depends on their signed pole
readings and therefore applies with these same original gains.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

variable {K : Box 7} {b : ℝ[X]} {Q : OriginLastSpectra K b}

/-- The strictly positive square-root amplitude used at
the three actual reference poles. -/
noncomputable def OriginLastSpectra.residualAmplitude (Q : OriginLastSpectra K b) (t : ℝ) : ℝ :=
  Real.sqrt (Q.H.eval t / Q.gain)

/-- The omitted polynomial factor at the chosen pole never vanishes. -/
theorem OriginLastSpectra.pole_omit_ne (Q : OriginLastSpectra K b) (i : Fin 3) :
    (nodeOmit Q.p i).eval (Q.p i) ≠ 0 :=
  nodeOmit_eval_ne_zero Q.p_order.injective i

/-- The nonmonic reflected source reads the unchanged spectrum
at each of the three actual even reference roots. -/
theorem OriginLastSpectra.upper_at_pole (Q : OriginLastSpectra K b) (hb : b.natDegree ≤ 6)
    (i : Fin 3) :
    Q.gain * Q.upperCubic.eval (Q.p i) ^ 2 =
      Q.p i * (oddAxis (b.reflect 6)).eval (Q.p i) *
        (oddAxis ((parityCorner K true false).reflect 7)).eval (Q.p i) := by
  have hp : 0 ≤ Q.p i := (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))).le
  have hzero : (evenAxis (b.reflect 6)).eval (Q.p i) = 0 := by
    rw [Q.reference, eval_mul, sourceTriple_eval]
    fin_cases i <;> simp
  have he : (originLastSpectrum K b true).eval (Q.p i) =
      Q.gain * Q.upperCubic.eval (Q.p i) ^ 2 := by
    rw [Q.upper_factor, eval_mul, eval_C, eval_pow]
    rfl
  rw [← he]
  have hA : ((parityCorner K true false).reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K true false).2.1.le)
  have hB : (b.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hb.trans (by decide)))
  unfold originLastSpectrum
  simp only [Bool.not_true]
  rw [septic_spectrum_axes_of_degree hA hB hp, hzero, zero_mul, zero_add]

/-- The upper cubic and the lower quadratic signed amplitude
are equal after removing the actual positive constant gain. -/
theorem OriginLastSpectra.signed_amplitudes (Q : OriginLastSpectra K b) (hb : b.natDegree ≤ 6)
    (i : Fin 3) :
    -Q.upperCubic.eval (Q.p i) = Q.lowerPair.eval (Q.p i) * Q.residualAmplitude (Q.p i) := by
  have hzero : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).eval (Q.p i) = 0 := by
    rw [sourceTriple_eval]
    fin_cases i <;> simp
  have h := congrArg (eval (Q.p i)) (Q.square_difference hb)
  simp only [eval_sub, eval_mul, eval_pow, eval_C, hzero, mul_zero, zero_mul, sub_eq_zero] at h
  have hq₀ := Q.p_pos
  have hfirst := Q.x_order (by decide : (0 : Fin 7) < 1)
  have hlate := Q.x_order (by decide : (4 : Fin 7) < 5)
  have hP : Q.upperCubic.eval (Q.p i) < 0 := by
    simp only [OriginLastSpectra.upperCubic, eval_mul, eval_sub, eval_C, eval_X]
    fin_cases i
    · exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (sub_neg.mpr Q.p_first)
          (sub_neg.mpr (Q.p_first.trans hfirst)))
        (sub_neg.mpr ((Q.p_order (by decide : (0 : Fin 3) < 2)).trans Q.p_last))
    · have ht := Q.first_p
      exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr (hfirst.trans ht)) (sub_pos.mpr ht))
        (sub_neg.mpr ((Q.p_order (by decide : (1 : Fin 3) < 2)).trans Q.p_last))
    · have ht := Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2))
      exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr (hfirst.trans ht)) (sub_pos.mpr ht)) (sub_neg.mpr Q.p_last)
  have hD : 0 < Q.lowerPair.eval (Q.p i) := by
    simp only [OriginLastSpectra.lowerPair, eval_mul, eval_sub, eval_C, eval_X]
    fin_cases i
    · have ht := (Q.p_order (by decide : (0 : Fin 3) < 1)).trans Q.p_second
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans hlate))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr Q.p_second)
        (sub_neg.mpr (Q.p_second.trans hlate))
    · exact mul_pos (sub_pos.mpr (hlate.trans Q.second_p)) (sub_pos.mpr Q.second_p)
  have hH := Q.residual_pos_at_poles hb i
  have hA : 0 < Q.residualAmplitude (Q.p i) :=
    Real.sqrt_pos.mpr (div_pos hH Q.gain_pos)
  apply (sq_eq_sq₀ (neg_nonneg.mpr hP.le) (mul_nonneg hD.le hA.le)).mp
  rw [neg_sq, mul_pow, residualAmplitude, Real.sq_sqrt (div_pos hH Q.gain_pos).le]
  field_simp [Q.gain_pos.ne']
  linear_combination h

/-- Build the exact five-row price chart from the actual
spectra and original physical odd-root positions. -/
noncomputable def OriginLastSourceRoots.feeChart (L : OriginLastSourceRoots Q) :
    LastWordFiveFeeChart := by
  let m (i : Fin 3) :=
    Q.upperCubic.eval (Q.p i) ^ 2 / (Q.p i * (nodeOmit Q.p i).eval (Q.p i))
  have hp (i : Fin 3) : 0 < Q.p i := Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))
  have hP (i : Fin 3) : Q.upperCubic.eval (Q.p i) ≠ 0 := by
    simp only [OriginLastSpectra.upperCubic, eval_mul, eval_sub, eval_C, eval_X]
    have h₀₁ := Q.x_order (by decide : (0 : Fin 7) < 1)
    fin_cases i
    · exact mul_ne_zero (mul_ne_zero (sub_neg.mpr Q.p_first).ne
        (sub_neg.mpr (Q.p_first.trans h₀₁)).ne)
        (sub_neg.mpr ((Q.p_order (by decide : (0 : Fin 3) < 2)).trans Q.p_last)).ne
    · exact mul_ne_zero (mul_ne_zero (sub_pos.mpr (h₀₁.trans Q.first_p)).ne' (sub_pos.mpr Q.first_p).ne')
        (sub_neg.mpr ((Q.p_order (by decide : (1 : Fin 3) < 2)).trans Q.p_last)).ne
    · have h := Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2))
      exact mul_ne_zero (mul_ne_zero (sub_pos.mpr (h₀₁.trans h)).ne' (sub_pos.mpr h).ne')
        (sub_neg.mpr Q.p_last).ne
  have h01 := Q.p_order (by decide : (0 : Fin 3) < 1)
  have h12 := Q.p_order (by decide : (1 : Fin 3) < 2)
  have h02 := h01.trans h12
  have e₀ : (nodeOmit Q.p 0).eval (Q.p 0) = (Q.p 0 - Q.p 1) * (Q.p 0 - Q.p 2) := by
    unfold nodeOmit
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide +kernel]
    simp
  have e₁ : (nodeOmit Q.p 1).eval (Q.p 1) = (Q.p 1 - Q.p 0) * (Q.p 1 - Q.p 2) := by
    unfold nodeOmit
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide +kernel]
    simp
  have e₂ : (nodeOmit Q.p 2).eval (Q.p 2) = (Q.p 2 - Q.p 0) * (Q.p 2 - Q.p 1) := by
    unfold nodeOmit
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide +kernel]
    simp
  have hm₀ : 0 < m 0 := by
    unfold m
    rw [e₀]
    exact div_pos (sq_pos_of_ne_zero (hP 0))
      (mul_pos (hp 0) (mul_pos_of_neg_of_neg (sub_neg.mpr h01) (sub_neg.mpr h02)))
  have hm₁ : m 1 < 0 := by
    unfold m
    rw [e₁]
    exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero (hP 1))
      (mul_neg_of_pos_of_neg (hp 1) (mul_neg_of_pos_of_neg (sub_pos.mpr h01) (sub_neg.mpr h12)))
  have hm₂ : 0 < m 2 := by
    unfold m
    rw [e₂]
    exact div_pos (sq_pos_of_ne_zero (hP 2))
      (mul_pos (hp 2) (mul_pos (sub_pos.mpr h02) (sub_pos.mpr h12)))
  exact ⟨Q.p, m, Q.x 0, Q.x 1, Q.x 4, Q.x 5, Q.x 6, L.g, L.z, L.f,
    Q.p_first, L.early, Q.first_p, Q.p_second, L.middle, Q.second_p, Q.p_last, L.late,
    hm₀, hm₁, hm₂⟩

/-- The actual lower-odd source yields both strict divided
differences with the same lower residual amplitude. -/
theorem OriginLastSourceRoots.strict_divided_differences (L : OriginLastSourceRoots Q)
    (hb : b.natDegree ≤ 6) :
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (t - Q.x 0) * Q.residualAmplitude t / t) ∧
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (Q.x 6 - t) * Q.residualAmplitude t / t) := by
  let F := L.feeChart
  let O := C L.sourceGain * oddAxis (b.reflect 6)
  have hO : O = C (L.sourceGain * L.referenceGain) * ((X - C L.u) * (X - C L.v)) := by
    unfold O
    rw [L.reference_odd, ← mul_assoc, ← C_mul]
  have href : O.natDegree ≤ 2 := by rw [hO]; compute_degree
  have hp (i : Fin 3) := (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))).ne'
  have hw (i : Fin 3) :
      F.weight i = F.P (F.p i) ^ 2 / (F.p i * F.poleDerivative i) := by
    rw [F.poleDerivative_eval]
    simp only [F, feeChart, LastWordFiveFeeChart.P, OriginLastSpectra.upperCubic, eval_mul,
      eval_X, eval_C, eval_sub]
  have hs (i : Fin 3) :
      Q.gain * F.P (F.p i) ^ 2 = F.p i * O.eval (F.p i) * F.lowerOdd (F.p i) := by
    have h := Q.upper_at_pole hb i
    rw [L.source_odd] at h
    simp only [F, feeChart, LastWordFiveFeeChart.P, LastWordFiveFeeChart.lowerOdd,
      O, sourceTriple_eval, OriginLastSpectra.upperCubic, eval_mul, eval_C, eval_sub, eval_X] at h ⊢
    linear_combination h
  have hhB : 0 < O.eval F.b / (nodeProduct F.p).eval F.b := by
    apply div_pos
    · rw [hO]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact mul_pos (mul_pos L.sourceGain_pos L.referenceGain_pos) (mul_pos_of_neg_of_neg (sub_neg.mpr L.early_u)
        (sub_neg.mpr (L.early_u.trans (L.u_middle.trans L.middle_v))))
    · rw [nodeProduct, eval_prod, Fin.prod_univ_three]
      simp only [eval_sub, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr (Q.p_first.trans (Q.x_order (by decide : (0 : Fin 7) < 1))))
          (sub_neg.mpr Q.first_p))
        (sub_neg.mpr (Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2))))
  have hhC : O.eval F.c / (nodeProduct F.p).eval F.c < 0 := by
    apply div_neg_of_pos_of_neg
    · rw [hO]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact mul_pos (mul_pos L.sourceGain_pos L.referenceGain_pos) (mul_pos (sub_pos.mpr (L.u_middle.trans (L.middle_v.trans L.v_late)))
        (sub_pos.mpr L.v_late))
    · rw [nodeProduct, eval_prod, Fin.prod_univ_three]
      simp only [eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans Q.p_second))
          (sub_pos.mpr Q.p_second))
        (sub_neg.mpr ((Q.x_order (by decide : (4 : Fin 7) < 5)).trans Q.second_p))
  obtain ⟨hY₁, hY₂⟩ := F.Y_price_of_actual_reference Q.gain_pos href hp hw hs hhB hhC
  apply F.strict_divided_differences Q.residualAmplitude hp _ hw hY₁ hY₂
  intro i
  simpa only [F, OriginLastSourceRoots.feeChart, LastWordFiveFeeChart.P, LastWordFiveFeeChart.D,
    OriginLastSpectra.upperCubic, OriginLastSpectra.lowerPair, eval_mul, eval_sub, eval_X, eval_C]
      using Q.signed_amplitudes hb i

end SPR.N7
