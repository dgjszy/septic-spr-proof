import SPR.N7.LastWordThirdDividedPrice
import SPR.N7.DirectLastSourceRoots
import SPR.N7.DirectLastResidualReadings
import SPR.N7.LastWordReferenceResolvent

/-!
# The true five-row prices of the direct last spectrum

The three exact residue masses are fixed by the same
upper cubic and reference poles. The reference odd roots
supply the actual endpoint inequalities. These give the
two strict lower-source divided differences on the same
quadratic residual by exact cancellation.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

variable {K : Box 7} {b : ℝ[X]} {Q : DirectLastSpectra K b}

/-- The strictly positive square-root amplitude used at
the three actual reference poles. -/
noncomputable def DirectLastSpectra.residualAmplitude (Q : DirectLastSpectra K b) (t : ℝ) : ℝ :=
  Real.sqrt (Q.H.eval t / Q.gain)

/-- The omitted polynomial factor at the chosen pole never vanishes. -/
theorem DirectLastSpectra.pole_omit_ne (Q : DirectLastSpectra K b) (i : Fin 3) :
    (nodeOmit Q.p i).eval (Q.p i) ≠ 0 :=
  nodeOmit_eval_ne_zero Q.p_order.injective i

/-- The original lower source reads the same spectral value
at every actual even reference pole. -/
theorem DirectLastSpectra.upper_at_pole (Q : DirectLastSpectra K b) (hb : b.natDegree ≤ 7)
    (i : Fin 3) :
    Q.gain * Q.upperCubic.eval (Q.p i) ^ 2 =
      Q.p i * (oddAxis b).eval (Q.p i) * (oddEnd K false).eval (Q.p i) := by
  have hp : 0 ≤ Q.p i := (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))).le
  have hzero : (evenAxis b).eval (Q.p i) = 0 := by
    rw [Q.reference, sourceTriple_eval]
    fin_cases i <;> simp
  have he : (directLastSpectrum K b true).eval (Q.p i) =
      Q.gain * Q.upperCubic.eval (Q.p i) ^ 2 := by
    rw [Q.upper_factor, eval_mul, eval_C, eval_pow]
    rfl
  rw [← he]
  unfold directLastSpectrum
  rw [septic_spectrum_axes_of_degree (parityCorner_mem K true false).2.1.le hb hp,
    oddAxis_parityCorner, hzero, zero_mul, zero_add]

/-- The upper cubic and the lower quadratic signed amplitude
are equal after removing the actual positive constant gain. -/
theorem DirectLastSpectra.signed_amplitudes (Q : DirectLastSpectra K b) (hb : b.natDegree ≤ 7)
    (i : Fin 3) :
    -Q.upperCubic.eval (Q.p i) = Q.lowerPair.eval (Q.p i) * Q.residualAmplitude (Q.p i) := by
  have hzero : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).eval (Q.p i) = 0 := by
    rw [sourceTriple_eval]
    fin_cases i <;> simp
  have h := congrArg (eval (Q.p i)) (Q.square_difference hb)
  simp only [eval_sub, eval_mul, eval_pow, eval_C, hzero, zero_mul, sub_eq_zero] at h
  have hq₀ := Q.p_pos
  have hfirst := Q.x_order (by decide : (0 : Fin 7) < 1)
  have hlate := Q.x_order (by decide : (4 : Fin 7) < 5)
  have hP : Q.upperCubic.eval (Q.p i) < 0 := by
    simp only [DirectLastSpectra.upperCubic, eval_mul, eval_sub, eval_C, eval_X]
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
    simp only [DirectLastSpectra.lowerPair, eval_mul, eval_sub, eval_C, eval_X]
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
noncomputable def DirectLastSourceRoots.feeChart (L : DirectLastSourceRoots Q) :
    LastWordFiveFeeChart := by
  let m (i : Fin 3) :=
    Q.upperCubic.eval (Q.p i) ^ 2 / (Q.p i * (nodeOmit Q.p i).eval (Q.p i))
  have hp (i : Fin 3) : 0 < Q.p i := Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))
  have hP (i : Fin 3) : Q.upperCubic.eval (Q.p i) ≠ 0 := by
    simp only [DirectLastSpectra.upperCubic, eval_mul, eval_sub, eval_C, eval_X]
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
theorem DirectLastSourceRoots.strict_physical_prices (L : DirectLastSourceRoots Q)
    (hb : b.natDegree ≤ 7) :
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (t - Q.x 0) * Q.residualAmplitude t / t) ∧
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (Q.x 6 - t) * Q.residualAmplitude t / t) ∧
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (Q.x 6 - t) * (Q.x 5 - t) * Q.residualAmplitude t / t) := by
  let F := L.feeChart
  have href : (oddAxis b).natDegree ≤ 2 := by rw [L.reference_odd]; compute_degree
  have hp (i : Fin 3) := (Q.p_pos.trans_le (Q.p_order.monotone (Fin.zero_le i))).ne'
  have hw (i : Fin 3) :
      F.weight i = F.P (F.p i) ^ 2 / (F.p i * F.poleDerivative i) := by
    rw [F.poleDerivative_eval]
    simp only [F, feeChart, LastWordFiveFeeChart.P, DirectLastSpectra.upperCubic, eval_mul,
      eval_X, eval_C, eval_sub]
  have hs (i : Fin 3) :
      Q.gain * F.P (F.p i) ^ 2 = F.p i * (oddAxis b).eval (F.p i) * F.lowerOdd (F.p i) := by
    simpa only [F, feeChart, LastWordFiveFeeChart.P, LastWordFiveFeeChart.lowerOdd,
      L.source_odd, sourceTriple_eval, DirectLastSpectra.upperCubic, eval_mul, eval_C, eval_sub,
      eval_X] using Q.upper_at_pole hb i
  have hhB : 0 < (oddAxis b).eval F.b / (nodeProduct F.p).eval F.b := by
    apply div_pos
    · rw [L.reference_odd]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact mul_pos L.gain_pos (mul_pos_of_neg_of_neg (sub_neg.mpr L.early_u)
        (sub_neg.mpr (L.early_u.trans (L.u_middle.trans L.middle_v))))
    · rw [nodeProduct, eval_prod, Fin.prod_univ_three]
      simp only [eval_sub, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr (Q.p_first.trans (Q.x_order (by decide : (0 : Fin 7) < 1))))
          (sub_neg.mpr Q.first_p))
        (sub_neg.mpr (Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2))))
  have hhC : (oddAxis b).eval F.c / (nodeProduct F.p).eval F.c < 0 := by
    apply div_neg_of_pos_of_neg
    · rw [L.reference_odd]
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      exact mul_pos L.gain_pos (mul_pos (sub_pos.mpr (L.u_middle.trans (L.middle_v.trans L.v_late)))
        (sub_pos.mpr L.v_late))
    · rw [nodeProduct, eval_prod, Fin.prod_univ_three]
      simp only [eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr ((Q.p_order (by decide : (0 : Fin 3) < 1)).trans Q.p_second))
          (sub_pos.mpr Q.p_second))
        (sub_neg.mpr ((Q.x_order (by decide : (4 : Fin 7) < 5)).trans Q.second_p))
  obtain ⟨hY₁, hY₂⟩ := F.Y_price_of_actual_reference Q.gain_pos href hp hw hs hhB hhC
  have hread (i : Fin 3) : -F.P (F.p i) = F.D (F.p i) * Q.residualAmplitude (F.p i) := by
    simpa only [F, DirectLastSourceRoots.feeChart, LastWordFiveFeeChart.P, LastWordFiveFeeChart.D,
      DirectLastSpectra.upperCubic, DirectLastSpectra.lowerPair, eval_mul, eval_sub, eval_X, eval_C]
      using Q.signed_amplitudes hb i
  obtain ⟨h₁, h₂⟩ := F.strict_divided_differences Q.residualAmplitude hp hread hw hY₁ hY₂
  exact ⟨h₁, h₂, F.third_divided_difference Q.residualAmplitude hp hread hw hY₁ hY₂⟩

/-- The actual lower-odd source yields both strict divided
differences with the same lower residual amplitude. -/
theorem DirectLastSourceRoots.strict_divided_differences (L : DirectLastSourceRoots Q)
    (hb : b.natDegree ≤ 7) :
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (t - Q.x 0) * Q.residualAmplitude t / t) ∧
    0 < lastWordDD (Q.p 0) (Q.p 1) (Q.p 2)
      (fun t ↦ (Q.x 6 - t) * Q.residualAmplitude t / t) := by
  obtain ⟨h₁, h₂, _⟩ := L.strict_physical_prices hb
  exact ⟨h₁, h₂⟩

end SPR.N7
