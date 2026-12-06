import SPR.N7.DirectLastSpectra

/-!
# The common lower residual and the original ordinary width

The three actual reference poles cancel the width term.
The two factoring polynomials therefore read the same
positive value at every pole, and the top coefficient of
the residual pays the cubic term of the true even width.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The exact upper cubic tied to the three actual upper contacts. -/
noncomputable def DirectLastSpectra.upperCubic {K : Box 7} {b : ℝ[X]}
    (Q : DirectLastSpectra K b) : ℝ[X] :=
  (X - C (Q.x 0)) * (X - C (Q.x 1)) * (X - C (Q.x 6))

/-- The fixed two genuine lower contacts. -/
noncomputable def DirectLastSpectra.lowerPair {K : Box 7} {b : ℝ[X]}
    (Q : DirectLastSpectra K b) : ℝ[X] :=
  (X - C (Q.x 4)) * (X - C (Q.x 5))

/-- The actual difference is one exact ordinary width multiplied
by the same reference triple. -/
theorem DirectLastSpectra.square_difference {K : Box 7} {b : ℝ[X]} (Q : DirectLastSpectra K b)
    (hb : b.natDegree ≤ 7) :
    C Q.gain * Q.upperCubic ^ 2 - Q.lowerPair ^ 2 * Q.H =
      sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K := by
  rw [show C Q.gain * Q.upperCubic ^ 2 = _ from Q.upper_factor.symm,
    show Q.lowerPair ^ 2 * Q.H = _ from Q.lower_factor.symm,
    directLastSpectrum_difference K hb, Q.reference]

/-- At each of the three actual reference poles the two
squared spectra take the same strictly positive value. -/
theorem DirectLastSpectra.residual_pos_at_poles {K : Box 7} {b : ℝ[X]} (Q : DirectLastSpectra K b)
    (hb : b.natDegree ≤ 7) (i : Fin 3) :
    0 < Q.H.eval (Q.p i) := by
  have hx₀₁ := Q.x_order (by decide : (0 : Fin 7) < 1)
  have hx₁₆ := Q.x_order (by decide : (1 : Fin 7) < 6)
  have hpi₀ : Q.p i ≠ Q.x 0 := by
    fin_cases i
    · exact Q.p_first.ne
    · exact (hx₀₁.trans Q.first_p).ne'
    · exact (hx₀₁.trans (Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2)))).ne'
  have hpi₁ : Q.p i ≠ Q.x 1 := by
    fin_cases i
    · exact (Q.p_first.trans hx₀₁).ne
    · exact Q.first_p.ne'
    · exact (Q.first_p.trans (Q.p_order (by decide : (1 : Fin 3) < 2))).ne'
  have hpi₆ : Q.p i ≠ Q.x 6 :=
    ((Q.p_order.monotone (Fin.le_last i)).trans_lt Q.p_last).ne
  have hP : Q.upperCubic.eval (Q.p i) ≠ 0 := by
    simp only [upperCubic, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpi₀) (sub_ne_zero.mpr hpi₁))
      (sub_ne_zero.mpr hpi₆)
  have hz : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).eval (Q.p i) = 0 := by
    fin_cases i <;> simp [sourceTriple_eval]
  have h := congrArg (eval (Q.p i)) (Q.square_difference hb)
  simp only [eval_sub, eval_mul, eval_pow, eval_C, hz, zero_mul, sub_eq_zero] at h
  have hp := mul_pos Q.gain_pos (sq_pos_of_ne_zero hP)
  rw [h] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The lower-spectrum leading price accounts for the same
cubic coefficient of the ordinary width. -/
theorem DirectLastSpectra.residual_top {K : Box 7} {b : ℝ[X]} (Q : DirectLastSpectra K b)
    (hb : b.natDegree ≤ 7) : Q.H.coeff 2 = Q.gain + (evenWidth K).coeff 3 := by
  have hP : Q.upperCubic.Monic :=
    ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hD : Q.lowerPair.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hPd : Q.upperCubic.natDegree = 3 := by
    unfold upperCubic
    rw [((monic_X_sub_C _).mul (monic_X_sub_C _)).natDegree_mul (monic_X_sub_C _),
      (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
    simp
  have hDd : Q.lowerPair.natDegree = 2 := by
    unfold lowerPair
    rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
    simp
  have hP₂ : (Q.upperCubic ^ 2).natDegree = 6 := by rw [natDegree_pow, hPd]
  have hD₂ : (Q.lowerPair ^ 2).natDegree = 4 := by rw [natDegree_pow, hDd]
  have hp : (Q.upperCubic ^ 2).coeff 6 = 1 :=
    (congrArg (Q.upperCubic ^ 2).coeff hP₂).symm.trans (hP.pow 2).leadingCoeff
  have hq : (Q.lowerPair ^ 2).coeff 4 = 1 :=
    (congrArg (Q.lowerPair ^ 2).coeff hD₂).symm.trans (hD.pow 2).leadingCoeff
  have hRefd : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).natDegree = 3 := by
    rw [sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num : (-1 : ℝ) ≠ 0),
      nodeProduct_degree, Fintype.card_fin]
  have hWd : (evenWidth K).natDegree ≤ 3 := by unfold evenWidth; compute_degree
  have hm : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).coeff 3 = -1 := by
    exact (congrArg (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).coeff hRefd).symm.trans
      (coeff_natDegree.trans (sourceTriple_lc _ _ _))
  have he := congrArg (fun P : ℝ[X] ↦ P.coeff 6) (Q.square_difference hb)
  simp only [coeff_sub, coeff_C_mul, hp] at he
  rw [show (Q.lowerPair ^ 2 * Q.H).coeff 6 =
      (Q.lowerPair ^ 2).coeff 4 * Q.H.coeff 2 from
      coeff_mul_add_eq_of_natDegree_le hD₂.le Q.residual_degree,
    show (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K).coeff 6 =
      (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).coeff 3 * (evenWidth K).coeff 3 from
      coeff_mul_add_eq_of_natDegree_le hRefd.le hWd,
    hq, hm] at he
  linarith only [he]

end SPR.N7
