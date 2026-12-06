import SPR.N7.LastWordCubicFactors

/-!
# The unit-gain real square at zero cubic width

When the two cubics have the same leading coefficient,
their difference has precisely the two actual early roots.
The ordinary width then has degree two. A zero constant
width would give the difference a third distinct root.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

private theorem twoPole_pair_divides {F : ℝ[X]} {p q : ℝ}
    (hpq : p ≠ q) (hp : F.eval p = 0) (hq : F.eval q = 0) :
    (X - C p) * (X - C q) ∣ F :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hpq).isUnit).mul_dvd
    (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)

/-- The unit-gain residual has neither of the required
zero ordinary width coefficients. -/
theorem lastWord_square_unit_width_impossible {p q w : ℝ}
    {P R B W : ℝ[X]} (hp : 0 < p) (hpq : p < q) (hqw : q < w)
    (hPm : P.Monic) (hRm : R.Monic) (hPd : P.natDegree = 3) (hRd : R.natDegree = 3)
    (hPp : P.eval p = R.eval p) (hPq : P.eval q = R.eval q)
    (hPw : P.eval w = -R.eval w) (hPwn : P.eval w ≠ 0)
    (hP₀ : P.eval 0 < 0) (hR₀ : R.eval 0 < 0)
    (hB : B = -((X - C p) * (X - C q) * (X - C w)))
    (hS : P ^ 2 - R ^ 2 = B * W) (hW : ∀ t > 0, 0 < W.eval t)
    (hface : W.coeff 0 = 0 ∨ W.coeff 2 = 0) : False := by
  let U := P - R
  let V := P + R
  let A := (X - C p) * (X - C q)
  have hAm : A.Monic := (monic_X_sub_C p).mul (monic_X_sub_C q)
  have hAd : A.natDegree = 2 := by
    unfold A
    rw [(monic_X_sub_C p).natDegree_mul (monic_X_sub_C q), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hP₃ : P.coeff 3 = 1 := (congrArg P.coeff hPd).symm.trans hPm.leadingCoeff
  have hR₃ : R.coeff 3 = 1 := (congrArg R.coeff hRd).symm.trans hRm.leadingCoeff
  have hUne : U ≠ 0 := by
    intro he
    have hh := congrArg (eval w) he
    simp only [U, eval_sub, eval_zero] at hh
    rw [show R.eval w = -P.eval w by linarith only [hPw]] at hh
    apply hPwn
    linarith only [hh]
  have hUp : U.eval p = 0 := by simp [U, hPp]
  have hUq : U.eval q = 0 := by simp [U, hPq]
  have hU₃ : U.coeff 3 = 0 := by simp [U, hP₃, hR₃]
  have hUbound : U.natDegree ≤ 3 :=
    (natDegree_sub_le P R).trans (max_le hPd.le hRd.le)
  have hUlo : 2 ≤ U.natDegree := hAd ▸ natDegree_le_of_dvd
    (twoPole_pair_divides hpq.ne hUp hUq) hUne
  have hUd : U.natDegree = 2 := by
    have hn : U.natDegree ≠ 3 := by
      intro hr
      have he : U.leadingCoeff = 0 := (congrArg U.coeff hr).trans hU₃
      exact (leadingCoeff_ne_zero.mpr hUne) he
    omega
  have hV₃ : V.coeff 3 = 2 := by simp [V, hP₃, hR₃]; norm_num
  have hVd : V.natDegree = 3 :=
    ((natDegree_add_le P R).trans (max_le hPd.le hRd.le)).antisymm
      (le_natDegree_of_ne_zero (hV₃.trans_ne (by norm_num)))
  have hVn : V ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hVd; omega
  have hBn : B ≠ 0 := by
    rw [hB]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero p) (X_sub_C_ne_zero q))
      (X_sub_C_ne_zero w))
  have hBd : B.natDegree = 3 := by
    rw [hB, natDegree_neg, hAm.natDegree_mul (monic_X_sub_C w), hAd, natDegree_X_sub_C]
  have hWne : W ≠ 0 := by
    intro hz
    have hh := hW 1 zero_lt_one
    simpa [hz] using hh
  have hprod : U * V = B * W := by
    rw [← hS]
    unfold U V
    ring
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hUne hVn, natDegree_mul hBn hWne, hUd, hVd, hBd] at hdeg
  have hW₂ : W.natDegree = 2 := by omega
  rcases hface with h₀ | h₂
  · have he := congrArg (eval 0) hS
    have hW₀ : W.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
    simp only [eval_sub, eval_pow, eval_mul, hW₀, mul_zero, sub_eq_zero] at he
    have hEq : P.eval 0 = R.eval 0 := by
      have he' := (sq_eq_sq₀ (neg_nonneg.mpr hP₀.le) (neg_nonneg.mpr hR₀.le)).mp
        (by simpa only [neg_sq] using he)
      linarith only [he']
    have hU₀ : U.eval 0 = 0 := by simp [U, hEq]
    let r : Fin 3 → ℝ := ![0, p, q]
    have hin : StrictMono r := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
      · exact hp
      · exact hp.trans hpq
      · exact hpq
    have hdiv : nodeProduct r ∣ U := nodeProduct_dvd hin.injective (fun i ↦ by
      fin_cases i
      · exact hU₀
      · exact hUp
      · exact hUq)
    apply hUne (eq_zero_of_dvd_of_natDegree_lt hdiv ?_)
    rw [nodeProduct_degree, hUd, Fintype.card_fin]
    decide
  · have hL := (congrArg W.coeff hW₂).symm.trans (coeff_natDegree (p := W))
    exact (leadingCoeff_ne_zero.mpr hWne) (hL.symm.trans h₂)

end SPR.N7
