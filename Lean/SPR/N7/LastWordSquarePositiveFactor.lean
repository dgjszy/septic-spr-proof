import SPR.N7.LastWordCubicFactors
import SPR.N7.LastWordRealRootBudget

/-!
# The positive cubic width case of the real residual exclusion

The two cubic factors share the three actual reference roots.
Cancelling those factors keeps the original ordinary width.
On either selected face, the two remaining root quotient
values contradict the strict physical price.
-/

namespace SPR.N7

open Polynomial

/-- The two true factorizations determine the two price
quotients at the first early contact and at the actual square root. -/
theorem lastWord_factored_quotients {θ α p q w a r s d : ℝ} {A : ℝ[X]}
    (hAm : A.Monic) (hAd : A.natDegree = 2)
    (hs : s = A.coeff 1) (hd : d = A.coeff 0)
    (hp : p < a) (ha : a < q) (hqr : q < r) (hrw : r < w)
    (haA : 0 < A.eval a) (hrA : 0 < A.eval r)
    (hearly : θ * (a - p) * (a - q) * (a + α) = (a - w) * A.eval a)
    (hlate : -θ * (r - p) * (r - q) * (r + α) = (r - w) * A.eval r) :
    lastWordRootQuotient θ α p s d a = (w - a) / (q - a) ∧
      lastWordRootQuotient θ α p s d r = (w - r) / (r - q) := by
  have hA₂ : A.coeff 2 = 1 := (congrArg A.coeff hAd).symm.trans hAm.leadingCoeff
  have hA (t : ℝ) : t ^ 2 + s * t + d = A.eval t := by
    rw [motionQuadratic_eval hAd.le, hA₂, hs, hd, one_mul]
  unfold lastWordRootQuotient
  rw [hA, hA]
  constructor
  · apply (div_eq_div_iff haA.ne' (sub_pos.mpr ha).ne').mpr
    linear_combination -hearly
  · apply (div_eq_div_iff hrA.ne' (sub_pos.mpr hqr).ne').mpr
    linear_combination -hlate

/-- With a strictly positive cubic width, no square residual
survives either of the two forced ordinary width faces. -/
theorem lastWord_square_positive_width_impossible {p q w a r k : ℝ}
    {P R B W : ℝ[X]} (hp : 0 < p) (ha : p < a) (haq : a < q) (hqr : q < r) (hrw : r < w)
    (hk : 1 < k) (hPm : P.Monic) (hRm : R.Monic) (hPd : P.natDegree = 3)
    (hRd : R.natDegree = 3)
    (hPp : P.eval p = k * R.eval p) (hPq : P.eval q = k * R.eval q)
    (hPw : P.eval w = -(k * R.eval w)) (hPa : P.eval a = 0) (hRr : R.eval r = 0)
    (hP₀ : P.eval 0 < 0) (hR₀ : R.eval 0 < 0)
    (hB : B = -((X - C p) * (X - C q) * (X - C w)))
    (hS : P ^ 2 - (C k * R) ^ 2 = B * W)
    (hW : ∀ t > 0, 0 < W.eval t) (hWn : ∀ i, 0 ≤ W.coeff i)
    (hface : W.coeff 0 = 0 ∨ W.coeff 2 = 0)
    (hprice : a * r * (w - p) * (w - q) < 2 * p * q * (w - r) * (w - a)) : False := by
  let U := P - C k * R
  let V := P + C k * R
  have hk₀ := zero_lt_one.trans hk
  have hak := hp.trans ha
  have hr := hak.trans (haq.trans hqr)
  have hk₁ : k ≠ 0 := hk₀.ne'
  have hP₃ : P.coeff 3 = 1 := (congrArg P.coeff hPd).symm.trans hPm.leadingCoeff
  have hR₃ : R.coeff 3 = 1 := (congrArg R.coeff hRd).symm.trans hRm.leadingCoeff
  have hU₃ : U.coeff 3 = 1 - k := by simp [U, coeff_C_mul, hP₃, hR₃]
  have hV₃ : V.coeff 3 = 1 + k := by simp [V, coeff_C_mul, hP₃, hR₃]
  have hKR : (C k * R).natDegree = 3 := by rw [natDegree_C_mul hk₁, hRd]
  have hUd : U.natDegree = 3 :=
    ((natDegree_sub_le P (C k * R)).trans (max_le hPd.le hKR.le)).antisymm
      (le_natDegree_of_ne_zero (hU₃.trans_ne (sub_ne_zero.mpr hk.ne)))
  have hVd : V.natDegree = 3 :=
    ((natDegree_add_le P (C k * R)).trans (max_le hPd.le hKR.le)).antisymm
      (le_natDegree_of_ne_zero (hV₃.trans_ne (add_pos zero_lt_one hk₀).ne'))
  have hUl : U.leadingCoeff = 1 - k := (congrArg U.coeff hUd).trans hU₃
  have hVl : V.leadingCoeff = 1 + k := (congrArg V.coeff hVd).trans hV₃
  have hUp : U.eval p = 0 := by simp [U, hPp]
  have hUq : U.eval q = 0 := by simp [U, hPq]
  have hVw : V.eval w = 0 := by simp [V, hPw]
  obtain ⟨α, hU⟩ := lastWord_cubic_twoRoots hUd (ha.trans haq).ne hUp hUq
  obtain ⟨A, hAm, hAd, hV⟩ := lastWord_cubic_oneRoot hVd hVw
  rw [hUl] at hU
  rw [hVl] at hV
  have hprog : U * V = B * W := by
    rw [← hS]
    unfold U V
    ring
  have hWf : W = C (k ^ 2 - 1) * (X + C α) * A := by
    have hBn : B ≠ 0 := by
      rw [hB]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero p) (X_sub_C_ne_zero q))
        (X_sub_C_ne_zero w))
    apply mul_left_cancel₀ hBn
    rw [← hprog, hU, hV, hB]
    simp only [map_add, map_sub, map_pow, map_one]
    ring
  have hc : 0 < k ^ 2 - 1 := by
    have h := (sq_lt_sq₀ zero_le_one hk₀.le).mpr hk
    nlinarith only [h]
  have hα : 0 ≤ α := by
    by_contra! hh
    have h := hW _ (neg_pos.mpr hh)
    rw [hWf] at h
    simp at h
  have hAp {t : ℝ} (ht : 0 < t) : 0 < A.eval t := by
    have h := hW t ht
    rw [hWf, eval_mul, eval_mul, eval_C, eval_add, eval_X, eval_C] at h
    exact pos_of_mul_pos_right h (mul_nonneg hc.le (add_nonneg ht.le hα))
  let θ := (k - 1) / (k + 1)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hk) (add_pos hk₀ zero_lt_one)
  have hθ₁ : θ < 1 := (div_lt_one (add_pos hk₀ zero_lt_one)).mpr (by linarith)
  have hUae := congrArg (eval a) hU
  have hVae := congrArg (eval a) hV
  have hUre := congrArg (eval r) hU
  have hVre := congrArg (eval r) hV
  simp only [U, V, hPa, hRr, eval_sub, eval_add, eval_mul, eval_C, eval_X, zero_sub,
    mul_zero, add_zero, sub_zero] at hUae hVae hUre hVre
  have hθe : θ * (a - p) * (a - q) * (a + α) = (a - w) * A.eval a := by
    apply mul_left_cancel₀ (add_pos hk₀ zero_lt_one).ne'
    unfold θ
    field_simp [show k + 1 ≠ 0 from (add_pos hk₀ zero_lt_one).ne']
    linear_combination hUae + hVae
  have hθl : -θ * (r - p) * (r - q) * (r + α) = (r - w) * A.eval r := by
    apply mul_left_cancel₀ (add_pos hk₀ zero_lt_one).ne'
    unfold θ
    field_simp [show k + 1 ≠ 0 from (add_pos hk₀ zero_lt_one).ne']
    linear_combination hVre - hUre
  obtain ⟨hearly, hlate⟩ := lastWord_factored_quotients hAm hAd rfl rfl ha haq hqr hrw
    (hAp hak) (hAp hr) hθe hθl
  obtain ⟨hreg₀, hreg₂⟩ := lastWord_residual_factor_coeffs hc hAm hAd hWf (hWn 1) (hWn 2)
  rcases hface with hzero | hquad
  · have hWzero : W.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
    have he := congrArg (eval 0) hS
    simp only [eval_sub, eval_pow, eval_mul, eval_C, hWzero, mul_zero, sub_eq_zero] at he
    have hPread : P.eval 0 = k * R.eval 0 := by
      have hx := (sq_eq_sq₀ (neg_nonneg.mpr hP₀.le)
        (neg_nonneg.mpr (mul_neg_of_pos_of_neg hk₀ hR₀).le)).mp (by simpa using he)
      linarith only [hx]
    have hUzero : U.eval 0 = 0 := by simp [U, hPread]
    rw [hU] at hUzero
    simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, zero_sub, zero_add] at hUzero
    have hz : α = 0 := (mul_eq_zero.mp hUzero).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hk.ne)
        (mul_ne_zero (neg_ne_zero.mpr hp.ne') (neg_ne_zero.mpr (hak.trans haq).ne')))
    obtain ⟨hs, hd⟩ := hreg₀ hz
    rw [hz] at hearly
    have hsmall := lastWord_rootQuotient_constant hθ hθ₁ hp ha hs hd
    rw [hearly] at hsmall
    have hlarge : 1 < (w - a) / (q - a) :=
      (one_lt_div (sub_pos.mpr haq)).mpr (sub_lt_sub_right (hqr.trans hrw) _)
    exact hlarge.not_ge hsmall.le
  · obtain ⟨hs, hd⟩ := hreg₂ hquad
    rw [hs] at hearly hlate
    exact lastWord_quadratic_realRoot_impossible hθ hθ₁ hα hp ha haq hqr hrw hd
      hearly hlate hprice

end SPR.N7
