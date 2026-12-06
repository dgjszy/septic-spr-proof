import SPR.N7.SinglePoleMotionChart

/-!
# Genuine cubic factors of the two real-square spectrum branches

The factor at each actual reference root follows from its
exact divided difference. The remaining factored polynomials
retain their actual top coefficient, including the linear
factor of the difference and the monic quadratic of the sum.
-/

namespace SPR.N7

open Polynomial

/-- A real cubic with two distinct roots has a real linear
remaining factor with the original leading coefficient. -/
theorem lastWord_cubic_twoRoots {P : ℝ[X]} (hd : P.natDegree = 3)
    {p q : ℝ} (hpq : p ≠ q) (hp : P.eval p = 0) (hq : P.eval q = 0) :
    ∃ α : ℝ, P = C P.leadingCoeff * ((X - C p) * (X - C q)) * (X + C α) := by
  let A : ℝ[X] := (X - C p) * (X - C q)
  have hAm : A.Monic := (monic_X_sub_C p).mul (monic_X_sub_C q)
  have hAd : A.natDegree = 2 := by
    unfold A
    rw [(monic_X_sub_C p).natDegree_mul (monic_X_sub_C q)]
    simp
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hpq).isUnit
  have hdiv : A ∣ P := hcop.mul_dvd (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hq)
  obtain ⟨R, he⟩ := hdiv
  have hP : P ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hd; omega
  have hR : R ≠ 0 := by
    intro h
    exact hP (by rw [he, h, mul_zero])
  have hRd : R.natDegree = 1 := by
    rw [he, natDegree_mul hAm.ne_zero hR, hAd] at hd
    omega
  have hRL : R.coeff 1 = P.leadingCoeff := by
    rw [he, leadingCoeff_mul, hAm.leadingCoeff, one_mul, ← coeff_natDegree, hRd]
  have hR' : R = C (R.coeff 0) + C (R.coeff 1) * X := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' (n := 2) (hRd ▸ by decide)]
    simp [Finset.sum_range_succ]
  let α := R.coeff 0 / P.leadingCoeff
  have hzero : P.leadingCoeff * α = R.coeff 0 :=
    mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hP)
  have hf : R = C P.leadingCoeff * (X + C α) := by
    rw [hR', hRL, mul_add, ← map_mul, hzero]
    ring
  refine ⟨α, ?_⟩
  change P = C P.leadingCoeff * A * (X + C α)
  calc
    _ = A * R := he
    _ = _ := by rw [hf]; ring

/-- A real cubic with one specified root has a monic quadratic
remaining factor after normalizing its actual leading coefficient. -/
theorem lastWord_cubic_oneRoot {P : ℝ[X]} (hd : P.natDegree = 3)
    {w : ℝ} (hw : P.eval w = 0) :
    ∃ A : ℝ[X], A.Monic ∧ A.natDegree = 2 ∧
      P = C P.leadingCoeff * (X - C w) * A := by
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hw
  have hP : P ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hd; omega
  have hRne : R ≠ 0 := by
    intro hz
    exact hP (by rw [hR, hz, mul_zero])
  have hRd : R.natDegree = 2 := by
    rw [hR, natDegree_mul (monic_X_sub_C w).ne_zero hRne, natDegree_X_sub_C] at hd
    omega
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hlead : R.leadingCoeff = P.leadingCoeff := by
    rw [hR, leadingCoeff_mul, (monic_X_sub_C w).leadingCoeff, one_mul]
  let A := C P.leadingCoeff⁻¹ * R
  have hAm : A.Monic := by
    unfold A Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hlead, inv_mul_cancel₀ hl]
  have hAd : A.natDegree = 2 := by
    unfold A
    rw [natDegree_C_mul (inv_ne_zero hl), hRd]
  have hc : C P.leadingCoeff * C P.leadingCoeff⁻¹ = (1 : ℝ[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hl, map_one]
  refine ⟨A, hAm, hAd, ?_⟩
  conv_lhs => rw [hR]
  unfold A
  calc
    _ = (C P.leadingCoeff * C P.leadingCoeff⁻¹) * ((X - C w) * R) := by rw [hc, one_mul]
    _ = _ := by ring

/-- The ordinary coefficient conditions at the two forced width
faces constrain the same monic quadratic and linear factor. -/
theorem lastWord_residual_factor_coeffs {W A : ℝ[X]} {c α : ℝ}
    (hc : 0 < c) (hAm : A.Monic) (hAd : A.natDegree = 2)
    (hW : W = C c * (X + C α) * A) (h₁ : 0 ≤ W.coeff 1) (h₂ : 0 ≤ W.coeff 2) :
    (α = 0 → 0 ≤ A.coeff 1 ∧ 0 ≤ A.coeff 0) ∧
      (W.coeff 2 = 0 → A.coeff 1 = -α ∧ α ^ 2 ≤ A.coeff 0) := by
  have hA₂ : A.coeff 2 = 1 := (congrArg A.coeff hAd).symm.trans hAm.leadingCoeff
  have he : W = C c * (X * A + C α * A) := by rw [hW]; ring
  have hC₁ : W.coeff 1 = c * (A.coeff 0 + α * A.coeff 1) := by
    rw [he, coeff_C_mul, coeff_add, coeff_X_mul, coeff_C_mul]
  have hC₂ : W.coeff 2 = c * (A.coeff 1 + α) := by
    rw [he, coeff_C_mul, coeff_add, coeff_X_mul, coeff_C_mul, hA₂, mul_one]
  constructor
  · intro hα
    rw [hC₁, hα, zero_mul, add_zero] at h₁
    rw [hC₂, hα, add_zero] at h₂
    exact ⟨nonneg_of_mul_nonneg_right h₂ hc, nonneg_of_mul_nonneg_right h₁ hc⟩
  · intro h
    have hsum : A.coeff 1 + α = 0 := (mul_eq_zero.mp (hC₂.symm.trans h)).resolve_left hc.ne'
    have hA₁ : A.coeff 1 = -α := eq_neg_of_add_eq_zero_left hsum
    rw [hC₁, hA₁] at h₁
    have hnon := nonneg_of_mul_nonneg_right h₁ hc
    exact ⟨hA₁, by nlinarith only [hnon]⟩

end SPR.N7
