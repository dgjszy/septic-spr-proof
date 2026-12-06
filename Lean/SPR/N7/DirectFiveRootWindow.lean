import SPR.N7.DirectFiveHeadFlow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Recovering the three strict root windows

Strict values at the physical head and the four lower and upper contacts
force three distinct roots of the interpolant. The last right endpoint may
be a zero, which is the only root-window equality at a terminal limit.
-/

namespace SPR.N7

open Polynomial Set

/-- Three distinct roots determine a nonzero real polynomial of degree at most three. -/
theorem cubic_eq_of_three_roots {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    (hP : P ≠ 0) {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : P.eval x = 0) (hy : P.eval y = 0) (hz : P.eval z = 0) :
    P = C (P.coeff 3) * ((X - C x) * (X - C y) * (X - C z)) := by
  have hcx := dvd_iff_isRoot.mpr hx
  have hcy := dvd_iff_isRoot.mpr hy
  have hcz := dvd_iff_isRoot.mpr hz
  have hcop (s t : ℝ) (hst : s ≠ t) : IsCoprime (X - C s) (X - C t) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hst).isUnit
  have hdxy := (hcop x y hxy.ne).mul_dvd hcx hcy
  have hdxyz := ((hcop x z (hxy.trans hyz).ne).mul_left (hcop y z hyz.ne)).mul_dvd hdxy hcz
  let F : ℝ[X] := (X - C x) * (X - C y) * (X - C z)
  have hFm : F.Monic := ((monic_X_sub_C x).mul (monic_X_sub_C y)).mul (monic_X_sub_C z)
  have hFd : F.natDegree = 3 := by
    unfold F
    rw [((monic_X_sub_C x).mul (monic_X_sub_C y)).natDegree_mul (monic_X_sub_C z),
      (monic_X_sub_C x).natDegree_mul (monic_X_sub_C y)]
    simp
  obtain ⟨R, hR⟩ : F ∣ P := hdxyz
  have hRn : R ≠ 0 := by
    intro h
    exact hP (by simp [hR, h])
  have hRd : R.natDegree ≤ 0 := by
    rw [hR, natDegree_mul hFm.ne_zero hRn, hFd] at hd
    omega
  have he := eq_C_of_natDegree_le_zero hRd
  have hcoef : P.coeff 3 = R.coeff 0 := by
    rw [hR, he, coeff_mul_C, ← hFd, hFm.coeff_natDegree, one_mul]
    simp
  rw [hcoef, hR]
  conv_lhs => rw [he]
  exact mul_comm _ _

/-- Four alternating strict readings and a final weak reading force the
three root windows and the strictly negative cubic coefficient. -/
theorem cubic_direct_root_windows {P : ℝ[X]} (hd : P.natDegree ≤ 3)
    {f u v a b w : ℝ} (hfu : f < u) (huv : u < v) (hva : v < a) (hab : a < b)
    (hbw : b < w) (hf : 0 < P.eval f) (hu : P.eval u < 0) (hv : P.eval v < 0)
    (ha : 0 < P.eval a) (hb : 0 < P.eval b) (hw : P.eval w ≤ 0) :
    ∃ c₁ c₂ c₃ : ℝ, c₁ ∈ Ioo f u ∧ c₂ ∈ Ioo v a ∧ c₃ ∈ Ioc b w ∧
      0 < -P.coeff 3 ∧ ∀ t, P.eval t = (-P.coeff 3) * ((c₁ - t) * (c₂ - t) * (c₃ - t)) := by
  obtain ⟨c₁, hc₁, hroot₁⟩ := intermediate_value_Icc' hfu.le P.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (P.eval u) (P.eval f) from ⟨hu.le, hf.le⟩)
  obtain ⟨c₂, hc₂, hroot₂⟩ := intermediate_value_Icc hva.le P.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (P.eval v) (P.eval a) from ⟨hv.le, ha.le⟩)
  obtain ⟨c₃, hc₃, hroot₃⟩ := intermediate_value_Icc' hbw.le P.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (P.eval w) (P.eval b) from ⟨hw, hb.le⟩)
  have hcf : f < c₁ := lt_of_le_of_ne hc₁.1 (by
    intro e
    rw [← e] at hroot₁
    exact hf.ne' hroot₁)
  have hcu : c₁ < u := lt_of_le_of_ne hc₁.2 (by
    intro e
    rw [e] at hroot₁
    exact hu.ne hroot₁)
  have hcv : v < c₂ := lt_of_le_of_ne hc₂.1 (by
    intro e
    rw [← e] at hroot₂
    exact hv.ne hroot₂)
  have hca : c₂ < a := lt_of_le_of_ne hc₂.2 (by
    intro e
    rw [e] at hroot₂
    exact ha.ne' hroot₂)
  have hcb : b < c₃ := lt_of_le_of_ne hc₃.1 (by
    intro e
    rw [← e] at hroot₃
    exact hb.ne' hroot₃)
  have h₁₂ := hcu.trans (huv.trans hcv)
  have h₂₃ := hca.trans (hab.trans hcb)
  have hn : P ≠ 0 := by
    intro e
    simp [e] at hf
  have fac := cubic_eq_of_three_roots hd hn h₁₂ h₂₃ hroot₁ hroot₂ hroot₃
  have he (t : ℝ) :
      P.eval t = (-P.coeff 3) * ((c₁ - t) * (c₂ - t) * (c₃ - t)) := by
    conv_lhs => rw [fac]
    simp only [eval_mul, eval_sub, eval_C, eval_X]
    ring
  have hk : 0 < -P.coeff 3 := by
    rw [he f] at hf
    exact pos_of_mul_pos_left hf (mul_nonneg (mul_nonneg (sub_nonneg.mpr hcf.le)
      (sub_nonneg.mpr (hcf.trans h₁₂).le)) (sub_nonneg.mpr (hcf.trans (h₁₂.trans h₂₃)).le))
  exact ⟨c₁, c₂, c₃, ⟨hcf, hcu⟩, ⟨hcv, hca⟩, ⟨hcb, hc₃.2⟩, hk, he⟩

namespace DirectFiveJets

variable (J : DirectFiveJets)

/-- The last-root partial is the test at the actual moving root, scaled by
the two fixed double-contact factors. -/
theorem lastGain_eq (hab : J.a ≠ J.b) {w β : ℝ} (hwa : w ≠ J.a) (hwb : w ≠ J.b) :
    J.lastGain w β = -(2 * (J.curve w β).eval w) / (J.doubleContact.eval w) ^ 2 := by
  simpa only [lastGain, curve, lastPartial, doubleContact, eval_mul, eval_sub, eval_X, eval_C]
    using directHermite_last_root_gain hab hwa hwb _ _ _ _

/-- The shift partial is the test at the negative outer root, scaled by
the two fixed double-contact factors. -/
theorem shiftGain_eq (hab : J.a ≠ J.b) {w β : ℝ} (ha : -β ≠ J.a) (hb : -β ≠ J.b) :
    J.shiftGain w = (J.curve w β).eval (-β) / (J.doubleContact.eval (-β)) ^ 2 := by
  rw [J.curve_eq_shift_jets]
  simpa only [shiftGain, shiftPartial, doubleContact, eval_mul, eval_sub, eval_X, eval_C]
    using directHermite_shift_gain hab ha hb _ _ _ _

end DirectFiveJets

end SPR.N7
