import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Real and conjugate-pair factors of the weak cubic residual

The positive constant term and nonnegativity on the closed positive
axis give one negative factor. The remaining quadratic either has two
negative roots or is a squared complex modulus at every real argument.
-/

namespace SPR.N7

open Polynomial Filter Set

private theorem cubic_negative_root {R : ℝ[X]} (hmonic : R.Monic) (hd : R.natDegree = 3)
    (h₀ : 0 < R.eval 0) : ∃ r : ℝ, r < 0 ∧ R.IsRoot r := by
  let P := R.comp (-X)
  have hp : P.natDegree = 3 := by simp [P, natDegree_comp, hd]
  have hl : P.leadingCoeff = -1 := by
    dsimp only [P]
    rw [leadingCoeff_comp (by simp), hd, hmonic.leadingCoeff]
    norm_num
  have hol := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide)) (by rw [hl]; norm_num)
  obtain ⟨x, hx, hPx⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hol.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  have hneg : R.eval (-x) < 0 := by simpa [P, eval_comp] using hPx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (neg_nonpos.mpr hx.le) R.continuous.continuousOn
    (show 0 ∈ Icc (R.eval (-x)) (R.eval 0) from ⟨hneg.le, h₀.le⟩)
  exact ⟨r, hr.2.lt_of_ne (by intro hz; rw [hz] at he; exact h₀.ne' he), he⟩

private theorem monic_quadratic_center {Q : ℝ[X]} (hm : Q.Monic) (hd : Q.natDegree = 2) :
    ∃ m δ : ℝ, ∀ t : ℝ, Q.eval t = (t - m) ^ 2 + δ := by
  have hcoeff : Q.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  have hform : Q = C (Q.coeff 0) + C (Q.coeff 1) * X + X ^ 2 := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, hcoeff]
  refine ⟨-Q.coeff 1 / 2, Q.coeff 0 - (-Q.coeff 1 / 2) ^ 2, fun t ↦ ?_⟩
  conv_lhs => rw [hform]
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow]
  ring

/-- The monic cubic remaining after two contacts has a negative real
factor and either a conjugate-pair factor or two further negative factors.
A repeated real root is represented by the squared modulus branch. -/
theorem eightTail_residual_root_alternatives {R : ℝ[X]} (hm : R.Monic) (hd : R.natDegree = 3)
    (h₀ : 0 < R.eval 0) (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ R.eval t) :
    ∃ r : ℝ, r < 0 ∧
      ((∃ ζ : ℂ, ∀ t : ℝ, R.eval t = (t - r) * ‖(t : ℂ) - ζ‖ ^ 2) ∨
       (∃ v w : ℝ, v < w ∧ w < 0 ∧ ∀ t : ℝ, R.eval t = (t - r) * (t - v) * (t - w))) := by
  obtain ⟨r, hr, hroot⟩ := cubic_negative_root hm hd h₀
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ₀ : Q ≠ 0 := by intro he; exact hm.ne_zero (by simp [hQ, he])
  have hQd : Q.natDegree = 2 := by
    rw [hQ, natDegree_mul (monic_X_sub_C r).ne_zero hQ₀, natDegree_X_sub_C] at hd
    omega
  have hQm : Q.Monic := by
    unfold Monic at hm ⊢
    simpa only [hQ, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] using hm
  have heval (t : ℝ) : R.eval t = (t - r) * Q.eval t := by
    simp only [hQ, eval_mul, eval_sub, eval_X, eval_C]
  have hQpos : 0 < Q.eval 0 := by
    rw [heval 0] at h₀
    exact pos_of_mul_pos_right h₀ (sub_nonneg.mpr hr.le)
  have hQnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t := by
    have h := hn t ht
    rw [heval] at h
    exact nonneg_of_mul_nonneg_right h (sub_pos.mpr (hr.trans_le ht))
  obtain ⟨m, δ, hcenter⟩ := monic_quadratic_center hQm hQd
  refine ⟨r, hr, ?_⟩
  by_cases hδ : 0 ≤ δ
  · refine Or.inl ⟨⟨m, Real.sqrt δ⟩, fun t ↦ ?_⟩
    rw [heval, hcenter, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
      ← sq, neg_sq, Real.sq_sqrt hδ]
  · have hδ' : 0 < -δ := neg_pos.mpr (lt_of_not_ge hδ)
    let v := m - Real.sqrt (-δ)
    let w := m + Real.sqrt (-δ)
    have hvw : v < w := by dsimp only [v, w]; linarith [Real.sqrt_pos.mpr hδ']
    have htwo (t : ℝ) : Q.eval t = (t - v) * (t - w) := by
      rw [hcenter]
      dsimp only [v, w]
      nlinarith only [Real.sq_sqrt hδ'.le]
    have hw₀ : w ≠ 0 := by
      intro hw
      rw [htwo, hw, sub_self, mul_zero] at hQpos
      exact (lt_irrefl 0) hQpos
    have hw : w < 0 := by
      by_contra! hwpos
      have hwpos := hwpos.lt_of_ne hw₀.symm
      let t := (max 0 v + w) / 2
      have htM : max 0 v < t := by
        dsimp only [t]
        linarith only [max_lt hwpos hvw]
      have htw : t < w := by
        dsimp only [t]
        linarith only [max_lt hwpos hvw]
      have hQ := hQnonneg t ((le_max_left 0 v).trans htM.le)
      rw [htwo] at hQ
      exact hQ.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr ((le_max_right 0 v).trans_lt htM))
        (sub_neg.mpr htw))
    exact Or.inr ⟨v, w, hvw, hw, fun t ↦ by rw [heval, htwo, mul_assoc]⟩

end SPR.N7
