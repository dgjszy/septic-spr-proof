import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The one real root of the ordinary cubic even width

With positive constant and cubic coefficients and a missing
quadratic coefficient, the physical width is strictly
increasing across the real line. Its unique negative root
leaves an explicit positive-definite quadratic factor.
-/

namespace SPR.N7

open Set Polynomial

/-- The monic ordinary cubic without a quadratic term. -/
noncomputable def lastWordWidthCubic (a b t : ℝ) : ℝ := t ^ 3 + a * t + b

/-- On the complete real line, the nonnegative linear
coefficient preserves the strict increase of the cubic. -/
theorem lastWordWidthCubic_strictMono {a b : ℝ} (ha : 0 ≤ a) :
    StrictMono (lastWordWidthCubic a b) := by
  intro x y hxy
  have hsq : 0 < (y - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxy)
  have hquad : 0 < y ^ 2 + y * x + x ^ 2 + a := by
    nlinarith only [hsq, sq_nonneg (y + x), ha]
  have hp := mul_pos (sub_pos.mpr hxy) hquad
  unfold lastWordWidthCubic
  nlinarith only [hp]

/-- The cubic has a unique real root, necessarily strictly negative. -/
theorem lastWordWidthCubic_unique_negative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ T > 0, ∀ t : ℝ, lastWordWidthCubic a b t = 0 ↔ t = -T := by
  let l := -(b + 1)
  have hl : l < 0 := neg_neg_of_pos (add_pos hb zero_lt_one)
  have hlv : lastWordWidthCubic a b l ≤ 0 := by
    have h₁ : (1 : ℝ) < b + 1 := by linarith only [hb]
    have hp := (sq_lt_sq₀ zero_le_one (zero_lt_one.trans h₁).le).mpr h₁
    rw [one_pow] at hp
    have hm : b + 1 < (b + 1) ^ 3 := by
      have h := mul_lt_mul_of_pos_left hp (add_pos hb zero_lt_one)
      nlinarith only [h]
    have hlin : a * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hl.le
    unfold lastWordWidthCubic
    have hcub : l ^ 3 = -(b + 1) ^ 3 := by unfold l; ring
    rw [hcub]
    linarith only [hm, hlin]
  have hR : lastWordWidthCubic a b 0 = b := by simp [lastWordWidthCubic]
  have hcont : Continuous (lastWordWidthCubic a b) := by unfold lastWordWidthCubic; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hl.le hcont.continuousOn
    (show 0 ∈ Icc (lastWordWidthCubic a b l) (lastWordWidthCubic a b 0) by
      rw [hR]
      exact ⟨hlv, hb.le⟩)
  have hr₀ : r < 0 := by
    apply hr.2.lt_of_ne
    intro h
    rw [h, hR] at he
    exact hb.ne' he
  refine ⟨-r, neg_pos.mpr hr₀, fun t ↦ ?_⟩
  rw [neg_neg, ← he]
  exact (lastWordWidthCubic_strictMono ha).injective.eq_iff

/-- The exact ordinary quadratic factor at the unique physical root. -/
theorem lastWordWidthCubic_factor {a b T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (hzero : lastWordWidthCubic a b (-T) = 0) :
    (X ^ 3 + C a * X + C b : ℝ[X]) =
      (X + C T) * (X ^ 2 - C T * X + C (T ^ 2 + a)) ∧
      ∀ t : ℝ, 0 < t ^ 2 - T * t + T ^ 2 + a := by
  constructor
  · apply Polynomial.funext
    intro t
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_sub]
    unfold lastWordWidthCubic at hzero
    linear_combination hzero
  · intro t
    nlinarith only [sq_nonneg (t - T / 2), sq_pos_of_pos hT, ha]

/-- A genuinely cubic physical width with its missing ordinary
quadratic term is exactly a cubic with a nonnegative linear
coefficient and positive constant. -/
theorem lastWord_width_cubic_readout {W : ℝ[X]} (hW : W.natDegree ≤ 3)
    (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3) :
    W = C (W.coeff 3) * (X ^ 3 + C (W.coeff 1 / W.coeff 3) * X + C (W.coeff 0 / W.coeff 3)) := by
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> norm_num [coeff_C_mul, coeff_add, coeff_X_pow, coeff_mul_X,
      h₂, h₃.ne', mul_div_cancel₀]
  · rw [coeff_eq_zero_of_natDegree_lt (hW.trans_lt (lt_of_not_ge hj))]
    apply (coeff_eq_zero_of_natDegree_lt _).symm
    have hdeg : (C (W.coeff 3) * (X ^ 3 + C (W.coeff 1 / W.coeff 3) * X +
        C (W.coeff 0 / W.coeff 3))).natDegree ≤ 3 := by compute_degree
    exact hdeg.trans_lt (lt_of_not_ge hj)

end SPR.N7
