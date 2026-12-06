import SPR.N7.SquareExteriorContact
import Mathlib.Topology.Order.IntermediateValue

/-!
# The real root amplitude on the zero quadratic width face

The zero quadratic coefficient fixes the normalized contact
sum. The amplitude is unique on the positive branch. The
inverse exterior parameter can be solved rationally from
that sum, so the continuous path can use amplitude itself.
-/

namespace SPR.N7

open Set

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- Early values at the first and second finite reference poles. -/
noncomputable def earlyZero (x : ℝ) : ℝ := A.t ^ 2 * x ^ 2 / ((1 - A.t) ^ 2 * A.P ^ 2)
noncomputable def earlyFirst (x : ℝ) : ℝ := A.t ^ 2 * (1 - x) ^ 2 / A.Q ^ 2

/-- The two high ordinary coefficients from those early values. -/
noncomputable def i₂ (x : ℝ) : ℝ :=
  (A.t + (1 - A.t) * A.earlyZero x - A.earlyFirst x) / (A.t * (1 - A.t))
noncomputable def i₁ (x : ℝ) : ℝ := 1 - A.earlyZero x - A.i₂ x

/-- The true quadratic width divided by the squared contact leading term. -/
noncomputable def quadraticBudget (r x : ℝ) : ℝ :=
  A.i₁ x - (2 * A.rootSum r - 1 - A.t) * A.i₂ x

/-- For positive amplitudes up to one, the early value at zero
increases and the early value at the first pole decreases. -/
theorem early_values_order {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    A.earlyZero x < A.earlyZero y ∧ A.earlyFirst y < A.earlyFirst x := by
  have ht := sq_pos_of_pos A.t_pos
  have hd := sq_pos_of_pos (sub_pos.mpr A.t_lt_one)
  have hP := sq_pos_of_pos (zero_lt_one.trans A.P_gt_one)
  have hQ := sq_pos_of_pos A.Q_pos
  constructor
  · unfold earlyZero
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx (hx.trans hxy.le)).mpr hxy) ht) (mul_pos hd hP)
  · unfold earlyFirst
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left
        ((sq_lt_sq₀ (sub_nonneg.mpr hy) (sub_nonneg.mpr (hxy.le.trans hy))).mpr
          (sub_lt_sub_left hxy 1)) ht) hQ

/-- The linear early coefficient decreases and the quadratic
one increases as the real root amplitude advances. -/
theorem early_coeffs_order {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    A.i₁ y < A.i₁ x ∧ A.i₂ x < A.i₂ y := by
  obtain ⟨h₀, h₁⟩ := A.early_values_order hx hxy hy
  have hi₂ : A.i₂ x < A.i₂ y := by
    unfold i₂
    apply div_lt_div_of_pos_right _ (mul_pos A.t_pos (sub_pos.mpr A.t_lt_one))
    have hinc := mul_lt_mul_of_pos_left h₀ (sub_pos.mpr A.t_lt_one)
    linarith only [hinc, h₁]
  exact ⟨by unfold i₁; linarith only [h₀, hi₂], hi₂⟩

/-- The quadratic width condition permits at most one amplitude
in its closed physical interval. -/
theorem quadraticBudget_strictAntiOn {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (A.quadraticBudget r) (Icc 0 1) := by
  intro x hx y hy hxy
  have h := A.early_coeffs_order hx.1 hxy hy.2
  have hP : 0 < 2 * A.rootSum r - 1 - A.t := by
    linarith only [A.rootSum_gt_one hr.1 hr.2, A.t_lt_one]
  have hmul := mul_lt_mul_of_pos_left h.2 hP
  unfold quadraticBudget
  linarith only [h.1, hmul]

/-- At amplitude one the quadratic width is already strictly
negative for every exterior parameter in the relevant interval. -/
theorem quadraticBudget_at_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    A.quadraticBudget r 1 < 0 := by
  have hZ : 0 < A.earlyZero 1 := by
    unfold earlyZero
    exact div_pos (mul_pos (sq_pos_of_pos A.t_pos) (by norm_num))
      (mul_pos (sq_pos_of_pos (sub_pos.mpr A.t_lt_one))
        (sq_pos_of_pos (zero_lt_one.trans A.P_gt_one)))
  have hF : A.earlyFirst 1 = 0 := by simp [earlyFirst]
  have hi₂ : 1 < A.i₂ 1 := by
    unfold i₂
    apply (one_lt_div (mul_pos A.t_pos (sub_pos.mpr A.t_lt_one))).mpr
    rw [hF, sub_zero]
    have h₁ := mul_pos (sub_pos.mpr A.t_lt_one) hZ
    nlinarith only [h₁, sq_pos_of_pos A.t_pos]
  have hi₁ : A.i₁ 1 < 0 := by unfold i₁; linarith only [hi₂, hZ]
  have hS : 0 < 2 * A.rootSum r - 1 - A.t := by
    linarith only [A.rootSum_gt_one hr.1 hr.2, A.t_lt_one]
  unfold quadraticBudget
  exact sub_neg.mpr (hi₁.trans (mul_pos hS (zero_lt_one.trans hi₂)))

/-- For every smaller inverse exterior parameter the same
zero quadratic-width path has an amplitude no smaller than
the original amplitude, and still strictly below one. -/
theorem quadraticBudget_root_exists {r₀ r x₀ : ℝ} (hr₀ : r₀ ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc 0 r₀) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hi₂ : 0 < A.i₂ x₀) (hzero : A.quadraticBudget r₀ x₀ = 0) :
    ∃ x ∈ Ico x₀ 1, A.quadraticBudget r x = 0 := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hr₀.2⟩
  have hS : A.rootSum r ≤ A.rootSum r₀ :=
    A.rootSum_strictMonoOn.monotoneOn hr'.2 hr₀.2 hr.2
  have hstart : 0 ≤ A.quadraticBudget r x₀ := by
    have h := mul_nonneg (sub_nonneg.mpr hS) hi₂.le
    unfold quadraticBudget at hzero ⊢
    linarith only [hzero, h]
  have hlast := A.quadraticBudget_at_one hr'
  have hc : Continuous (A.quadraticBudget r) := by
    unfold quadraticBudget i₁ i₂ earlyZero earlyFirst
    fun_prop
  have hz : 0 ∈ Icc (A.quadraticBudget r 1) (A.quadraticBudget r x₀) := ⟨hlast.le, hstart⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hx₀.2.le hc.continuousOn hz
  have hx₁ : x < 1 := hx.2.lt_of_ne (fun h ↦ hlast.ne (h ▸ he))
  exact ⟨x, ⟨hx.1, hx₁⟩, he⟩

/-- Inverting the normalized contact sum requires only a rational
map in the sum. Denominators stay positive everywhere along it. -/
theorem inverse_exterior_from_sum {r : ℝ} (hr : r ≤ 1) :
    0 < A.gap₁ + A.rootSum r * A.gap₂ ∧
      r = (A.k₁ + A.rootSum r * A.k₂) / (A.gap₁ + A.rootSum r * A.gap₂) := by
  have hG := A.g₂_pos hr
  have hroot : A.rootSum r * A.g₂ r = -A.g₁ r := div_mul_cancel₀ _ hG.ne'
  have he : (A.gap₁ + A.rootSum r * A.gap₂) * A.g₂ r = A.det := by
    unfold g₁ g₂ at hroot
    unfold g₂ det
    linear_combination A.gap₂ * hroot
  have hd : 0 < A.gap₁ + A.rootSum r * A.gap₂ := by
    apply pos_of_mul_pos_left _ hG.le
    rw [he]
    exact A.det_pos
  refine ⟨hd, (eq_div_iff hd.ne').mpr ?_⟩
  unfold g₂ g₁ at hroot
  linear_combination -hroot

end SquareExteriorPrices

end SPR.N7
