import SPR.N7.SquareExteriorBudgetReadings

/-!
# Strict gain of the original ordinary linear width

At fixed exterior position the interpolation has two strict
positive gains. At fixed amplitude the same normalized linear
budget increases as the inverse exterior parameter decreases
from a zero quadratic width, including at the closed endpoint.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- The linear coefficient divided by the squared contact leading term. -/
noncomputable def linearBudget (r x : ℝ) : ℝ := (A.width r x).coeff 1 / (A.g₂ r) ^ 2

/-- The slope of the ordinary contact product is below the first node. -/
theorem slope_lt_first : A.slope < A.t := by
  have ht := sub_pos.mpr A.t_lt_one
  have hd := A.det_pos
  unfold slope
  apply (div_lt_iff₀ hd).mpr
  rw [A.gap₂_eq, A.det_eq]
  field_simp [A.t_pos.ne', ht.ne']
  have h := mul_pos (mul_pos A.Q_pos ht) (sub_pos.mpr A.P_gt_one)
  nlinarith only [h, mul_pos h A.t_pos]

/-- The exact normalized lower leading coefficient stays positive. -/
theorem lower_leading_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (A.lower x).coeff 2 := by
  let v := A.t * x / (1 - A.t)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg A.t_pos.le hx) (sub_nonneg.mpr A.t_lt_one.le)
  have h : A.lower x = C ((1 + v) ^ 2) * X ^ 2 - C (2 * (1 + v) * v) * X +
      C (v ^ 2) := by
    change (C (1 + v) * X - C v) ^ 2 = _
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [h]
  have he : (C ((1 + v) ^ 2) * X ^ 2 - C (2 * (1 + v) * v) * X + C (v ^ 2)).coeff 2 =
      (1 + v) ^ 2 := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [he]
  exact sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hv)

/-- The exterior-normalized residual costs move strictly in the
correct direction even when the smaller inverse position is zero. -/
theorem inverseLeading_lt {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    r / A.g₂ r < s / A.g₂ s := by
  have hr' := hrs.le.trans hs
  have hG := A.g₂_pos hr'
  have hS := A.g₂_pos hs
  have hdiff : A.g₂ s < A.g₂ r := by
    unfold g₂
    linarith only [mul_lt_mul_of_pos_right hrs A.gap₂_pos]
  exact (div_lt_div_of_pos_right hrs hG).trans_le
    (div_le_div_of_nonneg_left (hr.trans hrs.le) hS hdiff.le)

/-- At the true zero quadratic budget, decreasing the inverse
exterior parameter strictly increases the normalized linear budget
with the early amplitude held fixed. -/
theorem linearBudget_exterior_gain {r s x : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hs : s ≤ 1) (hx : 0 ≤ x) (hi : 0 < A.i₂ x)
    (hzero : A.quadraticBudget s x = 0) :
    A.linearBudget s x < A.linearBudget r x := by
  have hr₁ := hrs.le.trans hs
  have hs₀ := hr.trans hrs.le
  have hS := A.rootSum_strictMonoOn hr₁ hs hrs
  have hP := A.rootProd_sub hr₁ hs
  have hν := A.slope_lt_first.trans (A.t_lt_one.trans (A.rootSum_gt_one hs₀ hs))
  have hi₁ : A.i₁ x = (2 * A.rootSum s - 1 - A.t) * A.i₂ x := sub_eq_zero.mp hzero
  have hH := A.lower_leading_pos hx
  have hcost (u : ℝ) (hu : u ≤ 1) :
      (A.lower x).coeff 2 / (A.g₂ u / u) ^ 2 =
        (A.lower x).coeff 2 * (u / A.g₂ u) ^ 2 := by
    rcases eq_or_ne u 0 with rfl | hn
    · simp
    field_simp [hn, (A.g₂_pos hu).ne']
  unfold linearBudget
  rw [(A.width_high_readings hs x).2.2, (A.width_high_readings hr₁ x).2.2]
  unfold squarePriceLinearBudget
  rw [hcost s hs, hcost r hr₁]
  have hgain := mul_lt_mul_of_pos_left ((sq_lt_sq₀
    (div_nonneg hr (A.g₂_pos hr₁).le) (div_nonneg hs₀ (A.g₂_pos hs).le)).mpr
      (A.inverseLeading_lt hr hrs hs)) hH
  have hmain := mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hS)
    (show A.rootSum r - 3 * A.rootSum s + 2 * A.slope < 0 by linarith only [hS, hν])) hi
  have hP' : A.rootProd r = A.rootProd s + A.slope * (A.rootSum r - A.rootSum s) := by
    linarith only [hP]
  rw [hi₁, hP']
  linarith only [hgain, hmain]

/-- Interpolating the lower coefficients at the three actual
reference nodes leaves two positive price increments. -/
theorem linearBudget_amplitude_gain {r x y : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    A.linearBudget r x < A.linearBudget r y := by
  let B (i : Fin 3) := C (A.g₂ r / A.ratios i) * (X - C (A.conjugate r i)) *
    (C (1 / A.ratios i) * A.contact r + A.exterior r)
  have hB (i : Fin 3) : 0 < (B i).coeff 1 := by
    apply squareExterior_linear_basis_pos (div_pos (A.g₂_pos hr.2) (A.ratios_pos i))
      (A.conjugate_pos hr i)
    · have hP := zero_lt_one.trans A.P_gt_one
      simp [contact, exterior, coeff_add, coeff_sub, coeff_C_mul, coeff_one]
      exact add_pos (mul_pos (inv_pos.mpr (A.ratios_pos i)) (zero_lt_one.trans A.P_gt_one))
        zero_lt_one
    · have hS := A.rootSum_gt_one hr.1 hr.2
      have hg := A.g₂_pos hr.2
      have hn : A.g₁ r < 0 := by
        unfold rootSum at hS
        have h := (one_lt_div hg).mp hS
        linarith
      simp [contact, exterior, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_X_pow, coeff_one]
      exact (mul_neg_of_pos_of_neg (inv_pos.mpr (A.ratios_pos i)) hn).trans_le hr.1
  have hw (a : ℝ) : (A.width r a).coeff 1 =
      ∑ i : Fin 3, (A.lower a).eval (A.nodes i) / (nodeOmit A.nodes i).eval (A.nodes i) *
        (B i).coeff 1 := by
    unfold width
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc, coeff_C_mul, B]
  have e₀ : 0 < (nodeOmit A.nodes 0).eval (A.nodes 0) := by
    rw [eval_nodeOmit, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
    simp [nodes]
    exact A.t_pos
  have e₁ : (nodeOmit A.nodes 1).eval (A.nodes 1) < 0 := by
    rw [eval_nodeOmit, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
    simp [nodes]
    exact mul_neg_of_pos_of_neg A.t_pos (sub_neg.mpr A.t_lt_one)
  have hval₀ : (A.lower x).eval (A.nodes 0) < (A.lower y).eval (A.nodes 0) := by
    have he (a : ℝ) : (A.lower a).eval (A.nodes 0) = (A.t * a / (1 - A.t)) ^ 2 := by
      simp [lower, nodes]
    rw [he, he]
    apply (sq_lt_sq₀ (div_nonneg (mul_nonneg A.t_pos.le hx)
        (sub_nonneg.mpr A.t_lt_one.le)) (div_nonneg (mul_nonneg A.t_pos.le (hx.trans hxy.le))
        (sub_nonneg.mpr A.t_lt_one.le))).mpr
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy A.t_pos)
      (sub_pos.mpr A.t_lt_one)
  have hval₁ : (A.lower y).eval (A.nodes 1) < (A.lower x).eval (A.nodes 1) := by
    have he (a : ℝ) : (A.lower a).eval (A.nodes 1) = A.t ^ 2 * (1 - a) ^ 2 := by
      simp [lower, nodes, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      field_simp [(sub_pos.mpr A.t_lt_one).ne']
      ring
    rw [he, he]
    exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (sub_nonneg.mpr hy)
      (sub_nonneg.mpr (hxy.le.trans hy))).mpr (sub_lt_sub_left hxy 1)) (sq_pos_of_pos A.t_pos)
  have et (a : ℝ) : (A.lower a).eval (A.nodes 2) = 1 := by simp [lower, nodes]
  have h₀ := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hval₀ e₀) (hB 0)
  have h₁ := mul_lt_mul_of_pos_right (div_lt_div_of_neg_of_lt e₁ hval₁) (hB 1)
  unfold linearBudget
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos (A.g₂_pos hr.2))
  rw [hw, hw, Fin.sum_univ_three, Fin.sum_univ_three, et, et]
  linarith only [h₀, h₁]

end SquareExteriorPrices

end SPR.N7
