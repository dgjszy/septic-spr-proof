import SPR.N7.SquareExteriorAmplitude

/-!
# The three genuine contact readings along the whole exterior path

The actual exterior-normalized contact quadratic is affine in
the inverse parameter. Each reference pole determines a second
positive root of the associated contact difference. This
does not require the contact quadratic itself to have real roots.
-/

namespace SPR.N7

open Polynomial Set

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- The exact normalized contact at a finite or infinite exterior. -/
noncomputable def contact (r : ℝ) : ℝ[X] :=
  C A.P + C (A.g₁ r) * X + C (A.g₂ r) * X ^ 2

/-- The remaining exterior linear term after its common rescaling. -/
noncomputable def exterior (_A : SquareExteriorPrices) (r : ℝ) : ℝ[X] := 1 - C r * X

/-- The three reference nodes in the normalized coordinate. -/
def nodes : Fin 3 → ℝ := ![0, A.t, 1]

/-- The retained contact ratios at those three nodes. -/
def ratios : Fin 3 → ℝ := ![A.P, A.Q, 1]

/-- The normalized early residual determined by its three values. -/
noncomputable def early (x : ℝ) : ℝ[X] :=
  C (A.earlyZero x) + C (A.i₁ x) * X + C (A.i₂ x) * X ^ 2

/-- The lower square with its original amplitude parameter. -/
noncomputable def lower (x : ℝ) : ℝ[X] :=
  let v := A.t * x / (1 - A.t)
  (C (1 + v) * X - C v) ^ 2

/-- The lower contact residual is an ordinary quadratic. -/
theorem lower_degree (x : ℝ) : (A.lower x).natDegree ≤ 2 := by
  dsimp only [lower]
  apply natDegree_pow_le.trans
  have h : (C (1 + A.t * x / (1 - A.t)) * X - C (A.t * x / (1 - A.t))).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  omega

/-- The three reference nodes are distinct throughout the motion. -/
theorem nodes_order : StrictMono A.nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [nodes] at hij ⊢
  · exact A.t_pos
  · exact A.t_lt_one

/-- The three genuine contact ratios retain strict positivity. -/
theorem ratios_pos (i : Fin 3) : 0 < A.ratios i := by
  fin_cases i
  · exact zero_lt_one.trans A.P_gt_one
  · exact A.Q_pos
  · exact zero_lt_one

/-- The true contact polynomial interpolates the same three ratios
without any requirement on its intermediate two real roots. -/
theorem contact_vals (r : ℝ) (i : Fin 3) :
    (A.contact r).eval (A.nodes i) = (A.exterior r).eval (A.nodes i) * A.ratios i := by
  have hK₀ : A.P + A.k₁ * A.t + A.k₂ * A.t ^ 2 = A.Q := by
    unfold k₁
    linear_combination -A.k₂_mul
  have hK₁ : A.P + A.k₁ + A.k₂ = 1 := by unfold k₁; ring
  have ha : A.gap₁ * A.t + A.gap₂ * A.t ^ 2 = A.t * A.Q := by
    unfold gap₁ gap₂
    linear_combination A.t * hK₀
  have hb : A.gap₁ + A.gap₂ = 1 := by unfold gap₁ gap₂ k₁; ring
  fin_cases i
  · simp [contact, exterior, nodes, ratios]
  · change (A.contact r).eval A.t = (A.exterior r).eval A.t * A.Q
    simp only [contact, exterior, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    unfold g₁ g₂
    linear_combination hK₀ - r * ha
  · change (A.contact r).eval 1 = (A.exterior r).eval 1 * 1
    simp only [contact, exterior, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow,
      one_pow, mul_one]
    unfold g₁ g₂
    linear_combination hK₁ - r * hb

/-- The exact early values after the two exterior factors are removed. -/
theorem early_matches_lower (x : ℝ) (i : Fin 3) :
    (A.early x).eval (A.nodes i) = (A.lower x).eval (A.nodes i) / (A.ratios i) ^ 2 := by
  have ht₁ := sub_pos.mpr A.t_lt_one
  have hP := zero_lt_one.trans A.P_gt_one
  have hi₂ : A.i₂ x * (A.t * (1 - A.t)) =
      A.t + (1 - A.t) * A.earlyZero x - A.earlyFirst x :=
    div_mul_cancel₀ _ (mul_pos A.t_pos ht₁).ne'
  fin_cases i
  · change (A.early x).eval 0 = (A.lower x).eval 0 / A.P ^ 2
    simp [early, lower, earlyZero]
    field_simp [ht₁.ne', hP.ne'] <;> ring
  · change (A.early x).eval A.t = (A.lower x).eval A.t / A.Q ^ 2
    simp only [early, lower, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    have h : A.earlyZero x + A.i₁ x * A.t + A.i₂ x * A.t ^ 2 = A.earlyFirst x := by
      unfold i₁
      linear_combination -hi₂
    rw [h]
    unfold earlyFirst
    field_simp [A.Q_pos.ne', ht₁.ne'] <;> ring
  · change (A.early x).eval 1 = (A.lower x).eval 1 / (1 : ℝ) ^ 2
    simp [early, lower, i₁] <;> ring

/-- The second root of the contact difference in each reference
fiber, described by its exact linear coefficient. -/
noncomputable def conjugate (r : ℝ) (i : Fin 3) : ℝ :=
  -(A.g₁ r + r * A.ratios i) / A.g₂ r - A.nodes i

/-- The two exact linear factors of each difference. -/
theorem contact_factor {r : ℝ} (hr : r ≤ 1) (i : Fin 3) :
    C (1 / A.ratios i) * A.contact r - A.exterior r =
      (X - C (A.nodes i)) * C (A.g₂ r / A.ratios i) * (X - C (A.conjugate r i)) := by
  apply Polynomial.funext
  intro x
  have he : A.P + A.g₁ r * A.nodes i + A.g₂ r * (A.nodes i) ^ 2 =
      (1 - r * A.nodes i) * A.ratios i := by
    simpa only [contact, exterior, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, eval_one]
      using A.contact_vals r i
  simp only [contact, exterior, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  unfold conjugate
  field_simp [(A.ratios_pos i).ne', (A.g₂_pos hr).ne']
  linear_combination he

/-- The second contact root is positive in all three genuine
price fibers over the entire exterior motion interval. -/
theorem conjugate_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    0 < A.conjugate r i := by
  have hG := A.g₂_pos hr.2
  have hC (i : Fin 3) :
      A.g₂ r * A.conjugate r i * A.nodes i = A.P - A.ratios i := by
    have he := congrArg (eval 0) (A.contact_factor hr.2 i)
    simp only [contact, exterior, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub,
      eval_one, mul_zero, zero_mul, zero_add, add_zero, zero_sub, zero_pow (by decide : 2 ≠ 0)] at he
    field_simp [(A.ratios_pos i).ne'] at he
    linear_combination -he
  fin_cases i
  · have he : (A.contact r).eval 1 = (A.exterior r).eval 1 * 1 := A.contact_vals r 2
    simp only [contact, exterior, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow,
      eval_sub, one_pow, mul_one] at he
    have h : 0 < -(A.g₁ r + r * A.P) := by
      have hP := mul_nonneg (sub_nonneg.mpr hr.2) (sub_pos.mpr A.P_gt_one).le
      nlinarith only [he, hP, hG]
    change 0 < -(A.g₁ r + r * A.P) / A.g₂ r - 0
    rw [sub_zero]
    exact div_pos h hG
  · have he := hC 1
    change A.g₂ r * A.conjugate r 1 * A.t = A.P - A.Q at he
    have h := sub_pos.mpr (A.Q_lt_one.trans A.P_gt_one)
    rw [← he] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h A.t_pos.le) hG.le
  · have he := hC 2
    change A.g₂ r * A.conjugate r 2 * 1 = A.P - 1 at he
    have h := sub_pos.mpr A.P_gt_one
    rw [← he, mul_one] at h
    exact pos_of_mul_pos_right h hG.le

end SquareExteriorPrices

end SPR.N7
