import Mathlib.Tactic

/-!
# Finite comparison of the linear-width budget

With the quadratic width zero at the initial point, the
linear-width budget increases when the exterior contact moves
and the real-root amplitude is held fixed. The comparison is
a finite difference, so it does not require differentiating
the later implicit choice of amplitude.
-/

namespace SPR.N7

/-- The normalized ordinary linear-width coefficient on the
real-square branch. -/
noncomputable def squarePriceLinearBudget (t S P i₀ i₁ i₂ H g : ℝ) : ℝ :=
  i₀ + (1 + t - 2 * S) * i₁ + ((S - 1 - t) ^ 2 + 2 * P - t) * i₂ - H / g ^ 2

/-- The fixed-amplitude linear budget increases between two
exterior parameters when the starting quadratic width is zero. -/
theorem squarePrice_linear_budget_gain
    {t S₀ S₁ P₀ P₁ i₀ i₁ i₂ H g₀ g₁ ν : ℝ}
    (hS : S₁ < S₀) (hν : ν < S₀) (hP : P₁ - P₀ = ν * (S₁ - S₀))
    (hi₁ : i₁ = (2 * S₀ - 1 - t) * i₂) (hi₂ : 0 < i₂)
    (hH : 0 < H) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    squarePriceLinearBudget t S₀ P₀ i₀ i₁ i₂ H g₀ <
      squarePriceLinearBudget t S₁ P₁ i₀ i₁ i₂ H g₁ := by
  have hP' : P₁ = P₀ + ν * (S₁ - S₀) := by linarith only [hP]
  have hdiff :
      squarePriceLinearBudget t S₁ P₁ i₀ i₁ i₂ H g₁ -
        squarePriceLinearBudget t S₀ P₀ i₀ i₁ i₂ H g₀ =
      (S₁ - S₀) * (S₁ - 3 * S₀ + 2 * ν) * i₂ + (H / g₀ ^ 2 - H / g₁ ^ 2) := by
    rw [hi₁, hP']
    unfold squarePriceLinearBudget
    ring
  have hs : S₁ - 3 * S₀ + 2 * ν < 0 := by linarith only [hS, hν]
  have hsquare := (sq_lt_sq₀ hg₀.le (hg₀.trans hg).le).mpr hg
  have hcost := div_lt_div_of_pos_left hH (sq_pos_of_pos hg₀) hsquare
  apply sub_pos.mp
  rw [hdiff]
  exact add_pos
    (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hS) hs) hi₂) (sub_pos.mpr hcost)

/-- Both normalized contact coefficients have exact differences
over the same positive product of leading terms. -/
theorem squarePrice_contact_motion {a b k₁ k₂ P E₀ E₁ : ℝ}
    (h₀ : E₀ * k₂ - b ≠ 0) (h₁ : E₁ * k₂ - b ≠ 0)
    (hD : a * k₂ - k₁ * b ≠ 0) :
    let S (E : ℝ) := -(E * k₁ - a) / (E * k₂ - b)
    let Q (E : ℝ) := E * P / (E * k₂ - b)
    S E₁ - S E₀ = -(E₁ - E₀) * (a * k₂ - k₁ * b) /
        ((E₁ * k₂ - b) * (E₀ * k₂ - b)) ∧
      Q E₁ - Q E₀ = P * b / (a * k₂ - k₁ * b) * (S E₁ - S E₀) := by
  dsimp only
  have h₀' : k₂ * E₀ - b ≠ 0 := by simpa only [mul_comm k₂] using h₀
  have h₁' : k₂ * E₁ - b ≠ 0 := by simpa only [mul_comm k₂] using h₁
  have hD' : k₂ * a - b * k₁ ≠ 0 := by simpa only [mul_comm k₂, mul_comm b] using hD
  constructor
  · field_simp [h₀, h₁, h₀', h₁'] <;> ring
  · field_simp [h₀, h₁, hD, h₀', h₁', hD'] <;> ring

end SPR.N7
