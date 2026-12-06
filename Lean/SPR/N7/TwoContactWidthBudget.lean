import Mathlib.Tactic

/-!
# The dimensionless two-contact budget

The factors governing the ratio of the saturated spectrum at two
contacts can be compared by two explicit transfers of nonnegative
mass. Splitting the remaining mass gives the product inequality
needed for the strict early width budget.
-/

namespace SPR.N7

private theorem one_sub_sum_le_product (xs : List ℝ) (hn : ∀ x ∈ xs, 0 ≤ x)
    (hbound : xs.sum ≤ 1) : 1 - xs.sum ≤ (xs.map (fun x ↦ 1 - x)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hn a List.mem_cons_self
    have hn' (x : ℝ) (hx : x ∈ xs) := hn x (List.mem_cons_of_mem _ hx)
    have hsum : 0 ≤ xs.sum := List.sum_nonneg hn'
    simp only [List.sum_cons] at hbound
    have hxs : xs.sum ≤ 1 := by linarith only [ha, hbound]
    have ha₁ : 0 ≤ 1 - a := by linarith only [hsum, hbound]
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 - (a + xs.sum) ≤ (1 - a) * (1 - xs.sum) := by
        nlinarith only [mul_nonneg ha hsum]
      _ ≤ (1 - a) * (xs.map (fun x ↦ 1 - x)).prod :=
        mul_le_mul_of_nonneg_left (ih hn' hxs) ha₁

private theorem transfer_factor {a b d : ℝ} (h : b ≤ a) (hd : 0 ≤ d) :
    (1 - (a + d)) * (1 - b) ≤ (1 - a) * (1 - (b + d)) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hd]

/-- The three reference-pole factors are dominated by the seven
factors using the two real zeros, the last zero, and the two fees. -/
theorem two_contact_budget_product {x₁ x₂ x₃ y₁ y₂ y₃ δ l : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₁' : x₁ < 1)
    (hx₂y : x₂ ≤ y₂) (hx₃y : x₃ ≤ y₂) (hy₁₂ : y₂ ≤ y₁)
    (hy₃ : 0 ≤ y₃) (hδ : 0 ≤ δ) (hl : 0 ≤ l)
    (hsum : x₁ + x₂ + x₃ = 2 * (y₁ + y₂ + y₃) + δ + l) :
    (1 - x₁) * (1 - x₂) * (1 - x₃) ≤
      (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂) * (1 - y₃) ^ 2 * (1 - δ) * (1 - l) := by
  let d₂ := y₁ - x₂
  let d₃ := y₂ - x₃
  let a := y₁ + y₂ + y₃ + y₃ + δ + l
  have hy₂ : 0 ≤ y₂ := hx₂.trans hx₂y
  have hy₁ : 0 ≤ y₁ := hy₂.trans hy₁₂
  have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr (hx₂y.trans hy₁₂)
  have hd₃ : 0 ≤ d₃ := sub_nonneg.mpr hx₃y
  have hx : x₁ = a + d₃ + d₂ := by
    dsimp [a, d₂, d₃]
    linarith only [hsum]
  have ha' : a < 1 := by linarith only [hx, hx₁', hd₂, hd₃]
  have hx₂' : x₂ ≤ a + d₃ := by
    dsimp [a]
    linarith only [hx₂y, hy₁, hy₃, hδ, hl, hd₃]
  have hx₃' : x₃ ≤ a := by
    dsimp [a]
    linarith only [hx₃y, hy₁, hy₃, hδ, hl]
  have h₁ : 0 ≤ 1 - y₁ := by
    dsimp [a] at ha'
    linarith only [ha', hy₂, hy₃, hδ, hl]
  have h₂ : 0 ≤ 1 - y₂ := by
    dsimp [a] at ha'
    linarith only [ha', hy₁, hy₃, hδ, hl]
  have hb₃ : 0 ≤ 1 - x₃ := by linarith only [h₂, hx₃y]
  have haBound : 1 - a ≤ (1 - (y₁ + y₂)) * (1 - y₃) ^ 2 * (1 - δ) * (1 - l) := by
    have h := one_sub_sum_le_product [y₁ + y₂, y₃, y₃, δ, l] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl | rfl)
      · exact add_nonneg hy₁ hy₂
      · exact hy₃
      · exact hy₃
      · exact hδ
      · exact hl) (by simpa [a, add_assoc] using ha'.le)
    calc
      1 - a ≤ _ := by simpa only [a, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h
      _ = _ := by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hx₂eq : x₂ + d₂ = y₁ := by dsimp [d₂]; ring
  have hx₃eq : x₃ + d₃ = y₂ := by dsimp [d₃]; ring
  have hstep₂ := transfer_factor hx₂' hd₂
  have hstep₃ := transfer_factor hx₃' hd₃
  rw [← hx, hx₂eq] at hstep₂
  rw [hx₃eq] at hstep₃
  calc
    _ ≤ ((1 - (a + d₃)) * (1 - y₁)) * (1 - x₃) := mul_le_mul_of_nonneg_right hstep₂ hb₃
    _ = ((1 - (a + d₃)) * (1 - x₃)) * (1 - y₁) := by ring
    _ ≤ ((1 - a) * (1 - y₂)) * (1 - y₁) := mul_le_mul_of_nonneg_right hstep₃ h₁
    _ ≤ ((1 - (y₁ + y₂)) * (1 - y₃) ^ 2 * (1 - δ) * (1 - l)) * (1 - y₂) * (1 - y₁) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haBound h₂) h₁
    _ = _ := by ring

/-- With a strictly positive origin fee, the ratio of the four
unadjusted factors strictly exceeds the linear Hermite datum. -/
theorem two_contact_budget_ratio {x₁ x₂ x₃ y₁ y₂ y₃ δ l d e : ℝ}
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₁' : x₁ < 1)
    (hx₂y : x₂ ≤ y₂) (hx₃y : x₃ ≤ y₂) (hy₁₂ : y₂ ≤ y₁)
    (hy₃ : 0 ≤ y₃) (hδ : 0 < δ) (hl : 0 ≤ l) (he : 0 ≤ e) (hfee : d = e + δ)
    (hsum : x₁ + x₂ + x₃ = 2 * (y₁ + y₂ + y₃) + δ + l) :
    1 + l < (1 + e) / (1 + d) *
      (((1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂) * (1 - y₃) ^ 2) /
        ((1 - x₁) * (1 - x₂) * (1 - x₃))) := by
  let p := (1 - x₁) * (1 - x₂) * (1 - x₃)
  let q := (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂) * (1 - y₃) ^ 2
  have hy₂ : 0 ≤ y₂ := hx₂.trans hx₂y
  have hy₁ : 0 ≤ y₁ := hy₂.trans hy₁₂
  have hy : y₁ + y₂ + δ + l < 1 := by linarith only [hsum, hx₂y, hx₃y, hy₃, hy₁₂, hx₁']
  have hδ' : 0 < 1 - δ := by linarith only [hy, hy₁, hy₂, hl]
  have hl' : 0 < 1 - l := by linarith only [hy, hy₁, hy₂, hδ]
  have hx₂' : 0 < 1 - x₂ := by linarith only [hy, hx₂y, hy₁, hδ, hl]
  have hx₃' : 0 < 1 - x₃ := by linarith only [hy, hx₃y, hy₁, hδ, hl]
  have hp : 0 < p := mul_pos (mul_pos (sub_pos.mpr hx₁') hx₂') hx₃'
  have hbudget : p ≤ q * ((1 - δ) * (1 - l)) := by
    unfold p q
    rw [← mul_assoc]
    exact two_contact_budget_product hx₂ hx₃ hx₁' hx₂y hx₃y hy₁₂ hy₃ hδ.le hl hsum
  have hfrac : 1 / ((1 - δ) * (1 - l)) ≤ q / p := by
    exact (div_le_div_iff₀ (mul_pos hδ' hl') hp).mpr (by simpa only [one_mul] using hbudget)
  have hd : 0 < d := by linarith only [he, hδ, hfee]
  have hd₁ : 0 < 1 + d := by linarith only [hd]
  have he₁ : 0 < 1 + e := by linarith only [he]
  have hleft : 1 + l ≤ 1 / (1 - l) := by
    apply (le_div_iff₀ hl').mpr
    nlinarith only [sq_nonneg l]
  have hstrict : 1 / (1 - l) < (1 + e) / (1 + d) * (1 / ((1 - δ) * (1 - l))) := by
    have hprod : (1 + d) * (1 - δ) < 1 + e := by
      nlinarith only [hfee, mul_pos hd hδ]
    have hmul := mul_lt_mul_of_pos_right hprod hl'
    have hden : 0 < (1 + d) * ((1 - δ) * (1 - l)) := mul_pos hd₁ (mul_pos hδ' hl')
    rw [div_mul_div_comm, mul_one]
    exact (div_lt_div_iff₀ hl' hden).mpr (by
      simpa only [one_mul, mul_assoc] using hmul)
  exact hleft.trans_lt (hstrict.trans_le (mul_le_mul_of_nonneg_left hfrac (div_pos he₁ hd₁).le))

end SPR.N7
