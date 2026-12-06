import SPR.N7.SinglePoleMidpointMomentMass

/-!
# Positive late residual on the entire closed midpoint family

At the last reference pole the early residual is the total
ordinary width mass multiplied by the squared contact gap.
Its value stays positive even on the coefficient boundary.
-/

namespace SPR.N7

open Polynomial

/-- The two high coefficients and the moment identity show that
the actual early residual is positive at the late reference pole. -/
theorem midpoint_early_value_of_mass {l m v : ℝ} {I : ℝ[X]} (w : Fin 4 → ℝ)
    (hl : 1 / 2 ≤ l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hI : I.natDegree ≤ 2) (hs : ∑ j, w j = 1)
    (h₁ : I.eval 1 = (1 - v) / (2 * ((1 - l) * (1 - m)) ^ 2))
    (hi₁ : I.coeff 1 = w 2 + (2 * (l + m) - 1 / 2 - v) * w 3)
    (hi₂ : I.coeff 2 = w 3)
    (hmass : (1 - v) * (∑ j, w j * midpointWidthDen (1 - l) (1 - m) j) =
      ∑ j, w j * midpointWidthLateNum (1 - l) (1 - m) j) :
    I.eval v = (1 - v) ^ 2 / ((1 - l) * (1 - m)) ^ 2 *
      ∑ j, w j * midpointWidthDen (1 - l) (1 - m) j := by
  let L := 1 - l
  let M := 1 - m
  let a := (L * M) ^ 2
  let F := ∑ j, w j * midpointWidthDen L M j
  let n := ∑ j, w j * midpointWidthLateNum L M j
  have hL : 0 < L := sub_pos.mpr (hlm.trans (hmv.trans hv))
  have hM : 0 < M := sub_pos.mpr (hmv.trans hv)
  have ha : 0 < a := sq_pos_of_pos (mul_pos hL hM)
  have hQ (t : ℝ) := motionQuadratic_eval hI t
  have hx : I.eval v = I.eval 1 - (1 - v) * (I.coeff 1 + (1 + v) * I.coeff 2) := by
    rw [hQ v, hQ 1]
    ring
  have hn : n = 1 / 2 - a * (w 2 + (2 * (l + m) + 1 / 2) * w 3) := by
    unfold n midpointWidthLateNum
    simp only [Fin.sum_univ_four] at hs ⊢
    have h0 : (0 : Fin 4).val = 0 := rfl
    have h1 : (1 : Fin 4).val = 1 := rfl
    have h2 : (2 : Fin 4).val = 2 := rfl
    have h3 : (3 : Fin 4).val = 3 := rfl
    norm_num [h0, h1, h2, h3]
    unfold L M
    nlinarith only [hs]
  change (1 - v) * F = n at hmass
  change I.eval v = (1 - v) ^ 2 / a * F
  rw [hx, h₁, hi₁, hi₂, hn] at *
  change (1 - v) / (2 * a) -
    (1 - v) * (w 2 + (2 * (l + m) - 1 / 2 - v) * w 3 + (1 + v) * w 3) =
      (1 - v) ^ 2 / a * F
  field_simp [ha.ne']
  linear_combination -2 * (1 - v) * hmass

/-- On the closed midpoint interval the late residual is
strictly positive for every compatible unit ordinary width. -/
theorem midpoint_late_value_pos {l m v : ℝ} {I H U : ℝ[X]} (w : Fin 4 → ℝ)
    (hl : 1 / 2 ≤ l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hI : I.natDegree ≤ 2) (hs : ∑ j, w j = 1) (hn : ∀ j, 0 ≤ w j)
    (h₁ : I.eval 1 = (1 - v) / (2 * ((1 - l) * (1 - m)) ^ 2))
    (hi₁ : I.coeff 1 = w 2 + (2 * (l + m) - 1 / 2 - v) * w 3)
    (hi₂ : I.coeff 2 = w 3)
    (hmass : (1 - v) * (∑ j, w j * midpointWidthDen (1 - l) (1 - m) j) =
      ∑ j, w j * midpointWidthLateNum (1 - l) (1 - m) j)
    (hS : (1 - X) ^ 2 * H + singlePoleReference (1 / 2) v * U = singlePoleContactPair l m ^ 2 * I) :
    0 < H.eval v := by
  have hL := sub_pos.mpr (hlm.trans (hmv.trans hv))
  have hM := sub_pos.mpr (hmv.trans hv)
  have hL₂ : 1 - l ≤ 1 / 2 := by linarith only [hl]
  have hM₂ : 1 - m < 1 / 2 := by linarith only [hl, hlm]
  have hF := midpointWidth_total_pos hL hM hL₂ hM₂ hn hs
  have hip : 0 < I.eval v := by
    rw [midpoint_early_value_of_mass w hl hlm hmv hv hI hs h₁ hi₁ hi₂ hmass]
    exact mul_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (sq_pos_of_pos (mul_pos hL hM))) hF
  have hG : 0 < (v - l) * (v - m) :=
    mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv)
  have he := congrArg (eval v) hS
  simp only [singlePoleReference, singlePoleContactPair, eval_add, eval_mul, eval_sub,
    eval_pow, eval_one, eval_X, eval_C, sub_self, mul_zero, zero_mul, add_zero] at he
  have hp := mul_pos (sq_pos_of_pos hG) hip
  rw [← he] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end SPR.N7
