import SPR.N7.SinglePoleMidpointReadout
import SPR.N7.SinglePoleMidpointWidthChord
import SPR.N7.SinglePoleWidthMass

/-!
# The same midpoint ordinary width determines the late mass

The first derivative constraint is one affine late moment.
The lower residual at the last reference pole is a positive
multiple of the total mass, also when some widths vanish.
-/

namespace SPR.N7

open Finset

/-- The four endpoint-denominator weights sum with the same
ordinary coefficients to the late moment denominator. -/
theorem midpointWidth_mass_balance {L M v : ℝ} (w : Fin 4 → ℝ)
    (hs : ∑ j, w j = 1) :
    let D := 2 * (1 / L + 1 / M) - 1 - (w 1 + 2 * w 2 + 3 * w 3)
    let a := (L * M) ^ 2
    let C := 1 - a * w 3
    let B := a * (w 2 + (6 - 2 * (L + M)) * w 3)
    let f := midpointWidthDen L M
    let n := midpointWidthLateNum L M
    D * (1 - 1 / 2) * (1 - v) + C * (1 / 2 + v) + B - 2 = 0 ↔
      (1 - v) * (∑ j, w j * f j) = ∑ j, w j * n j := by
  simp only [Fin.sum_univ_four] at hs ⊢
  unfold midpointWidthDen midpointWidthLateNum
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  norm_num only [h0, h1, h2, h3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at *
  norm_num
  have he := congrArg (fun x : ℝ ↦ ((1 - v) * (1 / L + 1 / M - 3 / 2) - 1 / 2) * x) hs
  dsimp only at he
  simp only [sub_zero, one_mul, mul_one, div_eq_mul_inv] at *
  constructor <;> intro hbal <;> nlinarith only [hbal, he]

/-- Positivity of every denominator weight in the closed midpoint
root window, including when the first contact reaches one half. -/
theorem midpointWidthDen_pos {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hL₂ : L ≤ 1 / 2) (hM₂ : M < 1 / 2) (j : Fin 4) :
    0 < midpointWidthDen L M j := by
  have hL₂' := (le_div_iff₀ hL).mpr (show 2 * L ≤ 1 by linarith only [hL₂])
  have hM₂' := (lt_div_iff₀ hM).mpr (show 2 * M < 1 by linarith only [hM₂])
  have hj : (j.val : ℝ) < 4 := by exact_mod_cast j.isLt
  unfold midpointWidthDen
  split
  · linarith only [hL₂', hM₂', hj, sq_nonneg (L * M)]
  · linarith only [hL₂', hM₂', hj]

/-- The total ordinary width mass is positive throughout the
closed minimization interval. -/
theorem midpointWidth_total_pos {L M : ℝ} {w : Fin 4 → ℝ}
    (hL : 0 < L) (hM : 0 < M) (hL₂ : L ≤ 1 / 2) (hM₂ : M < 1 / 2)
    (hn : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    0 < ∑ j, w j * midpointWidthDen L M j := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    have hh : ∑ j, w j ≤ 0 := sum_nonpos fun j _ ↦ h j
    rw [hs] at hh
    norm_num at hh
  exact sum_pos' (fun j _ ↦ mul_nonneg (hn j) (midpointWidthDen_pos hL hM hL₂ hM₂ j).le)
    ⟨j, mem_univ _, mul_pos hj (midpointWidthDen_pos hL hM hL₂ hM₂ j)⟩

end SPR.N7
