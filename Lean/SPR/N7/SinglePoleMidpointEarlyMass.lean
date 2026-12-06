import SPR.N7.SinglePoleMidpointLateMass

/-!
# The early readings in the same width mass coordinates

At fixed geometry the same late moment occurs in every early
residual. The second term contains the appropriate early
numerator basis, which the midpoint transport increases.
-/

namespace SPR.N7

open Polynomial Finset

/-- The ordinary coefficients and the normalization give the
exact early residual in the width moment coordinates. -/
theorem midpoint_early_mass_reading {l m v p : ℝ} {I : ℝ[X]} (w : Fin 4 → ℝ)
    (ha : (1 - l) * (1 - m) ≠ 0) (hs : ∑ j, w j = 1) (hI : I.natDegree ≤ 2)
    (h₁ : I.eval 1 = (1 - v) / (2 * ((1 - l) * (1 - m)) ^ 2))
    (hi₁ : I.coeff 1 = w 2 + (2 * (l + m) - 1 / 2 - v) * w 3)
    (hi₂ : I.coeff 2 = w 3) :
    let L := 1 - l
    let M := 1 - m
    let a := (L * M) ^ 2
    a * I.eval p =
      (1 - p) * (∑ j, w j * midpointWidthLateNum L M j) -
        (v - p) * (∑ j, w j * midpointWidthEarlyNum L M (1 - p) j) := by
  let L := 1 - l
  let M := 1 - m
  let a := (L * M) ^ 2
  have hp : I.eval p = I.eval 1 - (1 - p) * (I.coeff 1 + (1 + p) * I.coeff 2) := by
    rw [motionQuadratic_eval hI p, motionQuadratic_eval hI 1]
    ring
  change a * I.eval p =
    (1 - p) * (∑ j, w j * midpointWidthLateNum L M j) -
      (v - p) * (∑ j, w j * midpointWidthEarlyNum L M (1 - p) j)
  rw [hp, h₁, hi₁, hi₂]
  simp only [Fin.sum_univ_four] at hs ⊢
  unfold midpointWidthLateNum midpointWidthEarlyNum
  have h0 : (0 : Fin 4).val = 0 := rfl
  have h1 : (1 : Fin 4).val = 1 := rfl
  have h2 : (2 : Fin 4).val = 2 := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  norm_num [h0, h1, h2, h3]
  unfold a L M
  have hs' := congrArg (fun t : ℝ ↦ ((1 - v) / 2) * t) hs
  dsimp only at hs'
  have hpoly : ((1 - l) * (1 - m)) ^ 2 * ((1 - v) / (2 * ((1 - l) * (1 - m)) ^ 2)) =
      (1 - v) / 2 := by
    have hL : 1 - l ≠ 0 := fun h ↦ ha (by rw [h, zero_mul])
    have hM : 1 - m ≠ 0 := fun h ↦ ha (by rw [h, mul_zero])
    field_simp [hL, hM]
  nlinarith only [hpoly, hs']

end SPR.N7
