import SPR.N7.SinglePoleMidpointMomentMass

/-!
# The fixed geometry preserves one normalized mass balance

The compact polynomial constraint and the finite affine
width moment express the same two jets at the surviving
contact.
-/

namespace SPR.N7

open Finset

/-- At fixed contact roots, the compact compatibility equation
is exactly the width mass moment. -/
theorem MidpointMotionContext.compatibility_iff_mass (P : MidpointMotionContext)
    {z l m : ℝ} {w : Fin 4 → ℝ} (hl : 0 < l) (hlm : l < m) (hm : m < 1)
    (hg : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : w ∈ stdSimplex ℝ (Fin 4)) :
    P.compatibility z w = 0 ↔
      (1 - P.v) * (∑ j, w j * midpointWidthDen (1 - l) (1 - m) j) =
        ∑ j, w j * midpointWidthLateNum (1 - l) (1 - m) j := by
  let B : SinglePoleMotionParameters :=
    ⟨l, m, hl, hlm, hm, w 0, w 1, w 2, w 3, hw.1 0, hw.1 1, hw.1 2, hw.1 3,
      Fin.sum_univ_four w ▸ hw.2⟩
  have h := P.balance_iff_compatibility hl hlm hm hg hw
  change P.compatibility z w = 0 ↔ B.balance (1 / 2) P.v = 0 at h
  have hmass := midpointWidth_mass_balance w hw.2 (L := 1 - l) (M := 1 - m) (v := P.v)
  dsimp only at hmass
  rw [h, ← hmass]
  unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.B
    SinglePoleMotionParameters.C SinglePoleMotionParameters.D
  dsimp [B, SinglePoleMotionParameters.A]
  constructor <;> intro hEq <;> linear_combination hEq

/-- Dividing all width coordinates by the same positive total
divides any fixed linear monomial mass by that total. -/
theorem midpointWidth_sum_div (w p : Fin 4 → ℝ) (s : ℝ) :
    (∑ j, (w j / s) * p j) = (∑ j, w j * p j) / s := by
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  exact div_mul_eq_mul_div _ _ _

end SPR.N7
