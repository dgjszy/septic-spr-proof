import SPR.General.StableBoxes

/-!
# Closed ordinary boxes along a coefficient direction

All vectors use the original ascending nonleading coefficient indices.
The direction is nonnegative and may have arbitrary zero coordinates.
The Hurwitz radius is the supremum of the stable nonnegative radii.
-/
namespace SPR.General.RadiusBound

open Polynomial Set

noncomputable section

/-- Nonnegative nonzero half-width vectors at order `n`. -/
structure Direction (n : ℕ) where
  width : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ width j
  nonzero : ∃ j, 0 < width j

/-- The ordinary closed monic box at nonnegative radius `t`. -/
def box {n : ℕ} (c : ℝ[X]) (h : Direction n) (t : ℝ) (ht : 0 ≤ t) : Box n where
  lower j := c.coeff j - t * h.width j
  upper j := c.coeff j + t * h.width j
  ordered j := by linarith only [mul_nonneg ht (h.nonneg j)]

/-- Nonnegative radii for which every actual box member is strictly Hurwitz. -/
def stableRadii {n : ℕ} (c : ℝ[X]) (h : Direction n) : Set ℝ :=
  {t | ∃ ht : 0 ≤ t, (box c h t ht).Stable}

/-- The supremum of the strictly Hurwitz radii. -/
def hurwitzRadius {n : ℕ} (c : ℝ[X]) (h : Direction n) : ℝ :=
  sSup (stableRadii c h)

/-- The exact all-direction statement of the closed (100/749) bound. -/
def UniformSynthesis : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ c : ℝ[X], c.Monic → c.natDegree = n → IsHurwitz c →
    ∃ b : ℝ[X], b.Monic ∧ b.natDegree = n ∧ b.coeff 0 ≠ 0 ∧
      ∀ (h : Direction n) (t : ℝ) (ht : 0 ≤ t),
        t ≤ (100 / 749 : ℝ) * hurwitzRadius c h →
        ∀ a : ℝ[X], (box c h t ht).Contains a →
          ∀ w : ℝ, 0 < ratioRe a b w

end
end SPR.General.RadiusBound
