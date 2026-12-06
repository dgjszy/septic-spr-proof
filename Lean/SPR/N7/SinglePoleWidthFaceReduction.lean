import SPR.N7.SinglePolePureOrSquare
import SPR.N7.SinglePoleSquareSynthesis

/-!
# The pure-cubic midpoint and the two real-square width faces

The same strict half-distance hypothesis reaches either the
positive definite pure midpoint or a square with a vanishing
constant or quadratic ordinary width. The square keeps a
strict price and a positive ordinary cubic coefficient.
-/

namespace SPR.N7

open Polynomial Set

/-- Every half-distance chart has a pure-cubic midpoint or
a strict real-square chart on one of its two ordinary width faces. -/
theorem SinglePoleBaseline.pure_midpoint_or_width_face (E : SinglePoleBaseline)
    (hu : E.u < 1 / 2) :
    (∃ Q : SinglePoleMotionExit, Q.u = 1 / 2 ∧ Q.U = X ^ 3 ∧
      0 < Q.H.coeff 2 ∧ Q.H.coeff 1 ^ 2 < 4 * Q.H.coeff 2 * Q.H.coeff 0) ∨
    (∃ (Q : SinglePoleMotionExit) (x : ℝ), x ∈ Ioo 0 1 ∧
      (∀ j, 0 ≤ (Q.squareWidth x).coeff j) ∧ 0 < (Q.squareWidth x).coeff 3 ∧
      ((Q.squareWidth x).coeff 0 = 0 ∨ (Q.squareWidth x).coeff 2 = 0) ∧
      singlePolePricePass Q.u Q.l Q.m Q.v (Q.squareLower x)) := by
  rcases E.pure_midpoint_or_square hu with hmid | ⟨Q, r, hr, h₂, hform⟩
  · exact Or.inl hmid
  · obtain ⟨x, hx, hW, h₃, hface, hprice⟩ := Q.square_width_face hr h₂ hform
    exact Or.inr ⟨Q, x, hx, hW, h₃, hface, hprice⟩

end SPR.N7
