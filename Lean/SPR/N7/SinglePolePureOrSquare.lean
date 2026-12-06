import SPR.N7.SinglePoleMidpointSynthesis

/-!
# The final midpoint or real-square alternatives

A strict half-distance chart first reaches the original terminal
quadratic. Definite terminal spectra then minimize the contact
ratio and transport the same ordinary width to the cubic power.
-/

namespace SPR.N7

open Polynomial Set

/-- The strict half-distance chart gives a pure cubic midpoint
or a nonnegative real square with its root before the first pole. -/
theorem SinglePoleBaseline.pure_midpoint_or_square (E : SinglePoleBaseline)
    (hu : E.u < 1 / 2) :
    (∃ Q : SinglePoleMotionExit, Q.u = 1 / 2 ∧ Q.U = X ^ 3 ∧
      0 < Q.H.coeff 2 ∧ Q.H.coeff 1 ^ 2 < 4 * Q.H.coeff 2 * Q.H.coeff 0) ∨
    (∃ (Q : SinglePoleMotionExit) (r : ℝ), r ∈ Ioo 0 Q.u ∧
      0 < Q.H.coeff 2 ∧ ∀ t, Q.H.eval t = Q.H.coeff 2 * (t - r) ^ 2) := by
  obtain ⟨Q⟩ := E.motion_exit hu
  rcases Q.terminal_cases with ⟨hhalf, h₂, hdisc⟩ | ⟨r, hr, h₂, hform⟩
  · obtain ⟨F, hF⟩ := Q.exists_midpoint_fiber hhalf h₂ hdisc
    exact F.pure_or_square hF
  · exact Or.inr ⟨Q, r, hr, h₂, hform⟩

end SPR.N7
