import SPR.N7.DirectFiveNonpositiveRoots
import SPR.N7.DirectFivePositiveDoubleRoot

/-!
# Reduction to a positive-definite quadratic terminal residual

The original five contacts and both strict costs survive on the
reduced face. The two real-root alternatives are impossible there.
-/

namespace SPR.N7.DirectFiveSpectra

open Polynomial SPR.General

/-- The original direct five-row configuration reaches a zero-shift
face with the same strict prices and a positive-definite residual. -/
theorem physical_definite_terminal {K : Box 7} {P : ℝ[X]} (E : DirectFiveSpectra K P)
    (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let F := E.physicalGeometry hs hf
    ∃ T : F.Terminal E.physicalHeadLevel (E.nodes 4), T.shift = 0 ∧
      ∃ Z : F.ReducedChart T.w, ∃ z ε : ℝ, 0 < ε ∧ Z.H = (X - C z) ^ 2 + C (ε ^ 2) := by
  dsimp only
  obtain ⟨T, hβ, hc, hh⟩ := E.physical_zero_shift_terminal hs hf
  have hp := (E.physicalHeadLevel_start hs hf).1
  obtain ⟨Z⟩ := T.reduced_chart hp (oddWidth_degree K) hβ hc hh
  rcases half_axis_monic_quadratic_cases Z.residual_monic Z.residual_degree Z.residual_nonneg with
    h | ⟨x, hx, hxH⟩ | ⟨d, e, he, hed, hde⟩
  · exact ⟨T, hβ, Z, h⟩
  · exact (Z.positive_double_root_impossible hx hxH).elim
  · exact (Z.nonpositive_roots_impossible he hed hde).elim

end SPR.N7.DirectFiveSpectra
