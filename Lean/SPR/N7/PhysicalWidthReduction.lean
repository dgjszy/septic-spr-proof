import SPR.N7.PhysicalSinglePoleReduction
import SPR.N7.MidpointConclusion
import SPR.N7.DirectLastEvenFace
import SPR.N7.DirectLastOddFace

/-!
# The remaining width faces of a hypothetical septic failure

The six shared layouts reach one of the two real-square widths.
The last direct layout retains the original same-box certificate
and the three ordinary width restrictions supplied by minimality.
The original zero-end layout is retained with its own certificate.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The real-square faces and the two actual last-word cases contain
every first-loss obstruction to arbitrary septic-box synthesis. -/
theorem firstLoss_remaining_width_faces (hf : ¬ RobustSPRStatement) :
    (∃ (Q : SinglePoleMotionExit) (x : ℝ), x ∈ Set.Ioo 0 1 ∧
      (∀ j, 0 ≤ (Q.squareWidth x).coeff j) ∧ 0 < (Q.squareWidth x).coeff 3 ∧
      ((Q.squareWidth x).coeff 0 = 0 ∨ (Q.squareWidth x).coeff 2 = 0) ∧
      singlePolePricePass Q.u Q.l Q.m Q.v (Q.squareLower x)) ∨
    ∃ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)), K.Stable ∧ ¬ K.HasSPR ∧
      (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
      ((physicalPhaseWordKind (numeratorPoly D.weak) = .origin ∧
          T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) ∨
       (physicalPhaseWordKind (numeratorPoly D.weak) = .infinity ∧
          T.phaseWord B = [1, 1, 2, 3, 4, 4, 5] ∧
          width K 3 = 0 ∧ (width K 0 = 0 ∨ width K 4 = 0))) := by
  rcases firstLoss_lastWord_or_singlePole hf with ⟨E, hu⟩ | ⟨K, D, T, B, hs, hf, hm, h⟩
  · exact Or.inl (E.real_square_width_face hu)
  refine Or.inr ⟨K, D, T, B, hs, hf, hm, ?_⟩
  rcases h with h | ⟨hk, hw⟩
  · exact Or.inl h
  exact Or.inr ⟨hk, hw, T.direct_last_odd_face hs hf D B hm hk hw,
    T.direct_last_even_face hs hf D B hm hk hw⟩

end SPR.N7
