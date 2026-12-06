import SPR.N7.PhysicalSinglePole
import SPR.N7.PhysicalLayouts

/-!
# The half-distance and last-word alternatives for septic failure

Six actual single-end words yield a strict half-distance chart.
The remaining word in either endpoint profile retains its entire
width-minimal original first-loss witness.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- A failed stable septic box gives either a normalized
half-distance spectrum or an original certificate at one of the
two last single-end words. -/
theorem firstLoss_lastWord_or_singlePole (hf : ¬ RobustSPRStatement) :
    (∃ E : SinglePoleBaseline, E.u < 1 / 2) ∨
    ∃ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)), K.Stable ∧ ¬ K.HasSPR ∧
      (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
      ((physicalPhaseWordKind (numeratorPoly D.weak) = .origin ∧
          T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) ∨
       (physicalPhaseWordKind (numeratorPoly D.weak) = .infinity ∧
          T.phaseWord B = [1, 1, 2, 3, 4, 4, 5])) := by
  obtain ⟨K, D, T, B, hs, hfail, hmin, hint, hword⟩ := firstLoss_oneEnd_physicalLayouts hf
  cases hkind : physicalPhaseWordKind (numeratorPoly D.weak) with
  | interior => exact (hint hkind).elim
  | origin =>
    simp only [hkind, remainingPhysicalWords] at hword
    rcases (show T.phaseWord B ∈ originGrowthWords ∨ T.phaseWord B = [1, 2, 2, 3, 4, 5, 5] by
      simpa only [originGrowthWords, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
        using hword)
      with h | h
    · exact Or.inl (T.origin_growth_singlePole hs hfail D B hkind h)
    · exact Or.inr ⟨K, D, T, B, hs, hfail, hmin, Or.inl ⟨hkind, h⟩⟩
  | infinity =>
    simp only [hkind, remainingPhysicalWords] at hword
    rcases (show T.phaseWord B = [1, 1, 2, 3, 4, 4, 5] ∨ T.phaseWord B ∈ infinityGrowthWords by
      simpa only [infinityGrowthWords, List.mem_cons, List.not_mem_nil, or_false] using hword)
      with h | h
    · exact Or.inr ⟨K, D, T, B, hs, hfail, hmin, Or.inr ⟨hkind, h⟩⟩
    · exact Or.inl (T.infinity_growth_singlePole hs hfail D B hkind h)

end SPR.N7
