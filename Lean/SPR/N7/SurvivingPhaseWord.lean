import SPR.N7.PhysicalWalk
import SPR.N7.EndpointBudgets

/-!
# Necessary finite classification of an actual seven-degree failure

A minimal failed box supplies its physical comparison walk and the
actual endpoint budgets of all seven channels. The ordered search
therefore accepts its genuine contact word.
-/

namespace SPR.N7

open Polynomial SPR.General

noncomputable section

/-- The true phase word of a failed box survives the finite
comparison search. -/
theorem FiniteContactWitness.phaseWord_survives {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) :
    phaseWordSurvives (physicalPhaseWordKind (numeratorPoly D.weak))
      T.firstHeightPositive (T.phaseWord B) = true := by
  obtain ⟨es, hlen, hwalk⟩ := exists_physical_sampledWalk hs hf D T B
  exact hwalk.phaseWordSurvives hlen (physicalComparison_endpoint_budget hs hf D)

/-- The genuine physical phase word belongs to the kernel-checkable
finite list retained by the comparison sieve. -/
theorem FiniteContactWitness.phaseWord_mem_remaining {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) :
    T.phaseWord B ∈ remainingPhaseWords (physicalPhaseWordKind (numeratorPoly D.weak))
      T.firstHeightPositive := by
  apply mem_remainingPhaseWords_iff.mpr
  exact ⟨T.mem_candidatePhaseWords hs hf D B, T.phaseWord_survives hs hf D B⟩

/-- Failure of the original statement produces a minimum-width
stable failed box with a surviving actual contact word. -/
theorem firstLoss_survivingPhaseWord (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)), K.Stable ∧ ¬ K.HasSPR ∧
        (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
        T.phaseWord B ∈ remainingPhaseWords (physicalPhaseWordKind (numeratorPoly D.weak))
          T.firstHeightPositive := by
  obtain ⟨K, D, T, hs, hfail, hmin, _⟩ := firstLoss_finite_contacts hf
  obtain ⟨B⟩ := exists_referencePhase hs hfail D
  exact ⟨K, D, T, B, hs, hfail, hmin, T.phaseWord_mem_remaining hs hfail D B⟩

end

end SPR.N7
