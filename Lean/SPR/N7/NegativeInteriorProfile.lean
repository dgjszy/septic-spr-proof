import SPR.N7.BalancedWordExclusion
import SPR.N7.ProjectiveWordExclusion
import SPR.N7.ReciprocalBalancedWord
import SPR.N7.ReciprocalTwoExchangeWord
import SPR.N7.SurvivingPhaseWord

/-!
# Interior contact certificates with negative first height

All four members of the initial finite family have geometric exclusions.
Consequently this profile can be ruled out using the initial catalogue alone.
-/

namespace SPR.N7

open SPR.General

private theorem interior_negative_candidates : candidatePhaseWords .interior false =
    [[1, 1, 2, 2, 3, 3, 4, 4], [1, 1, 2, 2, 3, 3, 4, 5],
      [1, 2, 3, 3, 4, 4, 5, 5], [2, 2, 3, 3, 4, 4, 5, 5]] := by
  decide +kernel

/-- An interior contact certificate of a failed stable septic box has positive
first height. The four possible negative-first words are excluded individually. -/
theorem FiniteContactWitness.firstHeightPositive_of_interior {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior) :
    T.firstHeightPositive = true := by
  cases hfirst : T.firstHeightPositive
  · exfalso
    have hm : T.phaseWord B ∈ candidatePhaseWords
        (physicalPhaseWordKind (numeratorPoly D.weak)) T.firstHeightPositive :=
      T.mem_candidatePhaseWords hs hf D B
    rw [hk, hfirst, interior_negative_candidates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h
    · exact balanced_word_impossible hs hf D T B hk hfirst h
    · exact projective_word_impossible hs hf D T B hk hfirst h
    · exact reciprocal_projective_word_impossible hs hf D T B hk hfirst h
    · exact reciprocal_balanced_word_impossible hs hf D T B hk hfirst h
  · rfl

end SPR.N7
