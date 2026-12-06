import SPR.N7.PhaseWordCatalogue
import SPR.N7.SurvivingPhaseWord
import SPR.N7.EightTailWordExclusion
import SPR.N7.TwoExchangeWordExclusion
import SPR.N7.ReciprocalTwoExchangeWord
import SPR.N7.NegativeInteriorProfile
import SPR.N7.DirectFiveWordExclusion
import SPR.N7.InfinityBalancedWord
import SPR.N7.OriginBalancedWord

/-!
# Remaining layouts of a physical septic first-loss certificate

The exact finite catalogue gives necessary words for each endpoint
profile. The verified corner contradictions exclude every interior word.
 Four words remain for each one-end profile.
-/

namespace SPR.N7

open SPR.General

-- Use the checked catalogue equalities without reducing the comparison search.
attribute [local irreducible] remainingPhaseWords

/-- Necessary words after the finite sieve and the verified physical exclusions. -/
def remainingPhysicalWords : PhaseWordKind → List (List ℕ)
  | .interior => []
  | .origin =>
    [[1, 2, 2, 3, 3, 4, 4], [1, 2, 2, 3, 3, 4, 5],
     [1, 2, 2, 3, 3, 5, 5], [1, 2, 2, 3, 4, 5, 5]]
  | .infinity =>
    [[1, 1, 2, 3, 4, 4, 5], [1, 1, 3, 3, 4, 4, 5],
     [1, 2, 3, 3, 4, 4, 5], [2, 2, 3, 3, 4, 4, 5]]

/-- A physical contact word of a failed stable box belongs to the
corresponding list of layouts left by the verified exclusions. -/
theorem FiniteContactWitness.phaseWord_mem_physicalLayouts {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak)) :
    T.phaseWord B ∈ remainingPhysicalWords (physicalPhaseWordKind (numeratorPoly D.weak)) := by
  cases hk : physicalPhaseWordKind (numeratorPoly D.weak) with
  | interior =>
    have hm := T.phaseWord_mem_remaining hs hf D B
    have hfirst := T.firstHeightPositive_of_interior hs hf D B hk
    rw [hk, hfirst, remainingPhaseWords_interior_positive] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h
    · exact (twoExchange_word_impossible hs hf D T B hk hfirst (Or.inl h)).elim
    · exact (twoExchange_word_impossible hs hf D T B hk hfirst (Or.inr h)).elim
    · exact (eightTail_word_impossible hs hf D T B hk hfirst h).elim
    · exact (directFive_word_impossible hs hf D T B hk h).elim
    · exact (reciprocal_twoExchange_word_impossible hs hf D T B hk hfirst (Or.inl h)).elim
    · exact (reciprocal_twoExchange_word_impossible hs hf D T B hk hfirst (Or.inr h)).elim
  | origin =>
    have hm := T.phaseWord_mem_remaining hs hf D B
    have hfirst : T.firstHeightPositive = true :=
      decide_eq_true ((T.first_height_at_endpoint hs hf D B).1 hk)
    rw [hk, hfirst, remainingPhaseWords_origin] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]
    · exact (origin_balanced_word_impossible hs hf D T B hk h).elim
  | infinity =>
    have hm := T.phaseWord_mem_remaining hs hf D B
    have hfirst : T.firstHeightPositive = false :=
      decide_eq_false (not_lt_of_ge ((T.first_height_at_endpoint hs hf D B).2 hk).le)
    rw [hk, hfirst, remainingPhaseWords_infinity] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h
    · exact (infinity_balanced_word_impossible hs hf D T B hk h).elim
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]
    · simp only [remainingPhysicalWords, h, List.mem_cons, eq_self, true_or, or_true]

/-- Failure of septic synthesis yields an actual first-loss certificate
in a minimum-width stable box, with one of the remaining layouts. -/
theorem firstLoss_physicalLayouts (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)), K.Stable ∧ ¬ K.HasSPR ∧
        (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
        T.phaseWord B ∈ remainingPhysicalWords (physicalPhaseWordKind (numeratorPoly D.weak)) := by
  obtain ⟨K, D, T, hs, hfail, hmin, _⟩ := firstLoss_finite_contacts hf
  obtain ⟨B⟩ := exists_referencePhase hs hfail D
  exact ⟨K, D, T, B, hs, hfail, hmin, T.phaseWord_mem_physicalLayouts hs hfail D B⟩

/-- A real first-loss contact certificate of a failed stable septic
box has one physical endpoint. -/
theorem FiniteContactWitness.physicalKind_ne_interior {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak)) :
    physicalPhaseWordKind (numeratorPoly D.weak) ≠ .interior := by
  intro hk
  have hm := T.phaseWord_mem_physicalLayouts hs hf D B
  rw [hk, remainingPhysicalWords] at hm
  exact List.not_mem_nil hm

/-- Failure of the original septic statement yields a single-end
physical first-loss certificate on the same width-minimal box. -/
theorem firstLoss_oneEnd_physicalLayouts (hf : ¬ RobustSPRStatement) :
    ∃ (K : Box 7) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
      (B : ReferencePhase (numeratorPoly D.weak)), K.Stable ∧ ¬ K.HasSPR ∧
        (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
        physicalPhaseWordKind (numeratorPoly D.weak) ≠ .interior ∧
        T.phaseWord B ∈ remainingPhysicalWords (physicalPhaseWordKind (numeratorPoly D.weak)) := by
  obtain ⟨K, D, T, B, hs, hfail, hmin, hm⟩ := firstLoss_physicalLayouts hf
  exact ⟨K, D, T, B, hs, hfail, hmin, T.physicalKind_ne_interior hs hfail D B, hm⟩

end SPR.N7
