import SPR.N7.DirectFiveDefiniteExclusion
import SPR.N7.NegativeInteriorProfile

/-!
# No interior septic first-loss certificate

The actual five rows of the last interior word reach a definite
terminal chart. Its two last head charges give a contradiction.
-/

namespace SPR.N7

open SPR.General

/-- The last direct word is impossible for the actual interior
reference and contact rows of a failed septic box. -/
theorem directFive_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hword : T.phaseWord B = [0, 2, 2, 3, 4, 5, 5, 6]) : False := by
  have hfirst := T.firstHeightPositive_of_interior hs hf D B hk
  obtain ⟨E⟩ := T.directFiveSpectra_of_word hs hf D B hk hfirst hword
  obtain ⟨_, _, Z, z, ε, hε, hH⟩ := E.physical_definite_terminal hs hf
  obtain ⟨F⟩ := Z.definite_chart hε hH
  exact F.impossible

end SPR.N7
