import SPR.N7.SieveSearchCertificate

/-!
# The positive-height, all-interior rows with words beginning with `0, 1, 1`

This batch records fixed comparison-search decisions. The kernel checks
that each decision agrees with the finite search.
-/

namespace SPR.N7.WordCatalogue

/-- Static decisions for words beginning with `0, 1, 1`. -/
def zeroOneOne : List (List ℕ × Bool) :=
  [([0, 1, 1, 2, 2, 3, 3, 4], false),
   ([0, 1, 1, 2, 2, 3, 3, 5], false),
   ([0, 1, 1, 2, 2, 3, 3, 6], false),
   ([0, 1, 1, 2, 2, 3, 4, 5], false),
   ([0, 1, 1, 2, 2, 3, 4, 6], true),
   ([0, 1, 1, 2, 2, 3, 5, 6], false),
   ([0, 1, 1, 2, 2, 4, 4, 5], false),
   ([0, 1, 1, 2, 2, 4, 4, 6], true),
   ([0, 1, 1, 2, 2, 4, 5, 6], false),
   ([0, 1, 1, 2, 3, 4, 4, 5], false),
   ([0, 1, 1, 2, 3, 4, 4, 6], true),
   ([0, 1, 1, 2, 3, 4, 5, 6], false),
   ([0, 1, 1, 3, 3, 4, 4, 5], false),
   ([0, 1, 1, 3, 3, 4, 4, 6], false),
   ([0, 1, 1, 3, 3, 4, 5, 6], false)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
/-- The recorded decisions agree with the search in this prefix family. -/
theorem zeroOneOne_checked :
    zeroOneOne.map (fun row ↦ phaseWordSurvivesCached .interior true row.1) =
      zeroOneOne.map Prod.snd := by
  certify_sieve_table .interior true zeroOneOne

end SPR.N7.WordCatalogue
