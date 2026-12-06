import SPR.N7.SieveSearchCertificate

/-!
# The positive-height, all-interior rows with words beginning with `0, 1` and a larger third cell

This batch records fixed comparison-search decisions. The kernel checks
that each decision agrees with the finite search.
-/

namespace SPR.N7.WordCatalogue

/-- Static decisions for words beginning with `0, 1` and a larger third cell. -/
def zeroOneLater : List (List ℕ × Bool) :=
  [([0, 1, 2, 3, 3, 4, 4, 5], false),
   ([0, 1, 2, 3, 3, 4, 4, 6], false),
   ([0, 1, 2, 3, 3, 4, 5, 6], false),
   ([0, 1, 2, 3, 3, 5, 5, 6], false),
   ([0, 1, 2, 3, 4, 5, 5, 6], false),
   ([0, 1, 2, 4, 4, 5, 5, 6], false),
   ([0, 1, 3, 4, 4, 5, 5, 6], false)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
/-- The recorded decisions agree with the search in this prefix family. -/
theorem zeroOneLater_checked :
    zeroOneLater.map (fun row ↦ phaseWordSurvivesCached .interior true row.1) =
      zeroOneLater.map Prod.snd := by
  certify_sieve_table .interior true zeroOneLater

end SPR.N7.WordCatalogue
