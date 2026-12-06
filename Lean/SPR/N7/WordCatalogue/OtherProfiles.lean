import SPR.N7.SieveSearchCertificate

/-!
# Decisions for the negative-height profile and the endpoint profiles

The kernel checks the comparison search at all initial words for these
three physical profiles.
-/

namespace SPR.N7.WordCatalogue

/-- Static decisions for all-interior rows with negative first height. -/
def interiorNegativeTable : List (List ℕ × Bool) :=
  [([1, 1, 2, 2, 3, 3, 4, 4], true),
   ([1, 1, 2, 2, 3, 3, 4, 5], true),
   ([1, 2, 3, 3, 4, 4, 5, 5], true),
   ([2, 2, 3, 3, 4, 4, 5, 5], true)]

/-- Static decisions for rows with an origin endpoint. -/
def originTable : List (List ℕ × Bool) :=
  [([1, 2, 2, 3, 3, 4, 4], true),
   ([1, 2, 2, 3, 3, 4, 5], true),
   ([1, 2, 2, 3, 3, 5, 5], true),
   ([1, 2, 2, 3, 4, 5, 5], true),
   ([1, 2, 2, 4, 4, 5, 5], false),
   ([1, 2, 3, 4, 4, 5, 5], false),
   ([1, 3, 3, 4, 4, 5, 5], false),
   ([2, 3, 3, 4, 4, 5, 5], true)]

/-- Static decisions for rows with an infinity endpoint. -/
def infinityTable : List (List ℕ × Bool) :=
  [([1, 1, 2, 2, 3, 3, 4], true),
   ([1, 1, 2, 2, 3, 3, 5], false),
   ([1, 1, 2, 2, 3, 4, 5], false),
   ([1, 1, 2, 2, 4, 4, 5], false),
   ([1, 1, 2, 3, 4, 4, 5], true),
   ([1, 1, 3, 3, 4, 4, 5], true),
   ([1, 2, 3, 3, 4, 4, 5], true),
   ([2, 2, 3, 3, 4, 4, 5], true)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The recorded decisions agree with the search for this profile. -/
theorem interiorNegative_checked :
    interiorNegativeTable.map (fun row ↦ phaseWordSurvivesCached .interior false row.1) =
      interiorNegativeTable.map Prod.snd := by
  certify_sieve_table .interior false interiorNegativeTable

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The recorded decisions agree with the search for this profile. -/
theorem origin_checked :
    originTable.map (fun row ↦ phaseWordSurvivesCached .origin true row.1) =
      originTable.map Prod.snd := by
  certify_sieve_table .origin true originTable

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The recorded decisions agree with the search for this profile. -/
theorem infinity_checked :
    infinityTable.map (fun row ↦ phaseWordSurvivesCached .infinity false row.1) =
      infinityTable.map Prod.snd := by
  certify_sieve_table .infinity false infinityTable

end SPR.N7.WordCatalogue
