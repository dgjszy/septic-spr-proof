import SPR.N7.WordCatalogue.ZeroOneOne
import SPR.N7.WordCatalogue.ZeroOneLater
import SPR.N7.WordCatalogue.ZeroLater
import SPR.N7.WordCatalogue.Positive
import SPR.N7.WordCatalogue.OtherProfiles

/-!
# Checked finite comparison-sign catalogue

The rows display each initial candidate and its expected search
decision. Candidate enumeration and every decision are checked in Lean.
For a rejected row the search certificate covers all successors.
-/

namespace SPR.N7

open WordCatalogue

private abbrev DecisionRow := List ℕ × Bool

private def interiorPositiveTable : List DecisionRow :=
  zeroOneOne ++ zeroOneLater ++ zeroLater ++ positive

private theorem filter_checked (p : List ℕ → Bool) (table : List DecisionRow)
    (h : table.map (fun row ↦ p row.1) = table.map Prod.snd) :
    (table.map Prod.fst).filter p = (table.filter Prod.snd).map Prod.fst := by
  induction table with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨word, keep⟩ := row
    simp only [List.map_cons, List.cons.injEq] at h
    change p word = keep ∧ _ at h
    cases keep <;> simp [h.1, ih h.2]

private theorem remaining_of_checked {k : PhaseWordKind} {first : Bool}
    (table : List DecisionRow) (hc : candidatePhaseWords k first = table.map Prod.fst)
    (h : table.map (fun row ↦ phaseWordSurvivesCached k first row.1) = table.map Prod.snd) :
    remainingPhaseWords k first = (table.filter Prod.snd).map Prod.fst := by
  rw [remainingPhaseWords, hc, filter_checked _ table h]

private theorem interiorPositive_checked :
    interiorPositiveTable.map (fun row ↦ phaseWordSurvivesCached .interior true row.1) =
      interiorPositiveTable.map Prod.snd := by
  simp only [interiorPositiveTable, List.map_append, zeroOneOne_checked,
    zeroOneLater_checked, zeroLater_checked, positive_checked]

/-- The six surviving all-positive-frequency words with positive first height. -/
theorem remainingPhaseWords_interior_positive :
    remainingPhaseWords .interior true =
      [[0, 1, 1, 2, 2, 3, 4, 6], [0, 1, 1, 2, 2, 4, 4, 6], [0, 1, 1, 2, 3, 4, 4, 6],
       [0, 2, 2, 3, 4, 5, 5, 6], [0, 2, 2, 4, 4, 5, 5, 6], [0, 2, 3, 4, 4, 5, 5, 6]] := by
  exact remaining_of_checked interiorPositiveTable (by decide +kernel) interiorPositive_checked

/-- The four surviving all-positive-frequency words with negative first height. -/
theorem remainingPhaseWords_interior_negative :
    remainingPhaseWords .interior false =
      [[1, 1, 2, 2, 3, 3, 4, 4], [1, 1, 2, 2, 3, 3, 4, 5],
       [1, 2, 3, 3, 4, 4, 5, 5], [2, 2, 3, 3, 4, 4, 5, 5]] := by
  exact remaining_of_checked interiorNegativeTable (by decide +kernel) interiorNegative_checked

/-- The five surviving words with an origin endpoint and its prescribed first height. -/
theorem remainingPhaseWords_origin :
    remainingPhaseWords .origin true =
      [[1, 2, 2, 3, 3, 4, 4], [1, 2, 2, 3, 3, 4, 5], [1, 2, 2, 3, 3, 5, 5],
       [1, 2, 2, 3, 4, 5, 5], [2, 3, 3, 4, 4, 5, 5]] := by
  exact remaining_of_checked originTable (by decide +kernel) origin_checked

/-- The five surviving words with an infinity endpoint and its prescribed first height. -/
theorem remainingPhaseWords_infinity :
    remainingPhaseWords .infinity false =
      [[1, 1, 2, 2, 3, 3, 4], [1, 1, 2, 3, 4, 4, 5], [1, 1, 3, 3, 4, 4, 5],
       [1, 2, 3, 3, 4, 4, 5], [2, 2, 3, 3, 4, 4, 5]] := by
  exact remaining_of_checked infinityTable (by decide +kernel) infinity_checked

/-- The checked catalogue for a physical endpoint type and first-height sign. -/
def phaseWordCatalogue (k : PhaseWordKind) (first : Bool) : List (List ℕ) :=
  let table := match k, first with
    | .interior, true => interiorPositiveTable
    | .interior, false => interiorNegativeTable
    | .origin, true => originTable
    | .infinity, false => infinityTable
    | _, _ => []
  (table.filter Prod.snd).map Prod.fst

/-- The catalogue agrees with the full sieve on every admissible profile. -/
theorem remainingPhaseWords_eq_catalogue (k : PhaseWordKind) (first : Bool)
    (h : k = .interior ∨ (k = .origin ∧ first = true) ∨ (k = .infinity ∧ first = false)) :
    remainingPhaseWords k first = phaseWordCatalogue k first := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases first
    · exact remainingPhaseWords_interior_negative
    · exact remainingPhaseWords_interior_positive
  · exact remainingPhaseWords_origin
  · exact remainingPhaseWords_infinity

end SPR.N7
