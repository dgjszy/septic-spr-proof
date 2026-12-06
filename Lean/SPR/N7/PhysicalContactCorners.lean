import SPR.N7.TraceRootTransitions

/-!
# Recovering the actual corner from a contact word entry

A word entry records an open phase cell. The signs on that cell select
the minimizing independent even and odd ends. This identifies the
original denominator of the row with a concrete corner of the same box.
-/

namespace SPR.N7

open Polynomial SPR.General EventSign

noncomputable section

/-- The actual corner for a positive row is determined by its word entry. -/
theorem FiniteContactWitness.corner_of_word_entry {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) {cell : ℕ}
    (hcell : (T.phaseWord B)[(i : ℕ)]? = some cell) :
    T.denominator ((physicalPhaseWordKind (numeratorPoly D.weak)).rowIndex i) =
      parityCorner K (decide ((quadrantSigns cell).1 = .neg))
        (decide ((quadrantSigns cell).2 = .neg)) := by
  let b := numeratorPoly D.weak
  let kind := physicalPhaseWordKind b
  let row := kind.rowIndex i
  let w := T.frequency row
  have hmem : row ∈ finiteContactIndices b := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hw : 0 < w := (T.physical row hmem).1
  have hword : (T.phaseWord B)[(i : ℕ)]? = some (phaseCell (B.angle w)) := by
    simp only [FiniteContactWitness.phaseWord, List.getElem?_ofFn, i.isLt, dif_pos, w, row, kind, b]
  have hr : phaseCell (B.angle w) = cell := Option.some.inj (hword.symm.trans hcell)
  have hphase := (T.phase_cells hs hf D B hmem).1
  change InPhaseCell (phaseCell (B.angle w)) (B.angle w) at hphase
  rw [hr] at hphase
  have hsign := B.comparison_signs_on_cell hw hphase
  have hEven : ofReal ((comparisonEven b).eval (w ^ 2)) = (quadrantSigns cell).1 :=
    congrArg Prod.fst hsign
  have hOdd : ofReal ((comparisonOdd b).eval (w ^ 2)) = (quadrantSigns cell).2 :=
    congrArg Prod.snd hsign
  have he : decide ((comparisonEven b).eval (w ^ 2) < 0) =
      decide ((quadrantSigns cell).1 = .neg) := by
    apply decide_eq_decide.mpr
    rw [← ofReal_eq_neg, hEven]
  have ho : decide ((comparisonOdd b).eval (w ^ 2) < 0) =
      decide ((quadrantSigns cell).2 = .neg) := by
    apply decide_eq_decide.mpr
    rw [← ofReal_eq_neg, hOdd]
  have hc := (T.comparison_corner hs hf D hmem).2.2.2.1
  change T.denominator row = parityCorner K (decide ((comparisonEven b).eval (w ^ 2) < 0))
    (decide ((comparisonOdd b).eval (w ^ 2) < 0)) at hc
  rw [he, ho] at hc
  exact hc

end

end SPR.N7
