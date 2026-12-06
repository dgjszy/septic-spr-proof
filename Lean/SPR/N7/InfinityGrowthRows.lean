import SPR.N7.EndpointReferenceSpectra

/-!
# The actual rows shared by the three infinity growth words

Rows three through seven use fixed reference and source cells.
The first four of these give the two lower-even spectra used by
the common growth price. The last one uses the other even corner.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The three infinity words sharing this ordered set of five rows. -/
def infinityGrowthWords : List (List ℕ) :=
  [[1, 1, 3, 3, 4, 4, 5], [1, 2, 3, 3, 4, 4, 5], [2, 2, 3, 3, 4, 4, 5]]

/-- Original row index of one of the five shared rows. -/
def infinityGrowthRow (i : Fin 5) : Fin 8 := ⟨i.val + 2, by omega⟩

/-- Reference phase cells at the shared rows. -/
def infinityGrowthReferenceCells : Fin 5 → ℕ := ![3, 3, 4, 4, 5]

/-- Source phase cells at the shared rows. -/
def infinityGrowthSourceCells : Fin 5 → ℕ := ![2, 4, 3, 5, 4]

/-- The upper even corner is used at the fifth shared row. -/
def infinityGrowthEven : Fin 5 → Bool := ![false, false, false, false, true]

/-- The upper odd corner is used at the first two shared rows. -/
def infinityGrowthOdd : Fin 5 → Bool := ![true, true, false, false, false]

/-- The three layouts determine five original ordered contacts, with
their actual box corners and squared-frequency order. -/
theorem FiniteContactWitness.infinity_growth_rows {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B ∈ infinityGrowthWords) :
    StrictMono (fun i ↦ T.frequency (infinityGrowthRow i) ^ 2) ∧
      ∀ i : Fin 5, let w := T.frequency (infinityGrowthRow i)
      let source := parityCorner K (infinityGrowthEven i) (infinityGrowthOdd i)
      0 < w ∧ InPhaseCell (infinityGrowthReferenceCells i) (rootPhase B.core w) ∧
        InPhaseCell (infinityGrowthSourceCells i) (rootPhase source w) ∧
        T.denominator (infinityGrowthRow i) = source ∧
        (pairingSpectrum 7 source B.core).eval (w ^ 2) = 0 := by
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let atWord (i : Fin 5) : Fin kind.rows := ⟨i.val + 2, by
    rw [show kind = .infinity from hk]
    change i.val + 2 < 7
    omega⟩
  have row_eq (i : Fin 5) : kind.rowIndex (atWord i) = infinityGrowthRow i := by
    apply Fin.ext
    change kind.offset + (i.val + 2) = i.val + 2
    simp [show kind = .infinity from hk, PhaseWordKind.offset]
  have row_mem (i : Fin 5) : infinityGrowthRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (atWord i))
  have hfirst : T.firstHeightPositive = false :=
    decide_eq_false (not_lt.mpr ((T.first_height_at_endpoint hs hf D B).2 hk).le)
  have hcore := infinity_reference_core_geometry hs hf D B hk
  refine ⟨?_, ?_⟩
  · intro i j hij
    apply T.ordered _ (row_mem i) _ (row_mem j)
    change i.val + 2 < j.val + 2
    exact Nat.add_lt_add_right hij 2
  · intro i
    dsimp only
    have hentry : (T.phaseWord B)[(atWord i).val]? = some (infinityGrowthReferenceCells i) := by
      simp only [infinityGrowthWords, List.mem_cons, List.not_mem_nil, or_false] at hword
      rcases hword with h | h | h <;> rw [h] <;> fin_cases i <;> rfl
    have hpred : (infinityGrowthSourceCells i : ℤ) =
        sourceCellPrediction T.firstHeightPositive (atWord i).val (infinityGrowthReferenceCells i) := by
      rw [hfirst]
      change (infinityGrowthSourceCells i : ℤ) =
        sourceCellPrediction false (i.val + 2) (infinityGrowthReferenceCells i)
      fin_cases i <;> decide +kernel
    obtain ⟨hp, href, hsource, hcorner⟩ := T.word_row_geometry hs hf D B (atWord i) hentry hpred
    have he : quadrantEvenNegative (infinityGrowthReferenceCells i) = infinityGrowthEven i := by
      fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (infinityGrowthReferenceCells i) = infinityGrowthOdd i := by
      fin_cases i <;> decide +kernel
    rw [row_eq, he, ho] at hcorner
    rw [row_eq] at hp href hsource
    simp only [ReferencePhase.angle, hcore.1, Bool.false_eq_true, if_false, add_zero] at href
    rw [hcorner] at hsource
    have hz := T.infinity_core_spectrum_zero hs hf D B hk (row_mem i)
    rw [hcorner] at hz
    exact ⟨hp, href, hsource, hcorner, hz⟩

end SPR.N7
