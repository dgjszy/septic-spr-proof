import SPR.N7.OriginGrowthRows
import SPR.N7.DirectLastRows

/-!
# The actual last origin word in reciprocal order

The seven original frequencies are reversed before reciprocation.
The original corner choices are retained, and the corner labels
are then exchanged with a sign reversal in both parity axes.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The original finite contact index at this reciprocal position. -/
def originLastRow (i : Fin 7) : Fin 8 := i.rev.succ

/-- The actual reference cells before reflection and removing the origin term. -/
def originLastReferenceCell : Fin 7 → ℕ := ![5, 5, 4, 3, 2, 2, 1]

/-- The physical denominator cells in the same original order. -/
def originLastSourceCell : Fin 7 → ℕ := ![6, 4, 5, 2, 3, 1, 2]

/-- The original two endpoint choices are swapped and reversed. -/
noncomputable def originLastCorner (K : Box 7) (i : Fin 7) : ℝ[X] :=
  parityCorner K (!directLastOdd i) (!directLastEven i)

/-- The reflected frequencies and axes retain all seven original
phase readings and contact equalities. -/
theorem FiniteContactWitness.origin_last_rows {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    StrictMono (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹) ∧
      ∀ i : Fin 7, let w := T.frequency (originLastRow i)
      let source := originLastCorner K i
      0 < w ∧ InPhaseCell (originLastReferenceCell i - 1) (rootPhase B.core w) ∧
        InPhaseCell (originLastSourceCell i) (rootPhase source w) ∧
        T.denominator (originLastRow i) = source ∧
        (pairingSpectrum 7 (source.reflect 7) (B.core.reflect 6)).eval ((w ^ 2)⁻¹) = 0 := by
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let atWord (i : Fin 7) : Fin kind.rows :=
    ⟨i.rev, by rw [show kind = .origin from hk]; exact i.rev.isLt⟩
  have row_eq (i : Fin 7) : kind.rowIndex (atWord i) = originLastRow i := by
    apply Fin.ext
    change kind.offset + i.rev.val = i.rev.val + 1
    simp [show kind = .origin from hk, PhaseWordKind.offset, Nat.add_comm]
  have row_mem (i : Fin 7) : originLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (atWord i))
  have hfirst : T.firstHeightPositive = true :=
    decide_eq_true ((T.first_height_at_endpoint hs hf D B).1 hk)
  obtain ⟨hor, _, _⟩ := origin_reference_core_geometry hs hf D B hk
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hrev : originLastRow j < originLastRow i := by
      change j.rev.val + 1 < i.rev.val + 1
      have h := Fin.rev_lt_rev.mpr hij
      exact Nat.succ_lt_succ h
    have hfreq := T.ordered _ (row_mem j) _ (row_mem i) hrev
    have hi := sq_pos_of_pos (T.physical _ (row_mem i)).1
    have hj := sq_pos_of_pos (T.physical _ (row_mem j)).1
    exact (inv_lt_inv₀ hi hj).mpr hfreq
  · intro i
    dsimp only
    have hentry : (T.phaseWord B)[(atWord i).val]? = some (originLastReferenceCell i) := by
      rw [hword]
      fin_cases i <;> rfl
    have hpred : (originLastSourceCell i : ℤ) =
        sourceCellPrediction T.firstHeightPositive (atWord i).val (originLastReferenceCell i) := by
      rw [hfirst]
      change (originLastSourceCell i : ℤ) = sourceCellPrediction true i.rev.val
        (originLastReferenceCell i)
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hsource, hcorner⟩ :=
      T.word_row_geometry hs hf D B (atWord i) hentry hpred
    have he : quadrantEvenNegative (originLastReferenceCell i) = !directLastOdd i := by
      fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (originLastReferenceCell i) = !directLastEven i := by
      fin_cases i <;> decide +kernel
    have hrc : 1 ≤ originLastReferenceCell i := by fin_cases i <;> decide
    rw [row_eq, he, ho] at hcorner
    rw [row_eq] at hw href hsource
    simp only [ReferencePhase.angle, hor, if_true] at href
    rw [hcorner] at hsource
    have hz := T.origin_reflected_spectrum_zero hs hf D B hk (row_mem i)
    rw [hcorner] at hz
    exact ⟨hw, inPhaseCell_drop_origin hrc href, hsource, hcorner, hz⟩

end SPR.N7
