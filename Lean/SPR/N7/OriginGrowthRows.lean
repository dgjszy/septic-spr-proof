import SPR.N7.OriginReciprocalSpectra

/-!
# The shared original rows of the three origin growth words

Reverse the original row order and use reciprocal squared
frequencies. The same original corners give the five common rows
of the reflected single-end diagram.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The three origin words sharing the reflected growth diagram. -/
def originGrowthWords : List (List ℕ) :=
  [[1, 2, 2, 3, 3, 4, 4], [1, 2, 2, 3, 3, 4, 5], [1, 2, 2, 3, 3, 5, 5]]

/-- The position in the seven finite original rows, in reversed order. -/
def originGrowthIndex (i : Fin 5) : Fin 7 := ⟨4 - i.val, by omega⟩

/-- The position in all eight original rows includes the origin offset. -/
def originGrowthRow (i : Fin 5) : Fin 8 := (originGrowthIndex i).succ

/-- Reference cells before reversal, in the order of the shared rows. -/
def originGrowthReferenceCells : Fin 5 → ℕ := ![3, 3, 2, 2, 1]

/-- Physical source cells before reversal, in the order of the shared rows. -/
def originGrowthSourceCells : Fin 5 → ℕ := ![4, 2, 3, 1, 2]

/-- Even corner choices in the original box. -/
def originGrowthEven : Fin 5 → Bool := ![false, false, true, true, true]

/-- Odd corner choices in the original box. -/
def originGrowthOdd : Fin 5 → Bool := ![true, true, true, true, false]

/-- Dropping the origin factor shifts the phase cell by exactly one. -/
theorem inPhaseCell_drop_origin {θ : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hc : InPhaseCell r (θ + Real.pi / 2)) : InPhaseCell (r - 1) θ := by
  have hcast : ((r - 1 : ℕ) : ℝ) + 1 = r := by exact_mod_cast Nat.sub_add_cancel hr
  have hlo : ((r - 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
      (r : ℝ) * (Real.pi / 2) := by rw [← hcast]; ring
  have hhi : (((r - 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) + Real.pi / 2 =
      ((r : ℝ) + 1) * (Real.pi / 2) := by rw [hcast]; ring
  refine ⟨?_, ?_⟩
  · have h := hc.1
    rw [← hlo] at h
    exact lt_of_add_lt_add_right h
  · have h := hc.2
    rw [← hhi] at h
    exact lt_of_add_lt_add_right h

/-- The original corners, finite contact zeroes and strict order
persist at the reciprocal coordinates of the five shared rows. -/
theorem FiniteContactWitness.origin_growth_rows {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B ∈ originGrowthWords) :
    StrictMono (fun i ↦ ((T.frequency (originGrowthRow i)) ^ 2)⁻¹) ∧
      ∀ i : Fin 5, let w := T.frequency (originGrowthRow i)
      let source := parityCorner K (originGrowthEven i) (originGrowthOdd i)
      0 < w ∧ InPhaseCell (originGrowthReferenceCells i - 1) (rootPhase B.core w) ∧
        InPhaseCell (originGrowthSourceCells i) (rootPhase source w) ∧
        T.denominator (originGrowthRow i) = source ∧
        (pairingSpectrum 7 (source.reflect 7) (B.core.reflect 6)).eval ((w ^ 2)⁻¹) = 0 := by
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let atWord (i : Fin 5) : Fin kind.rows :=
    ⟨originGrowthIndex i, by rw [show kind = .origin from hk]; exact (originGrowthIndex i).isLt⟩
  have row_eq (i : Fin 5) : kind.rowIndex (atWord i) = originGrowthRow i := by
    apply Fin.ext
    change kind.offset + (originGrowthIndex i).val = (originGrowthIndex i).val + 1
    simp [show kind = .origin from hk, PhaseWordKind.offset, Nat.add_comm]
  have row_mem (i : Fin 5) : originGrowthRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (atWord i))
  have hfirst : T.firstHeightPositive = true :=
    decide_eq_true ((T.first_height_at_endpoint hs hf D B).1 hk)
  obtain ⟨hor, _, _⟩ := origin_reference_core_geometry hs hf D B hk
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hrev : originGrowthRow j < originGrowthRow i := by
      change (4 - j.val) + 1 < (4 - i.val) + 1
      omega
    have hfreq := T.ordered _ (row_mem j) _ (row_mem i) hrev
    have hi := sq_pos_of_pos (T.physical _ (row_mem i)).1
    have hj := sq_pos_of_pos (T.physical _ (row_mem j)).1
    exact (inv_lt_inv₀ hi hj).mpr hfreq
  · intro i
    dsimp only
    have hentry : (T.phaseWord B)[(atWord i).val]? = some (originGrowthReferenceCells i) := by
      simp only [originGrowthWords, List.mem_cons, List.not_mem_nil, or_false] at hword
      rcases hword with h | h | h <;> rw [h] <;> fin_cases i <;> rfl
    have hpred : (originGrowthSourceCells i : ℤ) =
        sourceCellPrediction T.firstHeightPositive (atWord i).val (originGrowthReferenceCells i) := by
      rw [hfirst]
      change (originGrowthSourceCells i : ℤ) =
        sourceCellPrediction true (4 - i.val) (originGrowthReferenceCells i)
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hsource, hcorner⟩ := T.word_row_geometry hs hf D B (atWord i) hentry hpred
    have he : quadrantEvenNegative (originGrowthReferenceCells i) = originGrowthEven i := by
      fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (originGrowthReferenceCells i) = originGrowthOdd i := by
      fin_cases i <;> decide +kernel
    have hrc : 1 ≤ originGrowthReferenceCells i := by fin_cases i <;> decide
    rw [row_eq, he, ho] at hcorner
    rw [row_eq] at hw href hsource
    simp only [ReferencePhase.angle, hor, if_true] at href
    rw [hcorner] at hsource
    have hz := T.origin_reflected_spectrum_zero hs hf D B hk (row_mem i)
    rw [hcorner] at hz
    exact ⟨hw, inPhaseCell_drop_origin hrc href, hsource, hcorner, hz⟩

end SPR.N7
