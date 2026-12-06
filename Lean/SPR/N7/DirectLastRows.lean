import SPR.N7.EndpointReferenceSpectra

/-!
# The actual seven rows of the direct last infinity word

Their contact corners and both root phase cells follow from the
same original row order and alternating signed heights. The
middle odd roots are read from exactly those denominator corners.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The seven finite indices at the direct infinity endpoint. -/
def directLastRow (i : Fin 7) : Fin 8 := ⟨i.val, by omega⟩

/-- The fixed reference phase cells of the direct last word. -/
def directLastReferenceCell : Fin 7 → ℕ := ![1, 1, 2, 3, 4, 4, 5]

/-- The actual denominator phase cells of the same seven rows. -/
def directLastSourceCell : Fin 7 → ℕ := ![0, 2, 1, 4, 3, 5, 4]

/-- Whether each contact uses the upper even endpoint. -/
def directLastEven : Fin 7 → Bool := ![true, true, true, false, false, false, true]

/-- Whether each contact uses the upper odd endpoint. -/
def directLastOdd : Fin 7 → Bool := ![false, false, true, true, false, false, false]

/-- The actual seven direct rows retain their root windows, corner
polynomials and exact positive squared-frequency order. -/
theorem FiniteContactWitness.direct_last_rows {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    (∀ j ∈ finiteContactIndices (numeratorPoly D.weak), ∃ i, directLastRow i = j) ∧
      StrictMono (fun i ↦ T.frequency (directLastRow i) ^ 2) ∧
      ∀ i : Fin 7, let w := T.frequency (directLastRow i)
      let a := parityCorner K (directLastEven i) (directLastOdd i)
      0 < w ∧ InPhaseCell (directLastReferenceCell i) (rootPhase B.core w) ∧
        InPhaseCell (directLastSourceCell i) (rootPhase a w) ∧ T.denominator (directLastRow i) = a := by
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let index (i : Fin 7) : Fin kind.rows := ⟨i.val, by
    rw [show kind = .infinity from hk]
    exact i.isLt⟩
  have row_eq (i : Fin 7) : kind.rowIndex (index i) = directLastRow i := by
    apply Fin.ext
    change kind.offset + i.val = i.val
    simp [show kind = .infinity from hk, PhaseWordKind.offset]
  have hindex (i : Fin 7) : directLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (index i))
  have hfirst : T.firstHeightPositive = false :=
    decide_eq_false (not_lt.mpr ((T.first_height_at_endpoint hs hf D B).2 hk).le)
  have hcore := infinity_reference_core_geometry hs hf D B hk
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [(physicalPhaseWordKind_geometry hs hf D B).1] at hj
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hj
    let r : Fin 7 := ⟨i.val, by
      have hrows₇ : (physicalPhaseWordKind (numeratorPoly D.weak)).rows = 7 := by rw [hk]; rfl
      exact i.isLt.trans_le hrows₇.le⟩
    have hi : index r = i := Fin.ext rfl
    exact ⟨r, (row_eq r).symm.trans (hi ▸ heq)⟩
  · intro i j hh
    apply T.ordered _ (hindex i) _ (hindex j)
    exact hh
  · intro i
    dsimp only
    have hentry : (T.phaseWord B)[(index i).val]? = some (directLastReferenceCell i) := by
      rw [hword]
      fin_cases i <;> rfl
    have hpred : (directLastSourceCell i : ℤ) =
        sourceCellPrediction T.firstHeightPositive (index i).val (directLastReferenceCell i) := by
      rw [hfirst]
      change (directLastSourceCell i : ℤ) = sourceCellPrediction false i.val (directLastReferenceCell i)
      fin_cases i <;> decide +kernel
    obtain ⟨hp, hr, hs', ha⟩ := T.word_row_geometry hs hf D B (index i) hentry hpred
    have he : quadrantEvenNegative (directLastReferenceCell i) = directLastEven i := by
      fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (directLastReferenceCell i) = directLastOdd i := by
      fin_cases i <;> decide +kernel
    rw [row_eq, he, ho] at ha
    rw [row_eq] at hp hr hs'
    simp only [ReferencePhase.angle, hcore.1, Bool.false_eq_true, if_false, add_zero] at hr
    rw [ha] at hs'
    exact ⟨hp, hr, hs', ha⟩

end SPR.N7
