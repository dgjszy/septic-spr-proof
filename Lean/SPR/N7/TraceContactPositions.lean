import SPR.N7.TraceRootGuards

/-!
# Contact word lookups in the real trace

At a positive contact the physical trace's contact counter is the word
index of this row. The reference cell at that index, the predicted
source cell and the alternating height all agree with the original
contact, including when a different source channel vanishes there.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

/-- A real contact reads the current entry of the contact word. The
source-cell prediction and the height sign are the actual ones. -/
theorem FiniteContactWitness.word_event_readings {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) :
    let kind := physicalPhaseWordKind (numeratorPoly D.weak)
    let first := decide (0 < T.height (kind.rowIndex kind.firstIndex))
    let word := List.ofFn (fun j ↦ phaseCell (B.angle (T.frequency (kind.rowIndex j))))
    let pos := physicalPositionBefore hs B T (T.wordEvent i)
    let source := phaseCell (rootPhase (T.denominator (kind.rowIndex i))
      (T.frequency (kind.rowIndex i)))
    word[pos.contact]? = some pos.reference ∧
      sourceCellPrediction first pos.contact pos.reference = (source : ℤ) ∧
      heightSign first pos.contact = ofReal (T.height (kind.rowIndex i)) := by
  let b := numeratorPoly D.weak
  let kind := physicalPhaseWordKind b
  let pos := physicalPositionBefore hs B T (T.wordEvent i)
  let row := kind.rowIndex i
  let w := T.frequency row
  let r := phaseCell (B.angle w)
  let s := phaseCell (rootPhase (T.denominator row) w)
  let first := decide (0 < T.height (kind.rowIndex kind.firstIndex))
  have hmem (j : Fin kind.rows) : kind.rowIndex j ∈ finiteContactIndices b := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hphys := T.physical row (hmem i)
  have hw : 0 < w := hphys.1
  have hsz : Real.sqrt (T.wordEvent i) = w := Real.sqrt_sq hw.le
  have hct : pos.contact = (i : ℕ) :=
    eventsBefore_eq_at_event (T.wordEvent_strictMono hs hf D B) i
  have hphase := T.phase_cells hs hf D B (hmem i)
  have hc : InPhaseCell r (B.angle (Real.sqrt (T.wordEvent i))) := by
    rw [hsz]
    exact hphase.1
  have href : pos.reference = r :=
    (B.cell_eq_physicalPositionBefore hs hf D T (sq_pos_of_pos hw) hc).symm
  have hsgn : (first == ((i : ℕ) % 2 == 0)) = decide (0 < T.height row) :=
    height_sign_alternates (fun i ↦ (T.physical _ (hmem i)).2.2.1) i
  have hheight : T.height row ≠ 0 := by
    intro hz
    have h := hphys.2.2.1
    rw [hz, mul_zero, mul_zero] at h
    exact (lt_irrefl 0) h
  change (List.ofFn fun j ↦ phaseCell (B.angle (T.frequency (kind.rowIndex j))))[pos.contact]? =
    some pos.reference ∧ sourceCellPrediction first pos.contact pos.reference = (s : ℤ) ∧
      heightSign first pos.contact = ofReal (T.height row)
  rw [hct, href]
  have hi : (i : ℕ) < kind.rows := i.isLt
  refine ⟨by simp [List.getElem?_ofFn, hi, r, row, w], ?_, ?_⟩
  · have h := hphase.2.2.2.2.2
    change (if 0 < T.height row then s = r + 1 else r = s + 1) at h
    unfold sourceCellPrediction
    rw [hsgn]
    by_cases hh : 0 < T.height row
    · simp [hh] at h ⊢
      exact_mod_cast h.symm
    · simp [hh] at h ⊢
      omega
  · unfold heightSign
    rw [hsgn]
    by_cases hh : 0 < T.height row
    · simp [hh, ofReal_eq_pos.mpr hh]
    · have hn : T.height row < 0 := lt_of_le_of_ne (le_of_not_gt hh) hheight
      simp [hh, ofReal_eq_neg.mpr hn]

end

end SPR.N7
