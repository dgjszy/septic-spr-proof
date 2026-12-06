import SPR.N7.TraceRootTransitions

/-!
# The finite transitions at real contacts

The source count bounds the contact's predicted phase cell to the
two candidates tested by the search. Its selected source signs are
the two signs of the actual denominator. This remains true when
an unselected source channel vanishes at the contact.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

variable {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))

private theorem selectEven_quadrant (r : ℕ) (f : Fin 6 → EventSign) :
    selectEven (quadrantSigns r).1 f = f (selectedEvenChannel r) := by
  unfold selectEven quadrantSigns selectedEvenChannel quadrantEvenNegative
  have hm := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> rfl

private theorem selectOdd_quadrant (r : ℕ) (f : Fin 6 → EventSign) :
    selectOdd (quadrantSigns r).2 f = f (selectedOddChannel r) := by
  unfold selectOdd quadrantSigns selectedOddChannel quadrantOddNegative
  have hm := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> rfl

include hs hf B in
/-- The word-indexed contact is an actual finite row of the witness. -/
theorem FiniteContactWitness.rowIndex_mem
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) :
    (physicalPhaseWordKind (numeratorPoly D.weak)).rowIndex i ∈
      finiteContactIndices (numeratorPoly D.weak) := by
  rw [(physicalPhaseWordKind_geometry hs hf D B).1]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

include hs hf

private theorem no_reference_at_wordEvent
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) (j : Fin B.rootCount) :
    T.wordEvent i ≠ B.rootEvent j :=
  T.contact_ne_reference_root hs hf D B (FiniteContactWitness.rowIndex_mem hs hf D B i) j

/-- At an actual contact the source-count and the minimizing corner
tests of the finite contact guard both hold. -/
theorem physicalContact_guard
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) {f : Fin 6 → EventSign}
    (hfaxis : (fun c ↦ ofReal ((sourceAxis K c).eval (T.wordEvent i))) = f) :
    let x := T.wordEvent i
    let p := physicalPositionBefore hs B T x
    contactFits p.source (physicalPositionThrough hs B T x).source
      (sourceCellPrediction T.firstHeightPositive p.contact p.reference)
      (quadrantSigns p.reference).1 (quadrantSigns p.reference).2 f = true := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  let j := k.rowIndex i
  let w := T.frequency j
  let x := T.wordEvent i
  let p := physicalPositionBefore hs B T x
  let a := (physicalPositionThrough hs B T x).source
  let r := phaseCell (B.angle w)
  let z := phaseCell (rootPhase (T.denominator j) w)
  have hj := FiniteContactWitness.rowIndex_mem hs hf D B i
  have hw : 0 < w := (T.physical j hj).1
  have hphase := T.phase_cells hs hf D B hj
  have hcell : InPhaseCell r (B.angle (Real.sqrt x)) := by
    change InPhaseCell r (B.angle (Real.sqrt (w ^ 2)))
    rw [Real.sqrt_sq hw.le]
    exact hphase.1
  have hr : p.reference = r :=
    (B.cell_eq_physicalPositionBefore hs hf D T (sq_pos_of_pos hw) hcell).symm
  have hbound := T.source_event_cells hs hf D B hj
  change p.source / 3 ≤ z ∧ z ≤ (a + 2) / 3 at hbound
  have hstep : a ≤ p.source + 1 := by
    change eventsThrough (sourceRootEvents K hs) x ≤ eventsBefore (sourceRootEvents K hs) x + 1
    rw [eventsThrough_eq_eventsBefore_add (sourceRootEvents_strictMono hs hf)]
    split <;> omega
  have hquot : z = p.source / 3 ∨ z = (a + 2) / 3 := by omega
  have hPred : sourceCellPrediction T.firstHeightPositive p.contact p.reference = (z : ℤ) :=
    (T.word_event_readings hs hf D B i).2.1
  have heq := T.phase_corner hs hf D B hj
  change T.denominator j = parityCorner K (quadrantEvenNegative r) (quadrantOddNegative r) at heq
  have he : sourceAxis K (selectedEvenChannel r) = evenAxis (T.denominator j) := by
    rw [heq, sourceAxis_selected_even, evenAxis_parityCorner]
  have ho : sourceAxis K (selectedOddChannel r) = oddAxis (T.denominator j) := by
    rw [heq, sourceAxis_selected_odd, oddAxis_parityCorner]
  have hH := hs _ (T.member j)
  have hval := axis_values_of_phase hw (value_phase hH (T.member j).1 w)
  have hm := rootAmplitude_pos hH w
  have hpair :
      (ofReal ((sourceAxis K (selectedEvenChannel r)).eval x),
        ofReal ((sourceAxis K (selectedOddChannel r)).eval x)) = quadrantSigns z := by
    rw [he, ho]
    change (ofReal ((evenAxis (T.denominator j)).eval (w ^ 2)),
      ofReal ((oddAxis (T.denominator j)).eval (w ^ 2))) = quadrantSigns z
    rw [hval.1, hval.2, ofReal_mul_pos hm, ofReal_mul_pos (div_pos hm hw)]
    exact hphase.2.1.eventSigns
  have heSig : (quadrantSigns z).1 = f (selectedEvenChannel r) := by
    rw [← hfaxis]
    exact (congrArg Prod.fst hpair).symm
  have hoSig : (quadrantSigns z).2 = f (selectedOddChannel r) := by
    rw [← hfaxis]
    exact (congrArg Prod.snd hpair).symm
  change contactFits p.source a _ _ _ f = true
  rw [hPred, hr]
  have hInt : (z : ℤ) = (p.source / 3 : ℕ) ∨ (z : ℤ) = ((a + 2) / 3 : ℕ) := by
    exact hquot.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h)
  simp [contactFits, selectEven_quadrant, selectOdd_quadrant, heSig, hoSig]
  exact_mod_cast hquot

private theorem contact_comparison_reads
    (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) {f : Fin 6 → EventSign}
    (hfaxis : (fun c ↦ ofReal ((sourceAxis K c).eval (T.wordEvent i))) = f) (j : Fin 7) :
    let x := T.wordEvent i
    let p := physicalPositionBefore hs B T x
    let q := quadrantSigns p.reference
    (readComparisonSigns q.1 q.2 f (some (heightSign T.firstHeightPositive p.contact)) j).Reads
      ((comparisonPolynomial K (numeratorPoly D.weak) j).eval x) := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  let x := T.wordEvent i
  let p := physicalPositionBefore hs B T x
  let q := quadrantSigns p.reference
  have hi := FiniteContactWitness.rowIndex_mem hs hf D B i
  have hx : 0 < x := sq_pos_of_pos (T.physical (k.rowIndex i) hi).1
  have h := B.reference_readout_of_no_root hs hf D T hx
    (no_reference_at_wordEvent hs hf D T B i)
  have hheight := (T.word_event_readings hs hf D B i).2.2
  change heightSign T.firstHeightPositive p.contact = ofReal (T.height (k.rowIndex i)) at hheight
  change (readComparisonSigns q.1 q.2 f (some (heightSign T.firstHeightPositive p.contact)) j).Reads _
  rw [← congrArg Prod.fst h, ← congrArg Prod.snd h, ← hfaxis, hheight]
  exact T.comparison_readout hs hf D hi j

/-- A contact away from source roots gives a real contact edge. -/
theorem physicalEdge_contact (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows)
    (hS : ∀ j, sourceRootEvents K hs j ≠ T.wordEvent i) :
    ∃ e, PhysicalEdge hs D T B (T.wordEvent i) e := by
  let x := T.wordEvent i
  let p := physicalPositionBefore hs B T x
  let q := quadrantSigns p.reference
  let f := sourceSigns p.source
  have hR (j : Fin B.rootCount) : B.rootEvent j ≠ T.wordEvent i :=
    (no_reference_at_wordEvent hs hf D T B i j).symm
  have hNext : physicalPositionThrough hs B T x = {p with contact := p.contact + 1} := by
    rw [physicalPositionThrough_eq_add hs hf D T B]
    simp [p, x, hR, hS]
  have hread := physicalSource_readout_no_root hs hf D T B hS
  have hguard := physicalContact_guard hs hf D T B i hread
  change contactFits p.source (physicalPositionThrough hs B T x).source _ _ _ f = true at hguard
  rw [hNext] at hguard
  refine ⟨⟨.contact, {p with contact := p.contact + 1},
    readComparisonSigns q.1 q.2 f (some (heightSign T.firstHeightPositive p.contact))⟩, ?_, hNext.symm, ?_⟩
  · exact sieveEdges_contact (T.word_event_readings hs hf D B i).1 hguard
  · exact contact_comparison_reads hs hf D T B i hread

/-- A source root sharing a contact gives a single edge with the
source zero and the true contact height read at the same sample. -/
theorem physicalEdge_sharedContact (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows)
    (j : Fin 18) (h : T.wordEvent i = sourceRootEvents K hs j) :
    ∃ e, PhysicalEdge hs D T B (T.wordEvent i) e := by
  let x := T.wordEvent i
  let p := physicalPositionBefore hs B T x
  let q := quadrantSigns p.reference
  let f := sourceSignsAt p.source (sourceChannelAt j)
  have hR (l : Fin B.rootCount) : B.rootEvent l ≠ x :=
    (no_reference_at_wordEvent hs hf D T B i l).symm
  have hS : ∃ j, sourceRootEvents K hs j = x := ⟨j, h.symm⟩
  have hNext : physicalPositionThrough hs B T x =
      {p with source := p.source + 1, contact := p.contact + 1} := by
    rw [physicalPositionThrough_eq_add hs hf D T B]
    simp [p, hR, hS, x]
  have hread : (fun c ↦ ofReal ((sourceAxis K c).eval x)) = f := by
      simpa only [x, p, f, h] using physicalSource_readout_at_root hs hf D T B j
  have hguard := physicalContact_guard hs hf D T B i hread
  change contactFits p.source (physicalPositionThrough hs B T x).source _ _ _ f = true at hguard
  rw [hNext] at hguard
  have lookup : sourceChannels[p.source]? = some (sourceChannelAt j) := by
    simpa only [p, x, h] using physicalSource_lookup hs hf D T B j
  have hsrc : sourceFits (sourceChannelAt j) q.1 q.2 (sourceSigns p.source) = true := by
    simpa only [p, q, x, h] using
      physicalSource_guard hs hf D T B j (fun l he ↦ hR l (he.symm.trans h.symm))
  refine ⟨⟨.sharedContact, _, readComparisonSigns q.1 q.2 f
    (some (heightSign T.firstHeightPositive p.contact))⟩, ?_, hNext.symm, ?_⟩
  · exact sieveEdges_sharedContact lookup (T.word_event_readings hs hf D B i).1 hsrc hguard
  · exact contact_comparison_reads hs hf D T B i hread

/-- Each actual trace point gives an admitted finite transition,
including both kinds of simultaneous events. -/
theorem exists_physicalEdge {x : ℝ} (hx : x ∈ physicalTrace hs B T) :
    ∃ e, PhysicalEdge hs D T B x e := by
  have hmem (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) :=
    FiniteContactWitness.rowIndex_mem hs hf D B i
  have hC : (∃ i ∈ finiteContactIndices (numeratorPoly D.weak), (T.frequency i) ^ 2 = x) ↔
      ∃ i, T.wordEvent i = x := by
    constructor
    · rintro ⟨j, hj, he⟩
      rw [(physicalPhaseWordKind_geometry hs hf D B).1] at hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, he⟩
    · rintro ⟨i, he⟩
      exact ⟨_, hmem i, he⟩
  have h := physicalTrace_event_pattern hs hf D T B hx
  dsimp only at h
  simp only [hC] at h
  rcases h with h | h | h | h | h
  · obtain ⟨⟨i, rfl⟩, hS, hC'⟩ := h
    exact physicalEdge_reference hs hf D T B i (fun j hj ↦ hS ⟨j, hj⟩) (fun j hj ↦ hC' ⟨j, hj⟩)
  · obtain ⟨hR, ⟨i, rfl⟩, hC'⟩ := h
    exact physicalEdge_source hs hf D T B i (fun j hj ↦ hR ⟨j, hj⟩) (fun j hj ↦ hC' ⟨j, hj⟩)
  · obtain ⟨_, hS, ⟨i, rfl⟩⟩ := h
    exact physicalEdge_contact hs hf D T B i (fun j hj ↦ hS ⟨j, hj⟩)
  · obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩, hC'⟩ := h
    exact physicalEdge_sharedRoot hs hf D T B i j hj.symm (fun j hj ↦ hC' ⟨j, hj⟩)
  · obtain ⟨_, ⟨j, hj⟩, ⟨i, rfl⟩⟩ := h
    exact physicalEdge_sharedContact hs hf D T B i j hj.symm

end

end SPR.N7
