import SPR.N7.SieveTransitions
import SPR.N7.TraceContactPositions

/-!
# The finite transitions at real root locations

An ordered source event identifies its list channel. At a reference
event the phase level identifies the parity of the crossing. The
strict opposite-parity signs make both the isolated and coincident
root transitions available.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound EventSign

noncomputable section

/-- The open reference quadrants of the actual positive contact rows. -/
def FiniteContactWitness.phaseWord {K : Box 7} {b : ℝ[X]} (T : FiniteContactWitness K b)
    (B : ReferencePhase b) : List ℕ :=
  List.ofFn (fun i ↦ phaseCell (B.angle (T.frequency ((physicalPhaseWordKind b).rowIndex i))))

/-- The sign bit that generates the alternating heights of the physical word. -/
def FiniteContactWitness.firstHeightPositive {K : Box 7} {b : ℝ[X]}
    (T : FiniteContactWitness K b) : Bool :=
  let k := physicalPhaseWordKind b
  decide (0 < T.height (k.rowIndex k.firstIndex))

variable {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))

/-- A physical transition is a finite edge with the right target counts
and correct comparison reads at the event itself. -/
def PhysicalEdge (x : ℝ) (e : SieveEdge) : Prop :=
  e ∈ sieveEdges (physicalPhaseWordKind (numeratorPoly D.weak)) T.firstHeightPositive
      (T.phaseWord B) (physicalPositionBefore hs B T x) ∧
    e.next = physicalPositionThrough hs B T x ∧
    ∀ j, (e.signs j).Reads ((comparisonPolynomial K (numeratorPoly D.weak) j).eval x)

include hf

/-- A source event is indexed by exactly the preceding source count. -/
theorem physicalSource_lookup (i : Fin 18) :
    sourceChannels[(physicalPositionBefore hs B T (sourceRootEvents K hs i)).source]? =
      some (sourceChannelAt i) := by
  have hi : (i : ℕ) < sourceChannels.length := by
    change (i : ℕ) < 18
    exact i.isLt
  simp only [physicalPositionBefore,
    eventsBefore_eq_at_event (sourceRootEvents_strictMono hs hf), List.getElem?_eq_getElem hi]
  rfl

/-- In the absence of a source event all source channels have their
incoming signs. -/
theorem physicalSource_readout_no_root {x : ℝ} (hx : ∀ i, sourceRootEvents K hs i ≠ x) :
    (fun c ↦ ofReal ((sourceAxis K c).eval x)) =
      sourceSigns (physicalPositionBefore hs B T x).source := by
  funext c
  exact sourceAxis_sign_of_no_root hs hf c x (fun j ↦ (hx (sourceEventIndex c j)).symm)

/-- At a source root only the indexed channel is zeroed. -/
theorem physicalSource_readout_at_root (i : Fin 18) :
    (fun c ↦ ofReal ((sourceAxis K c).eval (sourceRootEvents K hs i))) =
      sourceSignsAt (physicalPositionBefore hs B T (sourceRootEvents K hs i)).source
        (sourceChannelAt i) := by
  funext c
  simpa only [physicalPositionBefore,
    eventsBefore_eq_at_event (sourceRootEvents_strictMono hs hf), sourceSignsAt, eq_comm] using
    sourceAxis_sign_at_root hs hf i c

/-- The crossing level is the incoming cell plus one, and the
incoming cell has not yet reached the final reference quadrant. -/
theorem physicalReference_lookup (i : Fin B.rootCount) :
    let r := (physicalPositionBefore hs B T (B.rootEvent i)).reference
    r + 1 = B.rootLevel i ∧ r < (physicalPhaseWordKind (numeratorPoly D.weak)).lastCell := by
  obtain ⟨_, hfirst, hlast⟩ := physicalPhaseWordKind_geometry hs hf D B
  have hd := B.core_degree
  have hi := i.isLt
  unfold ReferencePhase.rootCount at hi
  simp only [physicalPositionBefore, eventsBefore_eq_at_event B.rootEvent_strictMono,
    ReferencePhase.rootLevel, hfirst]
  omega

private theorem reference_guard (i : Fin B.rootCount) :
    let p := physicalPositionBefore hs B T (B.rootEvent i)
    referenceFits ((quadrantSigns (p.reference + 1)).1 != (quadrantSigns p.reference).1)
      (quadrantSigns p.reference).1 (quadrantSigns p.reference).2 (sourceSigns p.source) = true := by
  let x := B.rootEvent i
  let p := physicalPositionBefore hs B T x
  let q := quadrantSigns p.reference
  let even := (quadrantSigns (p.reference + 1)).1 != q.1
  have hl := (physicalReference_lookup hs hf D T B i).1
  change p.reference + 1 = B.rootLevel i at hl
  have he : even = decide (B.rootLevel i % 2 = 1) := by
    unfold even q
    rw [quadrant_even_crossing, hl]
  have hread := B.reference_readout_at_root hs hf D T i
  change (ofReal ((comparisonEven (numeratorPoly D.weak)).eval x),
    ofReal ((comparisonOdd (numeratorPoly D.weak)).eval x)) =
    (if even then (.zero, q.2) else (q.1, .zero)) at hread
  change referenceFits even q.1 q.2 (sourceSigns p.source) = true
  by_cases hi : B.rootLevel i % 2 = 1
  · have hv : even = true := by simp [he, hi]
    have hsnd := congrArg Prod.snd hread
    simp only [hv, if_true, Prod.snd] at hsnd
    have ⟨h₃, h₅⟩ := odd_guard_of_even_event hs hf D (B.rootEvent_pos i)
      (Or.inl (B.even_axis_root i hi))
    change sourceSigns p.source 3 = _ at h₃
    change sourceSigns p.source 5 = _ at h₅
    simp [referenceFits, hv, h₃.trans hsnd, h₅.trans hsnd]
  · have hv : even = false := by simp [he, hi]
    have hfst := congrArg Prod.fst hread
    simp only [hv, Bool.false_eq_true, if_false, Prod.fst] at hfst
    have ⟨h₀, h₂⟩ := even_guard_of_odd_event hs hf D (B.rootEvent_pos i)
      (Or.inl (B.odd_axis_root i (by omega)))
    change sourceSigns p.source 0 = _ at h₀
    change sourceSigns p.source 2 = _ at h₂
    simp [referenceFits, hv, h₀.trans hfst, h₂.trans hfst]

/-- A source root off the reference boundaries satisfies the source
guard with the incoming reference quadrant. -/
theorem physicalSource_guard (i : Fin 18) (hR : ∀ j, sourceRootEvents K hs i ≠ B.rootEvent j) :
    let p := physicalPositionBefore hs B T (sourceRootEvents K hs i)
    sourceFits (sourceChannelAt i) (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
      (sourceSigns p.source) = true := by
  let p := physicalPositionBefore hs B T (sourceRootEvents K hs i)
  have h := B.reference_readout_of_no_root hs hf D T (sourceRootEvents_pos hs i) hR
  have hr := sourceEvent_root_guards hs hf D i
  change sourceFits (sourceChannelAt i) (quadrantSigns p.reference).1
    (quadrantSigns p.reference).2 (sourceSigns p.source) = true
  by_cases hi : (sourceChannelAt i : ℕ) < 3
  · have ⟨h₃, h₅⟩ := hr.1 hi
    have he : (sourceSigns p.source) 3 = (quadrantSigns p.reference).2 :=
      h₃.trans (congrArg Prod.snd h)
    have ho : (sourceSigns p.source) 5 = (quadrantSigns p.reference).2 :=
      h₅.trans (congrArg Prod.snd h)
    simp [sourceFits, referenceFits, hi, he, ho]
  · have ⟨h₀, h₂⟩ := hr.2 hi
    have he : (sourceSigns p.source) 0 = (quadrantSigns p.reference).1 :=
      h₀.trans (congrArg Prod.fst h)
    have ho : (sourceSigns p.source) 2 = (quadrantSigns p.reference).1 :=
      h₂.trans (congrArg Prod.fst h)
    simp [sourceFits, referenceFits, hi, he, ho]

omit hf in
private theorem compared_readout {x : ℝ} {q : EventSign × EventSign} {f : Fin 6 → EventSign}
    (hR : (ofReal ((comparisonEven (numeratorPoly D.weak)).eval x),
      ofReal ((comparisonOdd (numeratorPoly D.weak)).eval x)) = q)
    (hS : (fun c ↦ ofReal ((sourceAxis K c).eval x)) = f) (j : Fin 7) :
    (readComparisonSigns q.1 q.2 f none j).Reads
      ((comparisonPolynomial K (numeratorPoly D.weak) j).eval x) := by
  rw [← congrArg Prod.fst hR, ← congrArg Prod.snd hR, ← hS]
  exact comparisonPolynomial_readout K (numeratorPoly D.weak) x j

/-- A reference root unaccompanied by a source root gives a real
reference edge of the finite search. -/
theorem physicalEdge_reference (i : Fin B.rootCount)
    (hS : ∀ j, sourceRootEvents K hs j ≠ B.rootEvent i)
    (hC : ∀ j, T.wordEvent j ≠ B.rootEvent i) :
    ∃ e, PhysicalEdge hs D T B (B.rootEvent i) e := by
  let x := B.rootEvent i
  let p := physicalPositionBefore hs B T x
  let q := referenceBoundarySigns p.reference
  let f := sourceSigns p.source
  refine ⟨⟨.reference, {p with reference := p.reference + 1},
    readComparisonSigns q.1 q.2 f⟩, ?_, ?_, ?_⟩
  · exact sieveEdges_reference (physicalReference_lookup hs hf D T B i).2
      (reference_guard hs hf D T B i)
  · rw [physicalPositionThrough_eq_add hs hf D T B]
    dsimp only
    simp [x, p, hS, hC]
  · exact compared_readout D (B.reference_readout_at_root hs hf D T i)
      (physicalSource_readout_no_root hs hf D T B hS)

/-- An isolated source root gives a real source edge of the finite
search with precisely one zero source coordinate. -/
theorem physicalEdge_source (i : Fin 18)
    (hR : ∀ j, B.rootEvent j ≠ sourceRootEvents K hs i)
    (hC : ∀ j, T.wordEvent j ≠ sourceRootEvents K hs i) :
    ∃ e, PhysicalEdge hs D T B (sourceRootEvents K hs i) e := by
  let x := sourceRootEvents K hs i
  let p := physicalPositionBefore hs B T x
  let q := quadrantSigns p.reference
  let f := sourceSignsAt p.source (sourceChannelAt i)
  have hnr (j : Fin B.rootCount) : x ≠ B.rootEvent j := (hR j).symm
  refine ⟨⟨.source, {p with source := p.source + 1}, readComparisonSigns q.1 q.2 f⟩, ?_, ?_, ?_⟩
  · exact sieveEdges_source (physicalSource_lookup hs hf D T B i)
      (physicalSource_guard hs hf D T B i hnr)
  · rw [physicalPositionThrough_eq_add hs hf D T B]
    dsimp only
    simp [x, p, hR, hC]
  · exact compared_readout D (B.reference_readout_of_no_root hs hf D T (sourceRootEvents_pos hs i) hnr)
      (physicalSource_readout_at_root hs hf D T B i)

/-- A source and a reference root sharing a point give one finite edge
with both counts and both zero coordinates updated together. -/
theorem physicalEdge_sharedRoot (i : Fin B.rootCount) (j : Fin 18)
    (h : B.rootEvent i = sourceRootEvents K hs j) (hC : ∀ j, T.wordEvent j ≠ B.rootEvent i) :
    ∃ e, PhysicalEdge hs D T B (B.rootEvent i) e := by
  let x := B.rootEvent i
  let p := physicalPositionBefore hs B T x
  let q := referenceBoundarySigns p.reference
  let f := sourceSignsAt p.source (sourceChannelAt j)
  have hl := (physicalReference_lookup hs hf D T B i).1
  change p.reference + 1 = B.rootLevel i at hl
  have hp : ((quadrantSigns (p.reference + 1)).1 != (quadrantSigns p.reference).1) =
      decide ((sourceChannelAt j : ℕ) < 3) := by
    rw [quadrant_even_crossing, hl]
    have hiff := shared_root_same_parity hs hf D B i j h
    by_cases he : B.rootLevel i % 2 = 1
    · simp [he, hiff.mp he]
    · have hn : ¬ (sourceChannelAt j : ℕ) < 3 := fun hc ↦ he (hiff.mpr hc)
      simp [he, hn]
  have hh := reference_guard hs hf D T B i
  change referenceFits _ _ _ (sourceSigns p.source) = true at hh
  rw [hp] at hh
  have look : sourceChannels[p.source]? = some (sourceChannelAt j) := by
    simpa only [p, x, h] using physicalSource_lookup hs hf D T B j
  refine ⟨⟨.sharedRoot, {p with reference := p.reference + 1, source := p.source + 1},
    readComparisonSigns q.1 q.2 f⟩, ?_, ?_, ?_⟩
  · exact sieveEdges_sharedRoot look (physicalReference_lookup hs hf D T B i).2 hp hh
  · rw [physicalPositionThrough_eq_add hs hf D T B]
    dsimp only
    have hS : ∃ j, sourceRootEvents K hs j = B.rootEvent i := ⟨j, h.symm⟩
    simp [x, p, hS, hC]
  · have hread : (fun c ↦ ofReal ((sourceAxis K c).eval x)) = f := by
      simpa only [f, p, x, h] using physicalSource_readout_at_root hs hf D T B j
    exact compared_readout D (B.reference_readout_at_root hs hf D T i) hread

end

end SPR.N7
