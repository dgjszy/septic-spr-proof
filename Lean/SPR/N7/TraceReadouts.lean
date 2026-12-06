import SPR.N7.TracePositions
import SPR.N7.ContactReadout
import SPR.N7.ComparisonChangeCounts

/-!
# Readouts of the real trace using its finite positions

In a gap of the trace, its reference count is the lifted phase cell and
the eighteen-event count determines all six physical axes. At a
reference boundary the crossing coordinate alone is zero. These results
identify the real samples used in the sign-change witnesses.
-/

namespace SPR.N7

open Polynomial SPR.General EventSign

noncomputable section

/-- At a trace sample off reference roots the reference readout uses
exactly the quadrant of the search position. -/
theorem ReferencePhase.reference_readout_of_no_root {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {x : ℝ} (hx : 0 < x)
    (hroot : ∀ i, x ≠ B.rootEvent i) :
    let b := numeratorPoly D.weak
    (ofReal ((comparisonEven b).eval x), ofReal ((comparisonOdd b).eval x)) =
      quadrantSigns (physicalPositionBefore hs B T x).reference := by
  obtain ⟨_, hd, _, _, _⟩ := weakReference_properties hs D
  have hb : 2 ≤ (numeratorPoly D.weak).natDegree := by omega
  have hcell := B.openCell_of_no_root hb hx hroot
  have h := B.comparison_signs_on_cell (Real.sqrt_pos.mpr hx) hcell
  rw [Real.sq_sqrt hx.le, B.cell_eq_physicalPositionBefore hs hf D T hx hcell] at h
  exact h

/-- At a reference boundary, the finite state uses the signs of the
preceding quadrant with the crossing coordinate set to zero. -/
theorem ReferencePhase.reference_readout_at_root {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) (i : Fin B.rootCount) :
    let b := numeratorPoly D.weak
    let x := B.rootEvent i
    (ofReal ((comparisonEven b).eval x), ofReal ((comparisonOdd b).eval x)) =
      referenceBoundarySigns (physicalPositionBefore hs B T x).reference := by
  have h := B.comparison_signs_at_root i
  have hr : (physicalPositionBefore hs B T (B.rootEvent i)).reference = B.rootLevel i - 1 := by
    simp only [physicalPositionBefore, eventsBefore_eq_at_event B.rootEvent_strictMono,
      (physicalPhaseWordKind_geometry hs hf D B).2.1, ReferencePhase.rootLevel]
    omega
  dsimp only
  rwa [hr]

/-- A gap of the full trace has the ordinary comparison readout of
its finite position, in all seven channels. -/
theorem comparison_readout_open_trace {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {x : ℝ} (hx : 0 < x)
    (hn : x ∉ physicalTrace hs B T) (j : Fin 7) :
    let p := physicalPositionBefore hs B T x
    (readComparisonSigns (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
      (sourceSigns p.source) none j).Reads
      ((comparisonPolynomial K (numeratorPoly D.weak) j).eval x) := by
  have hnr (i : Fin B.rootCount) : x ≠ B.rootEvent i := by
    intro he
    apply hn
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩))))
  have hns (i : Fin 18) : x ≠ sourceRootEvents K hs i := by
    intro he
    apply hn
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩))))
  have hRef := B.reference_readout_of_no_root hs hf D T hx hnr
  have hSrc : (fun c ↦ ofReal ((sourceAxis K c).eval x)) =
      sourceSigns (physicalPositionBefore hs B T x).source := by
    funext c
    exact sourceAxis_sign_of_no_root hs hf c x (fun j ↦ hns (sourceEventIndex c j))
  have h := comparisonPolynomial_readout K (numeratorPoly D.weak) x j
  have hE := congrArg Prod.fst hRef
  have hO := congrArg Prod.snd hRef
  dsimp only at hE hO
  rw [hE, hO, hSrc] at h
  exact h

end

end SPR.N7
