import SPR.N7.InteriorCornerSpectra

/-!
# Phase cells of the original eight positive rows

An interior word uses all eight original rows. Its entries determine the
reference cells and the actual corners. The first height determines every
source cell through the alternating height identity.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Every original row of the interior certificate is a positive-frequency row. -/
theorem interior_word_row_mem {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior) (i : Fin 8) :
    i ∈ finiteContactIndices (numeratorPoly D.weak) := by
  have h := (physicalPhaseWordKind_geometry hs hf D B).1
  rw [hk] at h
  rw [h]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext (Nat.zero_add _)⟩

/-- Each finite row gives both actual phase cells, the positive frequency
and its ordinary corner. The phase of the weak numerator retains its
origin shift, and the row index retains the profile's endpoint offset. -/
theorem FiniteContactWitness.word_row_geometry {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (j : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows)
    {r s : ℕ} (hr : (T.phaseWord B)[j.val]? = some r)
    (hsource : (s : ℤ) = sourceCellPrediction T.firstHeightPositive j.val r) :
    let i := (physicalPhaseWordKind (numeratorPoly D.weak)).rowIndex j
    0 < T.frequency i ∧ InPhaseCell r (B.angle (T.frequency i)) ∧
      InPhaseCell s (rootPhase (T.denominator i) (T.frequency i)) ∧
      T.denominator i = parityCorner K (quadrantEvenNegative r) (quadrantOddNegative r) := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  let i := k.rowIndex j
  have hmem : ∀ q : Fin k.rows, k.rowIndex q ∈ finiteContactIndices (numeratorPoly D.weak) := by
    intro q
    rw [(physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have hi := hmem j
  have hphase := T.phase_cells hs hf D B hi
  have hentry : (T.phaseWord B)[j.val]? = some (phaseCell (B.angle (T.frequency i))) := by
    change (List.ofFn (fun q : Fin k.rows ↦
      phaseCell (B.angle (T.frequency (k.rowIndex q)))))[j.val]? = _
    rw [List.getElem?_ofFn, dif_pos (show j.val < k.rows from j.isLt)]
  have hr' := Option.some.inj (hentry.symm.trans hr)
  have hheight := height_sign_alternates (fun q ↦ (T.physical _ (hmem q)).2.2.1) j
  change (T.firstHeightPositive == (j.val % 2 == 0)) = decide (0 < T.height i) at hheight
  have hs' : phaseCell (rootPhase (T.denominator i) (T.frequency i)) = s := by
    have hh := hphase.2.2.2.2.2
    rw [hr'] at hh
    unfold sourceCellPrediction at hsource
    rw [hheight] at hsource
    dsimp only [i] at hh hsource ⊢
    by_cases hpos : 0 < T.height (k.rowIndex j)
    · simp only [hpos, if_true, decide_true] at hh hsource
      omega
    · simp only [hpos, if_false, decide_false, Bool.false_eq_true] at hh hsource
      omega
  have href := hphase.1
  have hden := hphase.2.1
  have hcorner := T.phase_corner hs hf D B hi
  dsimp only at href hden hcorner
  rw [hr'] at href
  rw [hs'] at hden
  rw [hr'] at hcorner
  exact ⟨(T.physical i hi).1, href, hden, hcorner⟩

/-- On the interior profile the row offset and the reference phase shift
both vanish. -/
theorem FiniteContactWitness.interior_word_row_geometry {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (i : Fin 8) {r s : ℕ} (hr : (T.phaseWord B)[i.val]? = some r)
    (hsource : (s : ℤ) = sourceCellPrediction T.firstHeightPositive i.val r) :
    0 < T.frequency i ∧ InPhaseCell r (rootPhase B.core (T.frequency i)) ∧
      InPhaseCell s (rootPhase (T.denominator i) (T.frequency i)) ∧
      T.denominator i = parityCorner K (quadrantEvenNegative r) (quadrantOddNegative r) := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  let j : Fin k.rows := ⟨i, by rw [show k = .interior from hk]; exact i.isLt⟩
  have hj : k.rowIndex j = i := by
    apply Fin.ext
    change k.offset + i.val = i.val
    simp [show k = .interior from hk, PhaseWordKind.offset]
  have hor : B.origin = false := by
    have hc := (physicalPhaseWordKind_geometry hs hf D B).2.1
    rw [hk] at hc
    cases h : B.origin <;> simp [h, PhaseWordKind.firstCell] at hc ⊢
  have hgeometry := T.word_row_geometry hs hf D B j hr hsource
  change 0 < T.frequency (k.rowIndex j) ∧ InPhaseCell r (B.angle (T.frequency (k.rowIndex j))) ∧
    InPhaseCell s (rootPhase (T.denominator (k.rowIndex j)) (T.frequency (k.rowIndex j))) ∧
    T.denominator (k.rowIndex j) = parityCorner K (quadrantEvenNegative r) (quadrantOddNegative r)
    at hgeometry
  simpa only [hj, ReferencePhase.angle, hor, Bool.false_eq_true, if_false, add_zero] using hgeometry

/-- With an infinity contact the weak polynomial is a positive multiple
of its degree-six Hurwitz core. -/
theorem infinity_reference_core_geometry {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity) :
    B.origin = false ∧ B.core.natDegree = 6 ∧ numeratorPoly D.weak = C B.scale * B.core := by
  obtain ⟨_, hfirst, hlast⟩ := physicalPhaseWordKind_geometry hs hf D B
  rw [hk] at hfirst hlast
  have hor : B.origin = false := by
    cases h : B.origin <;> simp [h, PhaseWordKind.firstCell] at hfirst ⊢
  have hfac : numeratorPoly D.weak = C B.scale * B.core := by simpa [hor] using B.factor
  change 6 = (numeratorPoly D.weak).natDegree at hlast
  rw [hfac, natDegree_C_mul B.scale_pos.ne'] at hlast
  exact ⟨hor, hlast.symm, hfac⟩

/-- With an origin contact the weak polynomial has the origin factor
and a degree-six Hurwitz core, with the same positive scale. -/
theorem origin_reference_core_geometry {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin) :
    B.origin = true ∧ B.core.natDegree = 6 ∧ numeratorPoly D.weak = C B.scale * (X * B.core) := by
  obtain ⟨_, hfirst, hlast⟩ := physicalPhaseWordKind_geometry hs hf D B
  rw [hk] at hfirst hlast
  have hor : B.origin = true := by
    cases h : B.origin <;> simp [h, PhaseWordKind.firstCell] at hfirst ⊢
  have hfac : numeratorPoly D.weak = C B.scale * (X * B.core) := by simpa [hor] using B.factor
  change 7 = (numeratorPoly D.weak).natDegree at hlast
  rw [hfac, natDegree_C_mul B.scale_pos.ne', natDegree_mul X_ne_zero B.monic.ne_zero,
    natDegree_X] at hlast
  exact ⟨hor, by omega, hfac⟩

end

end SPR.N7
