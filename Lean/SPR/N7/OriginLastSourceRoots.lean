import SPR.N7.OriginLastSpectra

/-!
# The actual lower odd source in the reflected last zero-end word

The five lower-odd rows have one reflected lower odd axis.
Its leading multiplier is the original actual coefficient.
Both reference odd roots are read from the original reference
after the same reciprocal change of squared frequency.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

/-- The exact sources retain both the reflected odd leading gains. -/
structure OriginLastSourceRoots {K : Box 7} {b : ℝ[X]} (Q : OriginLastSpectra K b) where
  g : ℝ
  z : ℝ
  f : ℝ
  u : ℝ
  v : ℝ
  sourceGain : ℝ
  referenceGain : ℝ
  sourceGain_pos : 0 < sourceGain
  referenceGain_pos : 0 < referenceGain
  early : g ∈ Ioo (Q.x 0) (Q.x 1)
  middle : z ∈ Ioo (Q.x 4) (Q.x 5)
  late : Q.x 6 < f
  early_u : Q.x 1 < u
  u_middle : u < Q.p 1
  middle_v : Q.p 1 < v
  v_late : v < Q.x 4
  source_odd : oddAxis ((parityCorner K true false).reflect 7) =
    C sourceGain * sourceTriple g z f
  reference_odd : oddAxis (b.reflect 6) = C referenceGain * ((X - C u) * (X - C v))

/-- The source-root windows, their provenance, and both upper jet locations. -/
theorem FiniteContactWitness.origin_last_source_positions {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    let hd := (origin_reference_core_geometry hs hf D B hk).2.1
    ∃ (Q : OriginLastSpectra K B.core) (R : OriginLastSourceRoots Q),
      Q.x = (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹) ∧
      Q.p = (sexticReflectedAxisRoots B.monic hd B.hurwitz).even ∧
      R.u < Q.x 2 ∧ Q.x 2 < Q.p 1 ∧ Q.p 1 < Q.x 3 ∧ Q.x 3 < R.v := by
  obtain ⟨_, rows⟩ := T.origin_last_rows hs hf D B hk hword
  obtain ⟨_, hd, _⟩ := origin_reference_core_geometry hs hf D B hk
  obtain ⟨Q, hx, hOp⟩ := T.origin_last_spectra hs hf D B hk hword
  let P := parityCorner K true false
  have hp := parityCorner_mem K true false
  let F := septicReflectedAxisRoots hp.1 hp.2.1 (hs _ hp)
  let F₀ := axisRoots (by decide) hp.1 hp.2.1 (hs _ hp)
  let R := sexticReflectedAxisRoots B.monic hd B.hurwitz
  let R₀ := axisRoots (by decide) B.monic hd B.hurwitz
  have sc (i : Fin 7) : originLastSourceCell i ≤ 6 := by fin_cases i <;> decide
  have sc' (i : Fin 7) : 6 - originLastSourceCell i = directLastSourceCell i := by
    fin_cases i <;> decide
  have rc (i : Fin 7) : originLastReferenceCell i - 1 ≤ 5 := by fin_cases i <;> decide
  have rc' (i : Fin 7) : 5 - (originLastReferenceCell i - 1) = directLastReferenceCell i := by
    fin_cases i <;> decide
  have hOdd (i : Fin 7) (j : Fin 3) (hi : directLastOdd i = false) :
      (2 * j.val + 2 ≤ directLastSourceCell i → F.odd j < Q.x i) ∧
        (directLastSourceCell i < 2 * j.val + 2 → Q.x i < F.odd j) := by
    let a := originLastCorner K i
    have ha : K.Contains a := parityCorner_mem K (!directLastOdd i) (!directLastEven i)
    have hE : (sourceRoots hs ha).even = (sourceRoots hs hp).even := by
      apply evenRoots_eq_of_evenAxis_eq hs ha
      change evenAxis (parityCorner K (!directLastOdd i) (!directLastEven i)) = evenAxis P
      unfold P
      rw [evenAxis_parityCorner, evenAxis_parityCorner, hi]
      rfl
    have he : (septicReflectedAxisRoots ha.1 ha.2.1 (hs _ ha)).odd j = F.odd j := by
      change ((sourceRoots hs ha).even j.rev)⁻¹ = ((sourceRoots hs hp).even j.rev)⁻¹
      simp only [hE]
    rw [← sc', ← he, hx]
    exact (septic_reflected_cell_roots ha.1 ha.2.1 (hs _ ha) (sc i)
      (rows i).1 (rows i).2.2.1 j).2
  have hRo (i : Fin 7) (j : Fin 2) :
      (2 * j.val + 2 ≤ directLastReferenceCell i → R.odd j < Q.x i) ∧
        (directLastReferenceCell i < 2 * j.val + 2 → Q.x i < R.odd j) := by
    rw [← rc', hx]
    exact sextic_reflected_odd_root_cell B.monic hd B.hurwitz (rc i) (rows i).1 (rows i).2.1 j
  obtain ⟨_, hsg, _, hS⟩ := septic_reflected_axes_as_triples hp.1 hp.2.1 (hs _ hp)
  obtain ⟨_, hrg, _, hR⟩ := sextic_reflected_axes_as_factors B.monic hd B.hurwitz
  let L : OriginLastSourceRoots Q := by
    refine ⟨F.odd 0, F.odd 1, F.odd 2, R.odd 0, R.odd 1,
    P.coeff 6 * (F₀.even 0 * F₀.even 1 * F₀.even 2), B.core.coeff 5 * (R₀.odd 0 * R₀.odd 1),
    hsg, hrg, ⟨(hOdd 0 0 (by decide)).2 (by decide), (hOdd 1 0 (by decide)).1 (by decide)⟩,
    ⟨(hOdd 4 1 (by decide)).2 (by decide), (hOdd 5 1 (by decide)).1 (by decide)⟩,
    (hOdd 6 2 (by decide)).2 (by decide), (hRo 1 0).2 (by decide), ?_, ?_,
    (hRo 4 1).1 (by decide), hS, ?_⟩
    · rw [hOp]
      exact R.odd_before_even 0 1 (by decide)
    · rw [hOp]
      exact R.even_before_odd 1 1 (by decide)
    · rw [hR]
      change _ = C _ * ((X - C (R₀.odd 1)⁻¹) * (X - C (R₀.odd 0)⁻¹))
      ring
  have hRe (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastReferenceCell i → R.even j < Q.x i) ∧
        (directLastReferenceCell i < 2 * j.val + 1 → Q.x i < R.even j) := by
    rw [← rc', hx]
    exact sextic_reflected_even_root_cell B.monic hd B.hurwitz (rc i) (rows i).1 (rows i).2.1 j
  refine ⟨Q, L, hx, hOp, ?_, ?_, ?_, ?_⟩
  · exact (hRo 2 0).1 (by decide)
  · rw [hOp]
    exact (hRe 2 1).2 (by decide)
  · rw [hOp]
    exact (hRe 3 1).1 (by decide)
  · exact (hRo 3 1).2 (by decide)

/-- Actual reciprocal contact locations force all lower odd-root
windows, with no individual normalization of the reversed sources. -/
theorem FiniteContactWitness.origin_last_source_roots {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    ∃ Q : OriginLastSpectra K B.core, Nonempty (OriginLastSourceRoots Q) := by
  obtain ⟨Q, R, _⟩ := T.origin_last_source_positions hs hf D B hk hword
  exact ⟨Q, ⟨R⟩⟩

end SPR.N7
