import SPR.N7.DirectLastSpectra

/-!
# The same three lower odd roots and the reference odd pair

The five lower-odd rows keep their original denominator.
Their physical phase cells impose strict windows for all
three source roots, together with the two reference odd roots.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

/-- The true lower-odd source of the five-contact spectrum,
together with the common reference odd axis. -/
structure DirectLastSourceRoots {K : Box 7} {b : ℝ[X]} (Q : DirectLastSpectra K b) where
  g : ℝ
  z : ℝ
  f : ℝ
  u : ℝ
  v : ℝ
  gain : ℝ
  gain_pos : 0 < gain
  early : g ∈ Ioo (Q.x 0) (Q.x 1)
  middle : z ∈ Ioo (Q.x 4) (Q.x 5)
  late : Q.x 6 < f
  early_u : Q.x 1 < u
  u_middle : u < Q.p 1
  middle_v : Q.p 1 < v
  v_late : v < Q.x 4
  source_odd : oddEnd K false = sourceTriple g z f
  reference_odd : oddAxis b = C gain * ((X - C u) * (X - C v))

/-- The source-root windows, their provenance, and both upper jet locations. -/
theorem FiniteContactWitness.direct_last_source_positions {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    let hd := (infinity_reference_core_geometry hs hf D B hk).2.1
    ∃ (Q : DirectLastSpectra K B.core) (R : DirectLastSourceRoots Q),
      Q.x = (fun i ↦ T.frequency (directLastRow i) ^ 2) ∧
      Q.p = (axisRoots (by decide) B.monic hd B.hurwitz).even ∧
      R.u < Q.x 2 ∧ Q.x 2 < Q.p 1 ∧ Q.p 1 < Q.x 3 ∧ Q.x 3 < R.v := by
  obtain ⟨_, _, rows⟩ := T.direct_last_rows hs hf D B hk hword
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  obtain ⟨Q, hx, hOp⟩ := T.direct_last_spectra hs hf D B hk hword
  let R := axisRoots (by decide) B.monic hd B.hurwitz
  let F := sourceRoots hs (parityCorner_mem K false false)
  have ho (i : Fin 7) (j : Fin 3) (hi : directLastOdd i = false) :
      (2 * j.val + 2 ≤ directLastSourceCell i → F.odd j < Q.x i) ∧
        (directLastSourceCell i < 2 * j.val + 2 → Q.x i < F.odd j) := by
    let a := parityCorner K (directLastEven i) (directLastOdd i)
    have ha := parityCorner_mem K (directLastEven i) (directLastOdd i)
    have he : (sourceRoots hs ha).odd = F.odd := by
      apply oddRoots_eq_of_oddAxis_eq hs ha
      rw [oddAxis_parityCorner, oddAxis_parityCorner, hi]
    rw [← he, hx]
    exact septic_odd_root_cell ha.1 ha.2.1 (hs a ha) j (rows i).1 (rows i).2.2.1
  have hRo (i : Fin 7) (j : Fin 2) :
      (2 * j.val + 2 ≤ directLastReferenceCell i → R.odd j < Q.x i) ∧
        (directLastReferenceCell i < 2 * j.val + 2 → Q.x i < R.odd j) := by
    rw [hx]
    exact sextic_odd_root_cell B.monic hd B.hurwitz j (rows i).1 (rows i).2.1
  have hRef := sextic_axes_as_factors B.monic hd B.hurwitz
  have hS := septic_axes_as_triples (parityCorner_mem K false false).1
    (parityCorner_mem K false false).2.1 (hs _ (parityCorner_mem K false false))
  have hS' : oddEnd K false = sourceTriple (F.odd 0) (F.odd 1) (F.odd 2) := by
    rw [← oddAxis_parityCorner K false false]
    exact hS.2.2
  let L : DirectLastSourceRoots Q := by
    refine ⟨F.odd 0, F.odd 1, F.odd 2, R.odd 0, R.odd 1, B.core.coeff 5, hRef.1,
    ⟨(ho 0 0 (by decide)).2 (by decide), (ho 1 0 (by decide)).1 (by decide)⟩,
    ⟨(ho 4 1 (by decide)).2 (by decide), (ho 5 1 (by decide)).1 (by decide)⟩,
    (ho 6 2 (by decide)).2 (by decide), (hRo 1 0).2 (by decide), ?_, ?_,
    (hRo 4 1).1 (by decide), hS', ?_⟩
    · rw [hOp]
      exact R.odd_before_even 0 1 (by decide)
    · rw [hOp]
      exact R.even_before_odd 1 1 (by decide)
    · rw [show oddAxis B.core = _ from hRef.2.2]
      ring
  have hRe (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastReferenceCell i → R.even j < Q.x i) ∧
        (directLastReferenceCell i < 2 * j.val + 1 → Q.x i < R.even j) := by
    rw [hx]
    exact sextic_even_root_cell B.monic hd B.hurwitz j (rows i).1 (rows i).2.1
  refine ⟨Q, L, hx, hOp, ?_, ?_, ?_, ?_⟩
  · exact (hRo 2 0).1 (by decide)
  · rw [hOp]
    exact (hRe 2 1).2 (by decide)
  · rw [hOp]
    exact (hRe 3 1).1 (by decide)
  · exact (hRo 3 1).2 (by decide)

/-- The exact actual odd-root windows from the same seven
finite contact rows and fixed lower-odd denominator axis. -/
theorem FiniteContactWitness.direct_last_source_roots {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    ∃ Q : DirectLastSpectra K B.core, Nonempty (DirectLastSourceRoots Q) := by
  obtain ⟨Q, R, _⟩ := T.direct_last_source_positions hs hf D B hk hword
  exact ⟨Q, ⟨R⟩⟩

end SPR.N7
