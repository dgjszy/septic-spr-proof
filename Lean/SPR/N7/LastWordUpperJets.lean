import SPR.N7.DirectLastSpectra
import SPR.N7.OriginLastSpectra
import SPR.General.PairingContacts

/-!
# The two actual upper contact jets at the last endpoint layouts

The selected odd coefficient ends differ by the true ordinary width.
The same original two positive-frequency rows give both vanishing
spectra and vanishing derivatives. The origin branch uses one common
reflection of all original sources and the weak reference.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- A nonnegative spectrum touching zero at an interior point has
vanishing first derivative at that same contact. -/
theorem lastWord_spectrum_derivative_zero {P : ℝ[X]} {t : ℝ} (ht : 0 < t)
    (hP : ∀ u ≥ 0, 0 ≤ P.eval u) (hz : P.eval t = 0) :
    P.derivative.eval t = 0 := by
  obtain ⟨Q, hQ⟩ := sq_dvd_of_nonnegative_contact ht hP hz
  rw [hQ]
  simp [derivative_mul, derivative_pow]

/-- Change only the odd endpoint of the actual direct corner. -/
noncomputable def directLastUpperSpectrum (K : Box 7) (b : ℝ[X]) (e : Bool) : ℝ[X] :=
  pairingSpectrum 7 (parityCorner K e true) b

/-- The two exact spectra differ by the original odd width. -/
theorem directLastUpperSpectrum_eq (K : Box 7) {b : ℝ[X]} (hb : b.natDegree ≤ 7) (e : Bool) :
    directLastUpperSpectrum K b e = directLastSpectrum K b e + X * (oddAxis b * oddWidth K) := by
  have ha (o : Bool) : (parityCorner K e o).natDegree ≤ 7 := (parityCorner_mem K e o).2.1.le
  unfold directLastUpperSpectrum directLastSpectrum
  rw [septic_spectrum_axes_eq (ha true) hb, septic_spectrum_axes_eq (ha false) hb,
    evenAxis_parityCorner, evenAxis_parityCorner, oddAxis_parityCorner, oddAxis_parityCorner]
  have ho : oddWidth K = oddEnd K true - oddEnd K false := by
    apply Polynomial.funext
    intro t
    rw [eval_sub, eval_oddEnd_sub_oddEnd]
  rw [ho]
  ring

/-- The two upper direct spectra have the actual zero and derivative
at their respective original positions. -/
theorem FiniteContactWitness.direct_last_upper_jets {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    let t := fun j ↦ T.frequency (directLastRow j) ^ 2
    (directLastUpperSpectrum K B.core true).eval (t 2) = 0 ∧
    (directLastUpperSpectrum K B.core true).derivative.eval (t 2) = 0 ∧
    (directLastUpperSpectrum K B.core false).eval (t 3) = 0 ∧
    (directLastUpperSpectrum K B.core false).derivative.eval (t 3) = 0 := by
  let t (j : Fin 7) := T.frequency (directLastRow j) ^ 2
  obtain ⟨_, _, rows⟩ := T.direct_last_rows hs hf D B hk hword
  have hmem (i : Fin 7) : directLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hn (e : Bool) : ∀ u ≥ 0, 0 ≤ (directLastUpperSpectrum K B.core e).eval u := by
    intro u hu
    exact infinity_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K e true) hu
  have hb : (directLastUpperSpectrum K B.core true).eval (t 2) = 0 := by
    have h := T.infinity_core_spectrum_zero hs hf D B hk (hmem 2)
    rw [(rows 2).2.2.2] at h
    exact h
  have hc : (directLastUpperSpectrum K B.core false).eval (t 3) = 0 := by
    have h := T.infinity_core_spectrum_zero hs hf D B hk (hmem 3)
    rw [(rows 3).2.2.2] at h
    exact h
  exact ⟨hb, lastWord_spectrum_derivative_zero (sq_pos_of_pos (rows 2).1) (hn true) hb,
    hc, lastWord_spectrum_derivative_zero (sq_pos_of_pos (rows 3).1) (hn false) hc⟩

/-- The same fixed original reciprocal source, at the upper reflected odd end. -/
noncomputable def originLastUpperSpectrum (K : Box 7) (b : ℝ[X]) (e : Bool) : ℝ[X] :=
  pairingSpectrum 7 ((parityCorner K false (!e)).reflect 7) (b.reflect 6)

/-- Reflection retains the full cubic ordinary odd gap without
normalizing the leading amplitude of individual denominators. -/
theorem originLastUpperSpectrum_eq (K : Box 7) {b : ℝ[X]} (hb : b.natDegree ≤ 6) (e : Bool) :
    originLastUpperSpectrum K b e =
      originLastSpectrum K b e + X * (oddAxis (b.reflect 6) * reciprocalOddWidth K) := by
  let a := parityCorner K false (!e)
  let d := parityCorner K true (!e)
  have hA := (parityCorner_mem K false (!e)).2.1.le
  have hD := (parityCorner_mem K true (!e)).2.1.le
  have ha : (a.reflect 7).natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hA)
  have hd : (d.reflect 7).natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hD)
  have hr : (b.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide : 6 ≤ 7) (hb.trans (by decide)))
  have hE : evenAxis (a.reflect 7) = evenAxis (d.reflect 7) := by
    rw [(axes_reflect_seven hA).1, (axes_reflect_seven hD).1]
    rw [oddAxis_parityCorner, oddAxis_parityCorner]
  have hO : oddAxis (a.reflect 7) - oddAxis (d.reflect 7) = reciprocalOddWidth K := by
    rw [(axes_reflect_seven hA).2, (axes_reflect_seven hD).2]
    rw [evenAxis_parityCorner, evenAxis_parityCorner, neg_sub_neg, ← reflect_sub, reciprocalOddWidth]
    congr 1
    apply Polynomial.funext
    intro t
    rw [eval_sub, eval_evenEnd_sub_evenEnd]
  change pairingSpectrum 7 (a.reflect 7) (b.reflect 6) =
    pairingSpectrum 7 (d.reflect 7) (b.reflect 6) + _
  rw [septic_spectrum_axes_eq ha hr, septic_spectrum_axes_eq hd hr, hE, ← hO]
  ring

/-- Both reflected upper jets remain at the same two reciprocal positions. -/
theorem FiniteContactWitness.origin_last_upper_jets {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    let t := fun j ↦ ((T.frequency (originLastRow j)) ^ 2)⁻¹
    (originLastUpperSpectrum K B.core true).eval (t 2) = 0 ∧
    (originLastUpperSpectrum K B.core true).derivative.eval (t 2) = 0 ∧
    (originLastUpperSpectrum K B.core false).eval (t 3) = 0 ∧
    (originLastUpperSpectrum K B.core false).derivative.eval (t 3) = 0 := by
  let t (j : Fin 7) := ((T.frequency (originLastRow j)) ^ 2)⁻¹
  obtain ⟨_, rows⟩ := T.origin_last_rows hs hf D B hk hword
  have hn (e : Bool) : ∀ u ≥ 0, 0 ≤ (originLastUpperSpectrum K B.core e).eval u := by
    intro u hu
    exact (origin_reflected_spectrum_nonneg hs hf D B hk (parityCorner_mem K false (!e))).2 u hu
  have hb : (originLastUpperSpectrum K B.core true).eval (t 2) = 0 := (rows 2).2.2.2.2
  have hc : (originLastUpperSpectrum K B.core false).eval (t 3) = 0 := (rows 3).2.2.2.2
  exact ⟨hb, lastWord_spectrum_derivative_zero (inv_pos.mpr (sq_pos_of_pos (rows 2).1)) (hn true) hb,
    hc, lastWord_spectrum_derivative_zero (inv_pos.mpr (sq_pos_of_pos (rows 3).1)) (hn false) hc⟩

end SPR.N7
