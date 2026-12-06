import SPR.N7.OriginLastRows
import SPR.N7.LastWordSaturation
import SPR.N7.ReciprocalEndpointReference

/-!
# The actual reflected five lower spectra at the final zero-end word

There is a common reflected lower odd axis, with its genuine
original leading amplitude. Its two even branches have exactly
the original reciprocal width, which vanishes at the origin.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The true lower odd endpoint after reflection, with the actual
reflected reference scale retained. -/
noncomputable def originLastSpectrum (K : Box 7) (b : ℝ[X]) (e : Bool) : ℝ[X] :=
  pairingSpectrum 7 ((parityCorner K true (!e)).reflect 7) (b.reflect 6)

/-- The width coefficients of the true reflected even gap. -/
theorem reciprocalEvenWidth_readout (K : Box 7) :
    (reciprocalEvenWidth K).natDegree ≤ 3 ∧
      (∀ i, 0 ≤ (reciprocalEvenWidth K).coeff i) ∧ (reciprocalEvenWidth K).coeff 0 = 0 := by
  unfold reciprocalEvenWidth
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl ((oddWidth_degree K).trans (by decide))),
    fun i ↦ ?_, ?_⟩
  · rw [coeff_reflect]
    exact oddWidth_coeff_nonneg K _
  · rw [coeff_reflect, revAt_zero]
    exact coeff_eq_zero_of_natDegree_lt ((oddWidth_degree K).trans_lt (by decide))

/-- The two reflected spectra retain the same original even width and
the exact reflected even reference. -/
theorem originLastSpectrum_difference (K : Box 7) {b : ℝ[X]} (hb : b.natDegree ≤ 6) :
    originLastSpectrum K b true - originLastSpectrum K b false =
      evenAxis (b.reflect 6) * reciprocalEvenWidth K := by
  have hB : (b.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hb.trans (by decide)))
  have hA (o : Bool) : ((parityCorner K true o).reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K true o).2.1.le)
  obtain ⟨hodd, heven⟩ := reciprocal_corner_even_gap K true
  simp only [originLastSpectrum, Bool.not_true, Bool.not_false]
  rw [septic_spectrum_axes_eq (hA false) hB, septic_spectrum_axes_eq (hA true) hB]
  rw [hodd, ← heven]
  ring

/-- Five actual contact factors and the three actual reference roots
of a single reflected original zero-end certificate. -/
structure OriginLastSpectra (K : Box 7) (b : ℝ[X]) where
  p : Fin 3 → ℝ
  x : Fin 7 → ℝ
  x_pos : ∀ i, 0 < x i
  x_order : StrictMono x
  p_order : StrictMono p
  p_pos : 0 < p 0
  p_first : p 0 < x 0
  first_p : x 1 < p 1
  p_second : p 1 < x 4
  second_p : x 5 < p 2
  p_last : p 2 < x 6
  H : ℝ[X]
  gain : ℝ
  scale : ℝ
  gain_pos : 0 < gain
  scale_pos : 0 < scale
  residual_degree : H.natDegree ≤ 2
  residual_pos_zero : 0 < H.eval 0
  residual_nonneg : ∀ t ≥ 0, 0 ≤ H.eval t
  reference : evenAxis (b.reflect 6) = C scale * sourceTriple (p 0) (p 1) (p 2)
  upper_factor : originLastSpectrum K b true =
    C gain * (((X - C (x 0)) * (X - C (x 1))) * (X - C (x 6))) ^ 2
  lower_factor : originLastSpectrum K b false = ((X - C (x 4)) * (X - C (x 5))) ^ 2 * H

/-- Saturation uses the same five rows and reciprocal positions,
without any normalization that changes an individual source. -/
theorem FiniteContactWitness.origin_last_spectra {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    let hd := (origin_reference_core_geometry hs hf D B hk).2.1
    ∃ Q : OriginLastSpectra K B.core,
      Q.x = (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹) ∧
      Q.p = (sexticReflectedAxisRoots B.monic hd B.hurwitz).even := by
  obtain ⟨ho, rows⟩ := T.origin_last_rows hs hf D B hk hword
  obtain ⟨_, hd, _⟩ := origin_reference_core_geometry hs hf D B hk
  let x (i : Fin 7) := ((T.frequency (originLastRow i)) ^ 2)⁻¹
  let R := sexticReflectedAxisRoots B.monic hd B.hurwitz
  let R₀ := axisRoots (by decide) B.monic hd B.hurwitz
  let Q := originLastSpectrum K B.core
  have hx (i : Fin 7) : 0 < x i := inv_pos.mpr (sq_pos_of_pos (rows i).1)
  have hQp (e : Bool) : 0 < (Q e).eval 0 ∧ ∀ t, 0 ≤ t → 0 ≤ (Q e).eval t :=
    origin_reflected_spectrum_nonneg hs hf D B hk (parityCorner_mem K true (!e))
  have hQd (e : Bool) : (Q e).natDegree ≤ 6 := by
    have ha : ((parityCorner K true (!e)).reflect 7).natDegree ≤ 7 :=
      natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K true (!e)).2.1.le)
    have hb : (B.core.reflect 6).natDegree ≤ 6 :=
      natDegree_reflect_le.trans (max_le le_rfl hd.le)
    exact (infinity_spectrum_degree_and_coeff ha hb).1
  have hcontact (i : Fin 7) (hio : directLastOdd i = false) :
      (Q (directLastEven i)).eval (x i) = 0 := by
    have hz := (rows i).2.2.2.2
    simpa only [originLastCorner, hio, Bool.not_false, Q, originLastSpectrum, x] using hz
  obtain ⟨γ, hγ, hupper⟩ := lastWord_three_contact_factor (hQd true) (hQp true).1
    (hQp true).2 (hx 0) (ho (show (0 : Fin 7) < 1 by decide))
    (ho (show (1 : Fin 7) < 6 by decide)) (hcontact 0 (by decide))
    (hcontact 1 (by decide)) (hcontact 6 (by decide))
  obtain ⟨H, _, hHd, hHpos, hHn, hlower⟩ :=
    weak_spectrum_two_contact_residual (hQp false).1 (hQp false).2 (hx 4)
      (ho (show (4 : Fin 7) < 5 by decide)) (hcontact 4 (by decide)) (hcontact 5 (by decide))
  have hHdeg : H.natDegree ≤ 2 := by have h := hQd false; omega
  obtain ⟨hscale, _, hBe, _⟩ := sextic_reflected_axes_as_factors B.monic hd B.hurwitz
  have rc (i : Fin 7) : originLastReferenceCell i - 1 ≤ 5 := by fin_cases i <;> decide
  have rc' (i : Fin 7) : 5 - (originLastReferenceCell i - 1) = directLastReferenceCell i := by
    fin_cases i <;> decide
  have rEven (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastReferenceCell i → R.even j < x i) ∧
        (directLastReferenceCell i < 2 * j.val + 1 → x i < R.even j) := by
    rw [← rc']
    exact sextic_reflected_even_root_cell B.monic hd B.hurwitz (rc i) (rows i).1 (rows i).2.1 j
  exact ⟨⟨R.even, x, hx, ho, R.even_order, R.even_pos 0, (rEven 0 0).1 (by decide),
    (rEven 1 1).2 (by decide), (rEven 4 1).1 (by decide), (rEven 5 2).2 (by decide),
    (rEven 6 2).1 (by decide), H, γ, R₀.even 0 * R₀.even 1 * R₀.even 2, hγ, hscale,
    hHdeg, hHpos, hHn, hBe, hupper, hlower⟩, rfl, rfl⟩

end SPR.N7
