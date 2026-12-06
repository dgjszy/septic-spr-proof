import SPR.N7.PhysicalContactCorners
import SPR.General.PairingContacts
import SPR.General.WideBoxes.BandTails

/-!
# Normalized spectra for actual all-interior contacts

The all-interior physical type has a degree-seven monic Hurwitz core.
Passing from the weak numerator to that core only divides each pairing
by one positive scalar, so every original contact remains a zero.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- For all-interior certificates, the normalized reference has degree seven
and its pairings differ from those of the original weak numerator by its scale. -/
theorem interior_reference_pairing {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior) :
    B.core.natDegree = 7 ∧ ∀ a : ℝ[X], ∀ w : ℝ,
      Segment.pairing a (numeratorPoly D.weak) w = B.scale * Segment.pairing a B.core w := by
  have hgeom := physicalPhaseWordKind_geometry hs hf D B
  dsimp only at hgeom
  rw [hk] at hgeom
  have hor : B.origin = false := by
    cases h : B.origin
    · rfl
    · have hc := hgeom.2.1
      simp [h, PhaseWordKind.firstCell] at hc
  have hbdeg : (numeratorPoly D.weak).natDegree = 7 := by
    simpa [PhaseWordKind.lastCell] using hgeom.2.2.symm
  have hdeg : B.core.natDegree = 7 := by
    simpa only [hor, Bool.false_eq_true, if_false, add_zero, hbdeg] using B.core_degree
  have hfactor : numeratorPoly D.weak = C B.scale * B.core := by
    simpa only [hor, Bool.false_eq_true, if_false] using B.factor
  refine ⟨hdeg, fun a w ↦ ?_⟩
  calc
    _ = Segment.pairing a (C B.scale * B.core) w :=
      congrArg (fun p ↦ Segment.pairing a p w) hfactor
    _ = _ := by
      simp [Segment.pairing, Segment.value, eval₂_mul, eval₂_C, Complex.mul_re, Complex.mul_im]
      ring

/-- Each normalized interior spectrum is weakly nonnegative on the entire
closed squared-frequency half-axis. -/
theorem interior_core_spectrum_nonneg {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    {a : ℝ[X]} (ha : K.Contains a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (pairingSpectrum 7 a B.core).eval t := by
  let w := Real.sqrt t
  obtain ⟨hdeg, hscale⟩ := interior_reference_pairing hs hf D B hk
  have hp := (weakReference_properties hs D).2.2.2.1 a ha w
  change 0 ≤ (Segment.value (numeratorPoly D.weak) (axis w) / Segment.value a (axis w)).re at hp
  rw [axis, Segment.real_ratio] at hp
  have hnorm : 0 < Complex.normSq (Segment.value a (axis w)) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha) (by simp [axis]))
  have hh : 0 ≤ Segment.pairing a (numeratorPoly D.weak) w := by
    simpa only [zero_mul] using (le_div_iff₀ hnorm).mp hp
  rw [hscale a w] at hh
  have hspec := pairingSpectrum_eval_frequency ha.2.1.le hdeg.le w
  rw [show w ^ 2 = t from Real.sq_sqrt ht] at hspec
  rw [hspec]
  exact nonneg_of_mul_nonneg_right hh B.scale_pos

/-- Every original finite row remains a zero of its normalized spectrum. -/
theorem FiniteContactWitness.interior_core_spectrum_zero {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (B : ReferencePhase (numeratorPoly D.weak)) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    (pairingSpectrum 7 (T.denominator i) B.core).eval ((T.frequency i) ^ 2) = 0 := by
  obtain ⟨hdeg, hscale⟩ := interior_reference_pairing hs hf D B hk
  obtain ⟨hw, _, _, hphys⟩ := T.physical i hi
  obtain ⟨he, ho⟩ := physical_height_axes hw.ne' hphys
  have hpair := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  simp only [mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hpair
  rw [hscale] at hpair
  rw [pairingSpectrum_eval_frequency (T.member i).2.1.le hdeg.le]
  exact (mul_eq_zero.mp hpair).resolve_left B.scale_pos.ne'

private theorem coefficient_of_interior_spectrum (a b : ℝ[X]) {k : ℕ} (hk : k < 8) :
    (pairingSpectrum 7 a b).coeff k = WideBoxes.pairingCoeff a b k := by
  simp [pairingSpectrum, coeff_sum, coeff_C_mul, coeff_X_pow, Finset.mem_range.mpr hk]

/-- For an all-interior certificate every original denominator gives a
monic normalized spectrum of degree seven, with positive value at zero. -/
theorem interior_core_spectrum_shape {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    {a : ℝ[X]} (ha : K.Contains a) :
    let S := pairingSpectrum 7 a B.core
    S.Monic ∧ S.natDegree = 7 ∧ 0 < S.eval 0 := by
  let S := pairingSpectrum 7 a B.core
  have hbdeg := (interior_reference_pairing hs hf D B hk).1
  have ha₇ : a.coeff 7 = 1 := ha.2.1 ▸ ha.1.coeff_natDegree
  have hb₇ : B.core.coeff 7 = 1 := by
    simpa only [hbdeg] using B.monic.coeff_natDegree
  have h₇ : S.coeff 7 = 1 := by
    change (pairingSpectrum 7 a B.core).coeff 7 = 1
    rw [coefficient_of_interior_spectrum a B.core (by decide : 7 < 8),
      WideBoxes.pairingCoeff_at_top ha.2.1.le hbdeg.le, ha₇, hb₇, one_mul]
  have hdeg : S.natDegree = 7 :=
    natDegree_eq_of_le_of_coeff_ne_zero (pairingSpectrum_degree_le 7 a B.core)
      (h₇.trans_ne one_ne_zero)
  have ha₀ := Hurwitz.hurwitz_coeff_pos (hs a ha)
    (by simpa only [ha.1.leadingCoeff] using (zero_lt_one : (0 : ℝ) < 1)) 0 (Nat.zero_le _)
  have hb₀ := Hurwitz.hurwitz_coeff_pos B.hurwitz
    (by simpa only [B.monic.leadingCoeff] using (zero_lt_one : (0 : ℝ) < 1)) 0 (Nat.zero_le _)
  refine ⟨?_, hdeg, ?_⟩
  · change S.leadingCoeff = 1
    rwa [← coeff_natDegree, hdeg]
  · change 0 < (pairingSpectrum 7 a B.core).eval 0
    rw [← coeff_zero_eq_eval_zero, coefficient_of_interior_spectrum a B.core (by decide : 0 < 8),
      WideBoxes.pairingCoeff_at_zero]
    exact mul_pos hb₀ ha₀

end SPR.N7
