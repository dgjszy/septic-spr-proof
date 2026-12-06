import SPR.N7.ReciprocalEndpointReference
import SPR.N7.TwoPoleEndpointPrice

/-!
# Reflected origin spectra

The common degree-seven reflection carries the original positive contacts
to reciprocal squared frequencies. Dividing out the original positive
scale leaves the same reflected sextic reference at every corner.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Reflecting the original weak numerator at the origin leaves a positive
multiple of the reflected degree-six reference core. -/
theorem origin_reference_reflect {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin) :
    (numeratorPoly D.weak).reflect 7 = C B.scale * B.core.reflect 6 := by
  obtain ⟨_, hdeg, hfac⟩ := origin_reference_core_geometry hs hf D B hk
  calc
    _ = (C B.scale * (X * B.core)).reflect 7 := congrArg (reflect 7) hfac
    _ = _ := by
      have hm := reflect_mul X B.core (by simp : (X : ℝ[X]).natDegree ≤ 1) hdeg.le
      change (X * B.core).reflect 7 = X.reflect 1 * B.core.reflect 6 at hm
      rw [reflect_C_mul, hm]
      simp

private theorem pairing_spectrum_scale_numerator {a b : ℝ[X]} (ha : a.natDegree ≤ 7)
    (hb : b.natDegree ≤ 7) (s t : ℝ) (ht : 0 ≤ t) :
    (pairingSpectrum 7 a (C s * b)).eval t = s * (pairingSpectrum 7 a b).eval t := by
  let w := Real.sqrt t
  have hw : w ^ 2 = t := Real.sq_sqrt ht
  rw [← hw, pairingSpectrum_eval_frequency ha ((natDegree_C_mul_le _ _).trans hb),
    pairingSpectrum_eval_frequency ha hb]
  simp [Segment.pairing, Segment.value, eval₂_mul, eval₂_C, Complex.mul_re, Complex.mul_im]
  ring

/-- For positive squared frequencies the normalized reflected spectrum
equals the reflected original spectrum after multiplying by the original scale. -/
theorem origin_reflected_spectrum_eval {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    {a : ℝ[X]} (ha : K.Contains a) {t : ℝ} (ht : 0 < t) :
    B.scale * (pairingSpectrum 7 (a.reflect 7) (B.core.reflect 6)).eval t =
        t ^ 7 * (pairingSpectrum 7 a (numeratorPoly D.weak)).eval t⁻¹ := by
  have hag : (a.reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl ha.2.1.le)
  have hdeg := (origin_reference_core_geometry hs hf D B hk).2.1
  have hbg : (B.core.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hdeg.trans_le (by decide)))
  rw [← pairing_spectrum_scale_numerator hag hbg B.scale t ht.le,
    ← origin_reference_reflect hs hf D B hk]
  exact pairingSpectrum_reflect_seven_eval ha.2.1.le (natDegree_numeratorPoly_le _) ht

/-- The reflected normalized spectrum retains positivity at zero and weak
nonnegativity throughout the closed squared-frequency half-axis. -/
theorem origin_reflected_spectrum_nonneg {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    {a : ℝ[X]} (ha : K.Contains a) :
    let Q := pairingSpectrum 7 (a.reflect 7) (B.core.reflect 6)
    0 < Q.eval 0 ∧ ∀ t, 0 ≤ t → 0 ≤ Q.eval t := by
  let Q := pairingSpectrum 7 (a.reflect 7) (B.core.reflect 6)
  have hdeg := (origin_reference_core_geometry hs hf D B hk).2.1
  have h0 : Q.eval 0 = 1 := by
    have hag : (a.reflect 7).natDegree ≤ 7 :=
      natDegree_reflect_le.trans (max_le le_rfl ha.2.1.le)
    have hbg : (B.core.reflect 6).natDegree ≤ 7 :=
      natDegree_reflect_le.trans (max_le (by decide) (hdeg.trans_le (by decide)))
    have ha7 : a.coeff 7 = 1 := ha.2.1 ▸ ha.1.coeff_natDegree
    have hb6 : B.core.coeff 6 = 1 := hdeg ▸ B.monic.coeff_natDegree
    rw [septic_spectrum_axes_of_degree hag hbg le_rfl, zero_mul, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    norm_num [coeff_evenAxis, coeff_reflect, revAt_zero, ha7, hb6]
  refine ⟨h0 ▸ zero_lt_one, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [h0]
    exact zero_le_one
  let w := Real.sqrt t⁻¹
  have hp := (weakReference_properties hs D).2.2.2.1 a ha w
  change 0 ≤ (Segment.value (numeratorPoly D.weak) (axis w) / Segment.value a (axis w)).re at hp
  rw [axis, Segment.real_ratio] at hp
  have hnorm : 0 < Complex.normSq (Segment.value a (axis w)) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha) (by simp [axis]))
  have hh : 0 ≤ Segment.pairing a (numeratorPoly D.weak) w := by
    simpa only [zero_mul] using (le_div_iff₀ hnorm).mp hp
  rw [← pairingSpectrum_eval_frequency ha.2.1.le (natDegree_numeratorPoly_le _) w,
    show w ^ 2 = t⁻¹ from Real.sq_sqrt (inv_nonneg.mpr ht.le)] at hh
  have h := origin_reflected_spectrum_eval hs hf D B hk ha ht
  have hscaled : 0 ≤ B.scale * Q.eval t := by
    change 0 ≤ B.scale * (pairingSpectrum 7 (a.reflect 7) (B.core.reflect 6)).eval t
    rw [h]
    exact mul_nonneg (pow_nonneg ht.le _) hh
  exact nonneg_of_mul_nonneg_right hscaled B.scale_pos

/-- The reflected normalized spectrum vanishes at a reciprocal actual
positive contact of an origin certificate. -/
theorem FiniteContactWitness.origin_reflected_spectrum_zero {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (B : ReferencePhase (numeratorPoly D.weak)) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    (pairingSpectrum 7 ((T.denominator i).reflect 7) (B.core.reflect 6)).eval
      (((T.frequency i) ^ 2)⁻¹) = 0 := by
  obtain ⟨hw, _, _, hphys⟩ := T.physical i hi
  obtain ⟨he, ho⟩ := physical_height_axes hw.ne' hphys
  have hpair := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  simp only [mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hpair
  have h := origin_reflected_spectrum_eval hs hf D B hk (T.member i)
    (inv_pos.mpr (sq_pos_of_pos hw))
  rw [inv_inv, pairingSpectrum_eval_frequency (T.member i).2.1.le (natDegree_numeratorPoly_le _),
    hpair, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left B.scale_pos.ne'

/-- For a reflected source and reference, the sixth coefficient is the
difference of the actual even and odd amplitudes used by the one-end chart. -/
theorem twoPole_spectrum_shape_of_axis_factors {a b : ℝ[X]}
    (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 6)
    {s r S Z r₁ r₂ r₃ c₁ c₂ f₁ f₂ f₃ i₁ i₂ i₃ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hS : 0 < S) (hZ : 0 < Z)
    (hBe : evenAxis b = C s * sourceTriple r₁ r₂ r₃)
    (hBo : oddAxis b = C r * ((C c₁ - X) * (C c₂ - X)))
    (hFe : evenAxis a = C S * sourceTriple f₁ f₂ f₃)
    (hFo : oddAxis a = C Z * sourceTriple i₁ i₂ i₃) :
    (pairingSpectrum 7 a b).natDegree ≤ 6 ∧
      (pairingSpectrum 7 a b).coeff 6 = s * S - r * Z := by
  have hQ : pairingSpectrum 7 a b =
      (C (s * S) * sourceTriple r₁ r₂ r₃) * sourceTriple f₁ f₂ f₃ +
        twoPoleReference c₁ c₂ * (C (r * Z) * sourceTriple i₁ i₂ i₃) := by
    rw [septic_spectrum_axes_eq ha (hb.trans (by decide : 6 ≤ 7)), hBe, hBo, hFe, hFo,
      twoPoleReference, C_mul, C_mul]
    ring
  have hdeg (x y z : ℝ) : (sourceTriple x y z).natDegree = 3 := by
    rw [sourceTriple_factors, natDegree_C_mul (by rw [sourceTriple_lc]; norm_num),
      nodeProduct_degree, Fintype.card_fin]
  have hcon (x y z k : ℝ) (hk : 0 < k) : (C k * sourceTriple x y z).natDegree = 3 := by
    rw [natDegree_C_mul hk.ne', hdeg]
  have hlead (x y z k : ℝ) : (C k * sourceTriple x y z).leadingCoeff = -k := by
    rw [leadingCoeff_mul, leadingCoeff_C, sourceTriple_lc, mul_neg_one]
  rw [hQ]
  exact twoPole_spectrum_degree_and_coeff (hcon _ _ _ _ (mul_pos hs hS)) (hdeg _ _ _)
    (hcon _ _ _ _ (mul_pos hr hZ)) (hlead _ _ _ _) (sourceTriple_lc _ _ _) (hlead _ _ _ _)

end SPR.N7
