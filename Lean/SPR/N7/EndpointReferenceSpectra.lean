import SPR.N7.InteriorWordGeometry
import SPR.N7.ReciprocalCornerSpectra

/-!
# Endpoint reference spectra

At infinity the degree-six Hurwitz core is a positive rescaling of
the weak numerator. Its squared-frequency spectrum keeps every
finite contact and has degree at most six, with an explicit sixth coefficient.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Away from the origin, the positive normalization of a reference
scales its pairing with every source by the same factor. -/
theorem ReferencePhase.pairing_of_no_origin {b : ℝ[X]} (B : ReferencePhase b)
    (hor : B.origin = false) (a : ℝ[X]) (w : ℝ) :
    Segment.pairing a b w = B.scale * Segment.pairing a B.core w := by
  have hfactor : b = C B.scale * B.core := by simpa [hor] using B.factor
  calc
    _ = Segment.pairing a (C B.scale * B.core) w :=
      congrArg (fun p ↦ Segment.pairing a p w) hfactor
    _ = _ := by
      simp [Segment.pairing, Segment.value, eval₂_mul, eval₂_C, Complex.mul_re, Complex.mul_im]
      ring

/-- The normalized reference at infinity is weak on the closed half-axis. -/
theorem infinity_core_spectrum_nonneg {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    {a : ℝ[X]} (ha : K.Contains a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (pairingSpectrum 7 a B.core).eval t := by
  let w := Real.sqrt t
  obtain ⟨hor, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hp := (weakReference_properties hs D).2.2.2.1 a ha w
  change 0 ≤ (Segment.value (numeratorPoly D.weak) (axis w) / Segment.value a (axis w)).re at hp
  rw [axis, Segment.real_ratio] at hp
  have hnorm : 0 < Complex.normSq (Segment.value a (axis w)) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha) (by simp [axis]))
  have hh : 0 ≤ Segment.pairing a (numeratorPoly D.weak) w := by
    simpa only [zero_mul] using (le_div_iff₀ hnorm).mp hp
  rw [B.pairing_of_no_origin hor] at hh
  have hspec := pairingSpectrum_eval_frequency ha.2.1.le (hd.trans_le (by decide : 6 ≤ 7)) w
  rw [show w ^ 2 = t from Real.sq_sqrt ht] at hspec
  rw [hspec]
  exact nonneg_of_mul_nonneg_right hh B.scale_pos

/-- Every original finite row of the infinity certificate remains a zero
after the common positive normalization. -/
theorem FiniteContactWitness.infinity_core_spectrum_zero {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (B : ReferencePhase (numeratorPoly D.weak)) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    (pairingSpectrum 7 (T.denominator i) B.core).eval ((T.frequency i) ^ 2) = 0 := by
  obtain ⟨hor, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  obtain ⟨hw, _, _, hphys⟩ := T.physical i hi
  obtain ⟨he, ho⟩ := physical_height_axes hw.ne' hphys
  have hpair := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  simp only [mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hpair
  rw [B.pairing_of_no_origin hor] at hpair
  rw [pairingSpectrum_eval_frequency (T.member i).2.1.le (hd.trans_le (by decide : 6 ≤ 7))]
  exact (mul_eq_zero.mp hpair).resolve_left B.scale_pos.ne'

/-- The squared-frequency spectrum is the sum of the two parity products. -/
theorem septic_spectrum_axes_eq {a b : ℝ[X]} (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 7) :
    pairingSpectrum 7 a b = evenAxis b * evenAxis a + X * (oddAxis b * oddAxis a) := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ici_infinite (0 : ℝ)).mono
  intro t ht
  change (pairingSpectrum 7 a b).eval t =
    (evenAxis b * evenAxis a + X * (oddAxis b * oddAxis a)).eval t
  rw [septic_spectrum_axes_of_degree ha hb ht]
  simp only [eval_add, eval_mul, eval_X]
  ring

/-- In an infinity chart both parity products have degree at most six.
The sixth coefficient records the difference of the actual leading scales
even if those scales cancel. -/
theorem infinity_spectrum_degree_and_coeff {a b : ℝ[X]}
    (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 6) :
    (pairingSpectrum 7 a b).natDegree ≤ 6 ∧
      (pairingSpectrum 7 a b).coeff 6 = b.coeff 6 * a.coeff 6 - b.coeff 5 * a.coeff 7 := by
  have hea : (evenAxis a).natDegree ≤ 3 := evenAxis_degree_le ha
  have heb : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le hb
  have hoa : (oddAxis a).natDegree ≤ 3 := oddAxis_degree_le ha
  have hob : (oddAxis b).natDegree ≤ 2 := oddAxis_degree_le hb
  rw [septic_spectrum_axes_eq ha (hb.trans (by decide : 6 ≤ 7))]
  constructor
  · apply natDegree_add_le_of_degree_le
    · have h := natDegree_mul_le (p := evenAxis b) (q := evenAxis a)
      omega
    · have h₁ := natDegree_mul_le (p := oddAxis b) (q := oddAxis a)
      have h₂ := natDegree_mul_le (p := (X : ℝ[X])) (q := oddAxis b * oddAxis a)
      rw [natDegree_X] at h₂
      omega
  · rw [coeff_add]
    change (evenAxis b * evenAxis a).coeff (3 + 3) +
      (X * (oddAxis b * oddAxis a)).coeff ((2 + 3) + 1) = _
    rw [coeff_X_mul, coeff_mul_add_eq_of_natDegree_le heb hea,
      coeff_mul_add_eq_of_natDegree_le hob hoa, coeff_evenAxis, coeff_evenAxis,
      coeff_oddAxis, coeff_oddAxis]
    norm_num
    ring

/-- The monic sextic has a unit even triple and an odd pair scaled by
the positive fifth coefficient. -/
theorem sextic_axes_as_factors {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 6)
    (hs : IsHurwitz a) :
    let R := axisRoots (by decide) hm hd hs
    0 < a.coeff 5 ∧
      evenAxis a = sourceTriple (R.even 0) (R.even 1) (R.even 2) ∧
      oddAxis a = C (a.coeff 5) * ((C (R.odd 0) - X) * (C (R.odd 1) - X)) := by
  let R := axisRoots (by decide) hm hd hs
  have he : (evenAxis a).natDegree = 3 := by rw [evenAxis_degree hm hs, hd]
  have ho : (oddAxis a).natDegree = 2 := by rw [oddAxis_degree hm hs (by omega), hd]
  have h₆ : a.coeff 6 = 1 := hd ▸ hm.coeff_natDegree
  have hel : (evenAxis a).leadingCoeff = -1 := by
    rw [leadingCoeff, he, coeff_evenAxis]
    norm_num [h₆]
  have hol : (oddAxis a).leadingCoeff = a.coeff 5 := by
    rw [leadingCoeff, ho, coeff_oddAxis]
    norm_num
  refine ⟨Hurwitz.hurwitz_coeff_pos hs (by rw [hm.leadingCoeff]; exact zero_lt_one) 5 (by omega),
    ?_, ?_⟩
  · rw [R.even_factor, hel, sourceTriple_factors, sourceTriple_lc]
    rfl
  · rw [R.odd_factor, hol, Fin.prod_univ_two]
    change C (a.coeff 5) * ((X - C (R.odd 0)) * (X - C (R.odd 1))) = _
    ring

/-- For the sextic reference a phase cell locates any of its three even roots. -/
theorem sextic_even_root_cell {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 6)
    (hs : IsHurwitz a) (i : Fin 3) {w : ℝ} (hw : 0 < w) {r : ℕ}
    (hcell : InPhaseCell r (rootPhase a w)) :
    let x := (axisRoots (by decide) hm hd hs).even i
    (2 * i.val + 1 ≤ r → x < w ^ 2) ∧ (r < 2 * i.val + 1 → w ^ 2 < x) :=
  phase_root_cell_order hs (by omega) ((axisRoots (by decide) hm hd hs).even_pos i) hw
    (axisRoots_even_phase (by decide) hm hd hs i) hcell

/-- For the sextic reference a phase cell locates either of its two odd roots. -/
theorem sextic_odd_root_cell {a : ℝ[X]} (hm : a.Monic) (hd : a.natDegree = 6)
    (hs : IsHurwitz a) (i : Fin 2) {w : ℝ} (hw : 0 < w) {r : ℕ}
    (hcell : InPhaseCell r (rootPhase a w)) :
    let x := (axisRoots (by decide) hm hd hs).odd i
    (2 * i.val + 2 ≤ r → x < w ^ 2) ∧ (r < 2 * i.val + 2 → w ^ 2 < x) :=
  phase_root_cell_order hs (by omega) ((axisRoots (by decide) hm hd hs).odd_pos i) hw
    (axisRoots_odd_phase (by decide) hm hd hs i) hcell

end SPR.N7
