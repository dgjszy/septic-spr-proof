import SPR.N7.BalancedRootCharts
import SPR.N7.InteriorWordGeometry
import SPR.N7.ReciprocalCornerSpectra

/-!
# The original balanced word 22334455

All rows come from the original box. The common degree-seven reflection
reverses their order and interlaces the reciprocal roots. The reflected
odd width retains the original cubic even width, and the corner spectra
retain their actual leading coefficients.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private theorem interior_reflected_spectrum_shape {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    {p : ℝ[X]} (hp : K.Contains p) :
    let Q := pairingSpectrum 7 (p.reflect 7) (B.core.reflect 7)
    Q.natDegree = 7 ∧ 0 < Q.leadingCoeff ∧ 0 < Q.eval 0 ∧ ∀ t, 0 ≤ t → 0 ≤ Q.eval t := by
  have hB := (interior_reference_pairing hs hf D B hk).1
  obtain ⟨hm, hd, h₀⟩ := interior_core_spectrum_shape hs hf D B hk hp
  dsimp only
  rw [pairingSpectrum_reflect_seven hp.2.1.le hB.le]
  exact reflected_septic_spectrum_shape hm hd h₀ (fun _ ht ↦ interior_core_spectrum_nonneg hs hf D B hk hp ht)

set_option maxHeartbeats 1700000 in
/-- An interior certificate with negative first height cannot read `22334455`. -/
theorem reciprocal_balanced_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = false)
    (hword : T.phaseWord B = [2, 2, 3, 3, 4, 4, 5, 5]) : False := by
  let rc : Fin 8 → ℕ := ![5, 5, 4, 4, 3, 3, 2, 2]
  let sc : Fin 8 → ℕ := ![6, 4, 5, 3, 4, 2, 3, 1]
  let ev : Fin 8 → Bool := ![true, true, false, false, false, false, true, true]
  let od : Fin 8 → Bool := ![false, false, false, false, true, true, true, true]
  let w (i : Fin 8) := T.frequency i.rev
  let x (i : Fin 8) := ((w i)^2)⁻¹
  have rows (i : Fin 8) : 0 < w i ∧ InPhaseCell (rc i) (rootPhase B.core (w i)) ∧
      InPhaseCell (sc i) (rootPhase (parityCorner K (ev i) (od i)) (w i)) ∧
      T.denominator i.rev = parityCorner K (ev i) (od i) := by
    have hr : (T.phaseWord B)[i.rev.val]? = some (rc i) := by rw [hword]; fin_cases i <;> rfl
    have hp : (sc i : ℤ) = sourceCellPrediction T.firstHeightPositive i.rev.val (rc i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk i.rev hr hp
    have he : quadrantEvenNegative (rc i) = ev i := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rc i) = od i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
  have hrle (i : Fin 8) : rc i ≤ 6 := by fin_cases i <;> decide
  have hsle (i : Fin 8) : sc i ≤ 6 := by fin_cases i <;> decide
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := septicReflectedAxisRoots B.monic hcore B.hurwitz
  let H₀ := parityCorner K false false
  let L₀ := parityCorner K true false
  let E₀ := parityCorner K false true
  let J₀ := parityCorner K true true
  have hH := parityCorner_mem K false false
  have hL := parityCorner_mem K true false
  have hE := parityCorner_mem K false true
  have hJ := parityCorner_mem K true true
  let F := septicReflectedAxisRoots hH.1 hH.2.1 (hs _ hH)
  let E := septicReflectedAxisRoots hE.1 hE.2.1 (hs _ hE)
  let J := septicReflectedAxisRoots hJ.1 hJ.2.1 (hs _ hJ)
  have hEOdd : E.odd = F.odd := by
    have he : (sourceRoots hs hE).even = (sourceRoots hs hH).even := by
      apply evenRoots_eq_of_evenAxis_eq hs hE
      rw [evenAxis_parityCorner, evenAxis_parityCorner]
    funext j
    change ((sourceRoots hs hE).even j.rev)⁻¹ = ((sourceRoots hs hH).even j.rev)⁻¹
    rw [he]
  have rEven (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 1 ≤ 6 - rc i → R.even j < x i) ∧
        (6 - rc i < 2 * j.val + 1 → x i < R.even j) :=
    (septic_reflected_cell_roots B.monic hcore B.hurwitz (hrle i) (rows i).1 (rows i).2.1 j).1
  have rOdd (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 2 ≤ 6 - rc i → R.odd j < x i) ∧
        (6 - rc i < 2 * j.val + 2 → x i < R.odd j) :=
    (septic_reflected_cell_roots B.monic hcore B.hurwitz (hrle i) (rows i).1 (rows i).2.1 j).2
  have sEven (i : Fin 8) (j : Fin 3) (ho : od i = false) :
      (2 * j.val + 1 ≤ 6 - sc i → F.even j < x i) ∧
        (6 - sc i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K (ev i) (od i)
    have ho' : (sourceRoots hs hc).odd = (sourceRoots hs hH).odd := by
      apply oddRoots_eq_of_oddAxis_eq hs hc
      rw [oddAxis_parityCorner, oddAxis_parityCorner, ho]
    have he : (septicReflectedAxisRoots hc.1 hc.2.1 (hs _ hc)).even j = F.even j := by
      change ((sourceRoots hs hc).odd j.rev)⁻¹ = ((sourceRoots hs hH).odd j.rev)⁻¹
      rw [ho']
    rw [← he]
    exact (septic_reflected_cell_roots hc.1 hc.2.1 (hs _ hc) (hsle i) (rows i).1 (rows i).2.2.1 j).1
  have sOdd (i : Fin 8) (j : Fin 3) (he : ev i = false) :
      (2 * j.val + 2 ≤ 6 - sc i → F.odd j < x i) ∧
        (6 - sc i < 2 * j.val + 2 → x i < F.odd j) := by
    have hc := parityCorner_mem K (ev i) (od i)
    have he' : (sourceRoots hs hc).even = (sourceRoots hs hH).even := by
      apply evenRoots_eq_of_evenAxis_eq hs hc
      rw [evenAxis_parityCorner, evenAxis_parityCorner, he]
    have ho : (septicReflectedAxisRoots hc.1 hc.2.1 (hs _ hc)).odd j = F.odd j := by
      change ((sourceRoots hs hc).even j.rev)⁻¹ = ((sourceRoots hs hH).even j.rev)⁻¹
      rw [he']
    rw [← ho]
    exact (septic_reflected_cell_roots hc.1 hc.2.1 (hs _ hc) (hsle i) (rows i).1 (rows i).2.2.1 j).2
  let P := B.core.reflect 7
  let H := H₀.reflect 7
  let A := L₀.reflect 7
  let N := E₀.reflect 7
  let Q := pairingSpectrum 7 H P
  let L := pairingSpectrum 7 A P
  let M := pairingSpectrum 7 N P
  let U := evenAxis N
  let W := reciprocalEvenWidth K
  have hPdeg : P.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hcore.le)
  have hHdeg : H.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hH.2.1.le)
  have hAdeg : A.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hL.2.1.le)
  have hNdeg : N.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hE.2.1.le)
  obtain ⟨hQdeg, hQlead, hQ₀, hnQ⟩ := interior_reflected_spectrum_shape hs hf D B hk hH
  obtain ⟨_, _, _, hnL⟩ := interior_reflected_spectrum_shape hs hf D B hk hL
  obtain ⟨_, _, _, hnM⟩ := interior_reflected_spectrum_shape hs hf D B hk hE
  have hcontact (i : Fin 8) :
      (pairingSpectrum 7 ((parityCorner K (ev i) (od i)).reflect 7) P).eval (x i) = 0 := by
    have hz := T.interior_core_spectrum_zero hs hf D B hk
      (interior_word_row_mem hs hf D B hk i.rev)
    rw [(rows i).2.2.2] at hz
    have hx : 0 < ((w i)^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (rows i).1)
    change (pairingSpectrum 7 ((parityCorner K (ev i) (od i)).reflect 7)
      (B.core.reflect 7)).eval ((w i)^2)⁻¹ = 0
    rw [pairingSpectrum_reflect_seven_eval (parityCorner_mem K (ev i) (od i)).2.1.le hcore.le hx,
      inv_inv]
    exact mul_eq_zero_of_right _ hz
  let R₀ := axisRoots (by decide) B.monic hcore B.hurwitz
  let F₀ := sourceRoots hs hH
  let J₁ := sourceRoots hs hJ
  let E₁ := sourceRoots hs hE
  let r := B.core.coeff 6 * (R₀.even 0 * R₀.even 1 * R₀.even 2)
  let s := R₀.odd 0 * R₀.odd 1 * R₀.odd 2
  let Z := H₀.coeff 6 * (F₀.even 0 * F₀.even 1 * F₀.even 2)
  let S := F₀.odd 0 * F₀.odd 1 * F₀.odd 2
  let V := C r * reciprocalOddWidth K
  obtain ⟨hs₀, hr₀, hBe, hBo⟩ := septic_reflected_axes_as_triples B.monic hcore B.hurwitz
  obtain ⟨hS₀, hZ₀, hFe, hFo⟩ := septic_reflected_axes_as_triples hH.1 hH.2.1 (hs _ hH)
  change evenAxis P = C s * sourceTriple (R.even 0) (R.even 1) (R.even 2) at hBe
  change oddAxis P = C r * sourceTriple (R.odd 0) (R.odd 1) (R.odd 2) at hBo
  change evenAxis H = C S * sourceTriple (F.even 0) (F.even 1) (F.even 2) at hFe
  change oddAxis H = C Z * sourceTriple (F.odd 0) (F.odd 1) (F.odd 2) at hFo
  have hQeval (t : ℝ) (ht : 0 ≤ t) : Q.eval t =
      (evenAxis P).eval t * (evenAxis H).eval t + t * (oddAxis P).eval t * (oddAxis H).eval t :=
    septic_spectrum_axes_of_degree hHdeg hPdeg ht
  have hAe : evenAxis H = evenAxis A := (reciprocal_corner_axes K).1
  have hAodd : oddAxis H - oddAxis A = reciprocalOddWidth K := (reciprocal_corner_axes K).2
  have hNo : oddAxis H = oddAxis N := (reciprocal_corner_even_gap K false).1
  have hNe : evenAxis H - evenAxis N = W := (reciprocal_corner_even_gap K false).2
  have hMeval (t : ℝ) (ht : 0 ≤ t) : M.eval t =
      (evenAxis P).eval t * U.eval t + t * (oddAxis P).eval t * (oddAxis H).eval t := by
    change (pairingSpectrum 7 N P).eval t = _
    rw [septic_spectrum_axes_of_degree hNdeg hPdeg ht, ← hNo]
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t +
      (referenceQuartic (R.odd 0) (R.odd 1) (R.odd 2)).eval t * V.eval t := by
    have hd := congrArg (eval t) hAodd
    rw [eval_sub] at hd
    change Q.eval t = (pairingSpectrum 7 A P).eval t + _
    rw [hQeval t ht, septic_spectrum_axes_of_degree hAdeg hPdeg ht, hAe, hBo,
      referenceQuartic_eval, eval_mul, eval_C, sourceTriple_eval]
    change _ = _ + (t * (R.odd 0 - t) * (R.odd 1 - t) * (R.odd 2 - t)) * (C r * reciprocalOddWidth K).eval t
    rw [eval_mul, eval_C, ← hd]
    ring
  have hep (t : ℝ) (ht : 0 ≤ t) : Q.eval t = M.eval t + (evenAxis P).eval t * W.eval t := by
    have hd := congrArg (eval t) hNe
    rw [eval_sub] at hd
    rw [hQeval t ht, hMeval t ht, ← hd]
    change _ = (evenAxis P).eval t * (evenAxis N).eval t + _ + _
    ring
  have hVdeg : V.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (reciprocalOddWidth_degree K)
  have hV (j : ℕ) : 0 ≤ V.coeff j := by
    change 0 ≤ (C r * reciprocalOddWidth K).coeff j
    rw [coeff_C_mul]
    exact mul_nonneg hr₀.le (reciprocalOddWidth_coeff_nonneg K j)
  have hVp (t : ℝ) (ht : 0 < t) : 0 < V.eval t := by
    change 0 < (C r * reciprocalOddWidth K).eval t
    rw [eval_mul, eval_C]
    exact mul_pos hr₀ (reciprocalOddWidth_pos hs hf ht)
  obtain ⟨hEs, _, hEe, _⟩ := septic_reflected_axes_as_triples hE.1 hE.2.1 (hs _ hE)
  obtain ⟨hJs, _, hJe, _⟩ := septic_reflected_axes_as_triples hJ.1 hJ.2.1 (hs _ hJ)
  change evenAxis N = C (E₁.odd 0 * E₁.odd 1 * E₁.odd 2) *
    sourceTriple (E.even 0) (E.even 1) (E.even 2) at hEe
  change evenAxis (J₀.reflect 7) = C (J₁.odd 0 * J₁.odd 1 * J₁.odd 2) *
    sourceTriple (J.even 0) (J.even 1) (J.even 2) at hJe
  have hU₀ : 0 < U.eval 0 := by
    change 0 < (evenAxis N).eval 0
    rw [hEe, eval_mul, eval_C, sourceTriple_eval]
    simpa only [sub_zero] using mul_pos hEs (mul_pos (mul_pos (E.even_pos 0) (E.even_pos 1)) (E.even_pos 2))
  have hUk : 0 < U.eval (F.odd 1) := by
    rw [← hEOdd]
    exact middle_odd_eval_even_pos E hEs hEe
  have hUj : 0 < U.eval (J.odd 1) := by
    have he : evenAxis N = evenAxis (J₀.reflect 7) := by
      rw [(axes_reflect_seven hE.2.1.le).1, (axes_reflect_seven hJ.2.1.le).1,
        oddAxis_parityCorner, oddAxis_parityCorner]
    change 0 < (evenAxis N).eval (J.odd 1)
    rw [he]
    exact middle_odd_eval_even_pos J hJs hJe
  have hcj : R.odd 1 < J.odd 1 := ((rOdd 6 1).1 (by decide)).trans
    ((septic_reflected_cell_roots hJ.1 hJ.2.1 (hs _ hJ) (hsle 6) (rows 6).1 (rows 6).2.2.1 1).2.2
      (by decide))
  have hjr : J.odd 1 < R.even 2 :=
    ((septic_reflected_cell_roots hJ.1 hJ.2.1 (hs _ hJ) (hsle 7) (rows 7).1 (rows 7).2.2.1 1).2.1
      (by decide)).trans ((rEven 7 2).2 (by decide))
  exact balanced_exclusion_of_root_charts R F hs₀ hr₀ hS₀ hZ₀ hBe hBo hFe hFo
    ((rEven 0 0).1 (by decide)) ((sEven 0 0 (by decide)).2 (by decide))
    ((sEven 1 0 (by decide)).1 (by decide)) ((rOdd 1 0).2 (by decide)) ((rOdd 2 0).1 (by decide))
    ((sEven 2 1 (by decide)).2 (by decide)) ((sEven 3 1 (by decide)).1 (by decide))
    ((rEven 3 1).2 (by decide)) ((sOdd 2 0 (by decide)).2 (by decide))
    ((sOdd 3 0 (by decide)).1 (by decide)) ((rEven 4 1).1 (by decide))
    ((sOdd 4 1 (by decide)).2 (by decide)) ((sOdd 5 1 (by decide)).1 (by decide))
    ((rOdd 5 1).2 (by decide)) hcj hjr hQlead hQdeg hQ₀ (hcontact 0) (hcontact 1)
    (hcontact 2) (hcontact 3) (hcontact 4) (hcontact 5) hnQ hnL hnM hQeval hMeval hdiff hep
    hVdeg hV hVp (fun _ ht ↦ reciprocalEvenWidth_pos hs hf ht) (evenAxis_degree_le hNdeg) hU₀ hUk hUj

end

end SPR.N7
