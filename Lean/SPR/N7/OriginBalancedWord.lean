import SPR.N7.OriginReciprocalSpectra
import SPR.N7.TwoPoleRootCharts

/-!
# The original origin word 2334455

The origin mass leaves seven original finite rows. Their reciprocal
coordinates use the reflected degree-six reference and the actual reversed
corner axes, including the cubic odd width.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1700000 in
-- Reading all reciprocal phase cells and actual corner equalities uses one proof.
/-- The original origin certificate cannot read `2334455`. -/
theorem origin_balanced_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B = [2, 3, 3, 4, 4, 5, 5]) : False := by
  let rc : Fin 7 → ℕ := ![5, 5, 4, 4, 3, 3, 2]
  let sc : Fin 7 → ℕ := ![6, 4, 5, 3, 4, 2, 3]
  let ev : Fin 7 → Bool := ![true, true, false, false, false, false, true]
  let od : Fin 7 → Bool := ![false, false, false, false, true, true, true]
  let kind := physicalPhaseWordKind (numeratorPoly D.weak)
  let atWord (i : Fin 7) : Fin kind.rows :=
    ⟨i.rev, by rw [show kind = .origin from hk]; exact i.rev.isLt⟩
  let row (i : Fin 7) : Fin 8 := i.rev.succ
  have row_eq (i : Fin 7) : kind.rowIndex (atWord i) = row i := by
    apply Fin.ext
    change kind.offset + i.rev.val = i.rev.val + 1
    simp [show kind = .origin from hk, PhaseWordKind.offset, Nat.add_comm]
  have row_mem (i : Fin 7) : row i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [← row_eq, (physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (atWord i))
  have hfirst : T.firstHeightPositive = true :=
    decide_eq_true ((T.first_height_at_endpoint hs hf D B).1 hk)
  obtain ⟨hor, hcore, _⟩ := origin_reference_core_geometry hs hf D B hk
  let w (i : Fin 7) := T.frequency (row i)
  let x (i : Fin 7) := ((w i) ^ 2)⁻¹
  have rows (i : Fin 7) : 0 < w i ∧ InPhaseCell (rc i - 1) (rootPhase B.core (w i)) ∧
      InPhaseCell (sc i) (rootPhase (parityCorner K (ev i) (od i)) (w i)) ∧
      T.denominator (row i) = parityCorner K (ev i) (od i) := by
    have hr : (T.phaseWord B)[i.rev.val]? = some (rc i) := by rw [hword]; fin_cases i <;> rfl
    have hp : (sc i : ℤ) = sourceCellPrediction T.firstHeightPositive i.rev.val (rc i) := by
      rw [hfirst]
      fin_cases i <;> decide +kernel
    have hh := T.word_row_geometry hs hf D B (atWord i) hr hp
    change 0 < T.frequency (kind.rowIndex (atWord i)) ∧
      InPhaseCell (rc i) (B.angle (T.frequency (kind.rowIndex (atWord i)))) ∧
      InPhaseCell (sc i) (rootPhase (T.denominator (kind.rowIndex (atWord i)))
        (T.frequency (kind.rowIndex (atWord i)))) ∧
      T.denominator (kind.rowIndex (atWord i)) =
        parityCorner K (quadrantEvenNegative (rc i)) (quadrantOddNegative (rc i)) at hh
    rw [row_eq] at hh
    obtain ⟨hw, href, hden, hc⟩ := hh
    have hrc : 1 ≤ rc i := by fin_cases i <;> decide
    have hcast : ((rc i - 1 : ℕ) : ℝ) + 1 = rc i := by exact_mod_cast Nat.sub_add_cancel hrc
    have hlevel : ((rc i - 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 2 =
        (rc i : ℝ) * (Real.pi / 2) := by
      rw [← hcast]
      ring
    have hupper : (((rc i - 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) + Real.pi / 2 =
        ((rc i : ℝ) + 1) * (Real.pi / 2) := by
      rw [hcast]
      ring
    unfold ReferencePhase.angle at href
    simp only [hor, if_true] at href
    have hpure : InPhaseCell (rc i - 1) (rootPhase B.core (w i)) := by
      refine ⟨?_, ?_⟩
      · have hlo := href.1
        rw [← hlevel] at hlo
        exact lt_of_add_lt_add_right hlo
      · have hup := href.2
        rw [← hupper] at hup
        exact lt_of_add_lt_add_right hup
    have he : quadrantEvenNegative (rc i) = ev i := by fin_cases i <;> decide +kernel
    have ho : quadrantOddNegative (rc i) = od i := by fin_cases i <;> decide +kernel
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, hpure, hden, hc⟩
  have hrle (i : Fin 7) : rc i ≤ 6 := by fin_cases i <;> decide
  have hsle (i : Fin 7) : sc i ≤ 6 := by fin_cases i <;> decide
  let R := sexticReflectedAxisRoots B.monic hcore B.hurwitz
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
  have hr₀ (i : Fin 7) : rc i - 1 ≤ 5 := by
    have hi := hrle i
    omega
  have hrev (i : Fin 7) : 5 - (rc i - 1) = 6 - rc i := by
    have h : 1 ≤ rc i := by fin_cases i <;> decide
    omega
  have rEven (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ 6 - rc i → R.even j < x i) ∧
        (6 - rc i < 2 * j.val + 1 → x i < R.even j) := by
    simpa only [hrev i] using
      sextic_reflected_even_root_cell B.monic hcore B.hurwitz (hr₀ i) (rows i).1 (rows i).2.1 j
  have rOdd (i : Fin 7) (j : Fin 2) :
      (2 * j.val + 2 ≤ 6 - rc i → R.odd j < x i) ∧
        (6 - rc i < 2 * j.val + 2 → x i < R.odd j) := by
    simpa only [hrev i] using
      sextic_reflected_odd_root_cell B.monic hcore B.hurwitz (hr₀ i) (rows i).1 (rows i).2.1 j
  have sEven (i : Fin 7) (j : Fin 3) (ho : od i = false) :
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
  have sOdd (i : Fin 7) (j : Fin 3) (he : ev i = false) :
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
  let P := B.core.reflect 6
  let H := H₀.reflect 7
  let A := L₀.reflect 7
  let N := E₀.reflect 7
  let Q := pairingSpectrum 7 H P
  let L := pairingSpectrum 7 A P
  let M := pairingSpectrum 7 N P
  let Jp := J₀.reflect 7
  let QJ := pairingSpectrum 7 Jp P
  let U := evenAxis N
  let W := reciprocalEvenWidth K
  have hPdeg₆ : P.natDegree ≤ 6 := natDegree_reflect_le.trans (max_le le_rfl hcore.le)
  have hPdeg : P.natDegree ≤ 7 := hPdeg₆.trans (by decide)
  have hHdeg : H.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hH.2.1.le)
  have hAdeg : A.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hL.2.1.le)
  have hNdeg : N.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hE.2.1.le)
  have hJdeg : Jp.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hJ.2.1.le)
  obtain ⟨hQ₀, hnQ⟩ := origin_reflected_spectrum_nonneg hs hf D B hk hH
  obtain ⟨_, hnL⟩ := origin_reflected_spectrum_nonneg hs hf D B hk hL
  obtain ⟨_, hnM⟩ := origin_reflected_spectrum_nonneg hs hf D B hk hE
  obtain ⟨_, hnJ⟩ := origin_reflected_spectrum_nonneg hs hf D B hk hJ
  have hcontact (i : Fin 7) :
      (pairingSpectrum 7 ((parityCorner K (ev i) (od i)).reflect 7) P).eval (x i) = 0 := by
    have hz := T.origin_reflected_spectrum_zero hs hf D B hk (row_mem i)
    rwa [(rows i).2.2.2] at hz
  let R₀ := axisRoots (by decide) B.monic hcore B.hurwitz
  let F₀ := sourceRoots hs hH
  let J₁ := sourceRoots hs hJ
  let E₁ := sourceRoots hs hE
  let r := B.core.coeff 5 * (R₀.odd 0 * R₀.odd 1)
  let s := R₀.even 0 * R₀.even 1 * R₀.even 2
  let Z := H₀.coeff 6 * (F₀.even 0 * F₀.even 1 * F₀.even 2)
  let S := F₀.odd 0 * F₀.odd 1 * F₀.odd 2
  let V := C r * reciprocalOddWidth K
  obtain ⟨hs₀, hr₀, hBe, hBo⟩ := sextic_reflected_axes_as_factors B.monic hcore B.hurwitz
  obtain ⟨hS₀, hZ₀, hFe, hFo⟩ := septic_reflected_axes_as_triples hH.1 hH.2.1 (hs _ hH)
  change evenAxis P = C s * sourceTriple (R.even 0) (R.even 1) (R.even 2) at hBe
  change oddAxis P = C r * ((C (R.odd 0) - X) * (C (R.odd 1) - X)) at hBo
  change evenAxis H = C S * sourceTriple (F.even 0) (F.even 1) (F.even 2) at hFe
  change oddAxis H = C Z * sourceTriple (F.odd 0) (F.odd 1) (F.odd 2) at hFo
  obtain ⟨hQdeg, hQlead⟩ := twoPole_spectrum_shape_of_axis_factors hHdeg hPdeg₆
    hs₀ hr₀ hS₀ hZ₀ hBe hBo hFe hFo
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
      (twoPoleReference (R.odd 0) (R.odd 1)).eval t * V.eval t := by
    have hd := congrArg (eval t) hAodd
    rw [eval_sub] at hd
    change Q.eval t = (pairingSpectrum 7 A P).eval t +
      (twoPoleReference (R.odd 0) (R.odd 1)).eval t * (C r * reciprocalOddWidth K).eval t
    rw [hQeval t ht, septic_spectrum_axes_of_degree hAdeg hPdeg ht, hAe, hBo, twoPoleReference_eval]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rw [← hd]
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
  obtain ⟨hJs, hJz, hJe, hJo⟩ := septic_reflected_axes_as_triples hJ.1 hJ.2.1 (hs _ hJ)
  change evenAxis N = C (E₁.odd 0 * E₁.odd 1 * E₁.odd 2) *
    sourceTriple (E.even 0) (E.even 1) (E.even 2) at hEe
  change evenAxis (J₀.reflect 7) = C (J₁.odd 0 * J₁.odd 1 * J₁.odd 2) *
    sourceTriple (J.even 0) (J.even 1) (J.even 2) at hJe
  change oddAxis Jp = C (J₀.coeff 6 * (J₁.even 0 * J₁.even 1 * J₁.even 2)) *
    sourceTriple (J.odd 0) (J.odd 1) (J.odd 2) at hJo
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
  have hJL : oddAxis A = oddAxis Jp := (reciprocal_corner_even_gap K true).1
  have hep' (t : ℝ) (ht : 0 ≤ t) : L.eval t = QJ.eval t + (evenAxis P).eval t * W.eval t := by
    have hd := congrArg (eval t) (reciprocal_corner_even_gap K true).2
    rw [eval_sub] at hd
    change (pairingSpectrum 7 A P).eval t = (pairingSpectrum 7 Jp P).eval t + _
    rw [septic_spectrum_axes_of_degree hAdeg hPdeg ht, septic_spectrum_axes_of_degree hJdeg hPdeg ht,
      hJL, ← hd]
    ring
  have hBne : evenAxis P ≠ 0 := by
    rw [hBe]
    exact mul_ne_zero (C_ne_zero.mpr hs₀.ne')
      (leadingCoeff_ne_zero.mp (by rw [sourceTriple_lc]; norm_num))
  have hJodd := twoPole_source_odd_pos_at_last_even (P := A) R hr₀ hBne hBo hnL hnJ
    (fun _ ht ↦ septic_spectrum_axes_of_degree hAdeg hPdeg ht) hep'
    (reciprocalEvenWidth_pos hs hf (R.even_pos 2))
  rw [hJL] at hJodd
  have hjr : J.odd 1 < R.even 2 := by
    have hj0 := (septic_reflected_cell_roots hJ.1 hJ.2.1 (hs _ hJ) (hsle 6)
      (rows 6).1 (rows 6).2.2.1 0).2.1 (by decide)
    exact middle_source_odd_before_of_pos J hJz hJo
      (hj0.trans ((rEven 6 2).2 (by decide))) hJodd
  exact twoPole_exclusion_of_root_charts R F hs₀ hr₀ hS₀ hZ₀ hBe hBo hFe hFo
    ((rEven 0 0).1 (by decide)) ((sEven 0 0 (by decide)).2 (by decide))
    ((sEven 1 0 (by decide)).1 (by decide)) ((rOdd 1 0).2 (by decide)) ((rOdd 2 0).1 (by decide))
    ((sEven 2 1 (by decide)).2 (by decide)) ((sEven 3 1 (by decide)).1 (by decide))
    ((rEven 3 1).2 (by decide)) ((sOdd 2 0 (by decide)).2 (by decide))
    ((sOdd 3 0 (by decide)).1 (by decide)) ((rEven 4 1).1 (by decide))
    ((sOdd 4 1 (by decide)).2 (by decide)) ((sOdd 5 1 (by decide)).1 (by decide))
    ((rOdd 5 1).2 (by decide)) hcj hjr hQdeg hQlead hQ₀ (hcontact 0) (hcontact 1)
    (hcontact 2) (hcontact 3) (hcontact 4) (hcontact 5) hnQ hnL hnM hQeval hMeval hdiff hep
    hVdeg hV hVp (fun _ ht ↦ reciprocalEvenWidth_pos hs hf ht) (evenAxis_degree_le hNdeg) hU₀ hUk hUj

end

end SPR.N7
