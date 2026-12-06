import SPR.N7.OriginGrowthRows
import SPR.N7.EightTailSaturation
import SPR.N7.EndpointReferenceSpectra

/-!
# The actual cubic width of the reflected origin spectra

The two original corners share their upper odd end. Reflecting
both gives one common lower even end and the full reversed
ordinary even width on the odd axis.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The reflected lower-even spectrum at a true corner of the
original origin certificate. The Boolean selects the reflected
odd end. -/
noncomputable def originGrowthSpectrum (K : Box 7) (p : ℝ[X]) (o : Bool) : ℝ[X] :=
  pairingSpectrum 7 ((parityCorner K (!o) true).reflect 7) (p.reflect 6)

/-- The exact common even axis and full odd gap of the original
two corners after their uniform reflection. -/
theorem origin_growth_reflected_axes (K : Box 7) :
    let A := (parityCorner K false true).reflect 7
    let B := (parityCorner K true true).reflect 7
    evenAxis A = evenAxis B ∧ oddAxis A - oddAxis B = reciprocalOddWidth K := by
  obtain ⟨hAe, hAo⟩ := axes_reflect_seven (parityCorner_mem K false true).2.1.le
  obtain ⟨hBe, hBo⟩ := axes_reflect_seven (parityCorner_mem K true true).2.1.le
  refine ⟨by rw [hAe, hBe, oddAxis_parityCorner, oddAxis_parityCorner], ?_⟩
  rw [hAo, hBo, evenAxis_parityCorner, evenAxis_parityCorner, neg_sub_neg,
    ← reflect_sub, reciprocalOddWidth]
  congr 1
  apply Polynomial.funext
  intro x
  rw [eval_sub, eval_evenEnd_sub_evenEnd]

/-- The same original box widths give the actual difference of the
two reflected growth spectra. -/
theorem originGrowthSpectrum_difference (K : Box 7) {p : ℝ[X]} (hp : p.natDegree ≤ 6) :
    originGrowthSpectrum K p true - originGrowthSpectrum K p false =
      X * (oddAxis (p.reflect 6) * reciprocalOddWidth K) := by
  have href : (p.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hp.trans (by decide)))
  have hA : ((parityCorner K false true).reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K false true).2.1.le)
  have hB : ((parityCorner K true true).reflect 7).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K true true).2.1.le)
  obtain ⟨he, ho⟩ := origin_growth_reflected_axes K
  change pairingSpectrum 7 ((parityCorner K false true).reflect 7) (p.reflect 6) -
      pairingSpectrum 7 ((parityCorner K true true).reflect 7) (p.reflect 6) = _
  rw [septic_spectrum_axes_eq hA href, septic_spectrum_axes_eq hB href, he, ← ho]
  ring

/-- The cubic coefficient of the same reflected odd width contributes
exactly to the top coefficient difference of the two spectra. -/
theorem originGrowthSpectrum_top_difference (K : Box 7) {p : ℝ[X]} {u v κ : ℝ}
    (hp : p.natDegree ≤ 6)
    (hκ : oddAxis (p.reflect 6) = C κ * ((C u - X) * (C v - X))) :
    (originGrowthSpectrum K p true).coeff 6 - (originGrowthSpectrum K p false).coeff 6 =
      κ * (reciprocalOddWidth K).coeff 3 := by
  have hp' : (p.reflect 6).natDegree ≤ 6 := natDegree_reflect_le.trans (max_le le_rfl hp)
  have H := congrArg (fun P : ℝ[X] ↦ P.coeff 6) (originGrowthSpectrum_difference K hp)
  simp only [coeff_sub] at H
  rw [H]
  change (X * (oddAxis (p.reflect 6) * reciprocalOddWidth K)).coeff ((2 + 3) + 1) = _
  rw [coeff_X_mul, coeff_mul_add_eq_of_natDegree_le (oddAxis_degree_le hp')
    (reciprocalOddWidth_degree K), hκ]
  simp only [coeff_C_mul, mul_assoc]
  suffices ((C u - X) * (C v - X)).coeff 2 = 1 by rw [this, one_mul]
  have he : (C u - X) * (C v - X) = X ^ 2 - C (u + v) * X + C (u * v) := by
    rw [map_add, map_mul]
    ring
  rw [he]
  norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

end SPR.N7

/-!
# The two actual spectra of the reflected origin growth chart

The two contact pairs keep their distinct original corners. The
reference is reflected once and all spectral leading scales remain
the actual leading scales of the reflected polynomials.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Actual lower-even data of the uniformly reflected origin box. -/
structure OriginGrowthSpectra (K : Box 7) (p : ℝ[X]) where
  x : Fin 5 → ℝ
  ordered : StrictMono x
  x_pos : ∀ i, 0 < x i
  u : ℝ
  v : ℝ
  r : ℝ
  u_pos : 0 < u
  u_early : u < x 0
  early_v : x 1 < v
  v_late : v < x 2
  late_r : x 3 < r
  r_last : r < x 4
  H : ℝ[X]
  I : ℝ[X]
  H_degree : H.natDegree ≤ 2
  I_degree : I.natDegree ≤ 2
  H_halfAxis : ∀ t ≥ 0, 0 ≤ H.eval t
  I_halfAxis : ∀ t ≥ 0, 0 ≤ I.eval t
  H_zero_pos : 0 < H.eval 0
  I_zero_pos : 0 < I.eval 0
  f : ℝ
  j : ℝ
  s : ℝ
  sourceGain : ℝ
  f_pos : 0 < f
  source_gain_pos : 0 < sourceGain
  middle_gap : j ∈ Set.Ioo (x 0) (x 1)
  last_gap : s ∈ Set.Ioo (x 2) (x 3)
  source_even : evenAxis ((parityCorner K true true).reflect 7) =
    C sourceGain * sourceTriple f j s
  reference_u_neg : (evenAxis (p.reflect 6)).eval u < 0
  reference_early_pos : 0 < (evenAxis (p.reflect 6)).eval (x 0)
  reference_late_pos : 0 < (evenAxis (p.reflect 6)).eval (x 3)
  upper_last_pos : 0 < (evenAxis ((parityCorner K true false).reflect 7)).eval (x 4)
  gain : ℝ
  gain_pos : 0 < gain
  ref_odd : oddAxis (p.reflect 6) = C gain * ((C u - X) * (C v - X))
  early_factor : originGrowthSpectrum K p true = ((X - C (x 0)) * (X - C (x 1))) ^ 2 * I
  late_factor : originGrowthSpectrum K p false = ((X - C (x 2)) * (X - C (x 3))) ^ 2 * H
  difference : originGrowthSpectrum K p true - originGrowthSpectrum K p false =
    (X * ((X - C u) * (X - C v))) * (C gain * reciprocalOddWidth K)
  leading_difference : I.coeff 2 - H.coeff 2 = gain * (reciprocalOddWidth K).coeff 3

private theorem two_contact_top_coeff (x y : ℝ) {F : ℝ[X]} (hF : F.natDegree ≤ 2) :
    (((X - C x) * (X - C y)) ^ 2 * F).coeff 6 = F.coeff 2 := by
  let P : ℝ[X] := ((X - C x) * (X - C y)) ^ 2
  have hPm : P.Monic := ((monic_X_sub_C x).mul (monic_X_sub_C y)).pow 2
  have hPd : P.natDegree = 4 := by
    unfold P
    rw [natDegree_pow, (monic_X_sub_C x).natDegree_mul (monic_X_sub_C y)]
    simp
  have hPc : P.coeff 4 = 1 := hPd ▸ hPm.coeff_natDegree
  change (P * F).coeff (4 + 2) = F.coeff 2
  rw [coeff_mul_add_eq_of_natDegree_le hPd.le hF, hPc, one_mul]

/-- Each original origin growth word gives the same two reflected
spectra, with the exact cubic-width difference of their residuals. -/
theorem FiniteContactWitness.origin_growth_spectra {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hword : T.phaseWord B ∈ originGrowthWords) :
    Nonempty (OriginGrowthSpectra K B.core) := by
  obtain ⟨ho, rows⟩ := T.origin_growth_rows hs hf D B hk hword
  obtain ⟨_, hcore, _⟩ := origin_reference_core_geometry hs hf D B hk
  let x (i : Fin 5) : ℝ := ((T.frequency (originGrowthRow i)) ^ 2)⁻¹
  let R := sexticReflectedAxisRoots B.monic hcore B.hurwitz
  let Q := originGrowthSpectrum K B.core
  have hx (i : Fin 5) : 0 < x i := inv_pos.mpr (sq_pos_of_pos (rows i).1)
  have hQn (o : Bool) :
      0 < (Q o).eval 0 ∧ ∀ t ≥ 0, 0 ≤ (Q o).eval t :=
    origin_reflected_spectrum_nonneg hs hf D B hk (parityCorner_mem K (!o) true)
  have hBdeg : (B.core.reflect 6).natDegree ≤ 6 :=
    natDegree_reflect_le.trans (max_le le_rfl hcore.le)
  have hQdeg (o : Bool) : (Q o).natDegree ≤ 6 := by
    have hp : ((parityCorner K (!o) true).reflect 7).natDegree ≤ 7 :=
      natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K (!o) true).2.1.le)
    exact (infinity_spectrum_degree_and_coeff hp hBdeg).1
  have hQc₀ : (Q true).eval (x 0) = 0 := (rows 0).2.2.2.2
  have hQc₁ : (Q true).eval (x 1) = 0 := (rows 1).2.2.2.2
  have hQc₂ : (Q false).eval (x 2) = 0 := (rows 2).2.2.2.2
  have hQc₃ : (Q false).eval (x 3) = 0 := (rows 3).2.2.2.2
  obtain ⟨I, _, hId, hI0, hIn, hI⟩ := weak_spectrum_two_contact_residual (hQn true).1 (hQn true).2
    (hx 0) (ho (show (0 : Fin 5) < 1 by decide)) hQc₀ hQc₁
  obtain ⟨H, _, hHd, hH0, hHn, hH⟩ := weak_spectrum_two_contact_residual (hQn false).1 (hQn false).2
    (hx 2) (ho (show (2 : Fin 5) < 3 by decide)) hQc₂ hQc₃
  have hHdeg : H.natDegree ≤ 2 := by have h := hQdeg false; omega
  have hIdeg : I.natDegree ≤ 2 := by have h := hQdeg true; omega
  let R₀ := axisRoots (by decide) B.monic hcore B.hurwitz
  let κ := B.core.coeff 5 * (R₀.odd 0 * R₀.odd 1)
  obtain ⟨hBg, hg, hBe, href⟩ := sextic_reflected_axes_as_factors B.monic hcore B.hurwitz
  let β := R₀.even 0 * R₀.even 1 * R₀.even 2
  have hBe' : evenAxis (B.core.reflect 6) = C β * sourceTriple (R.even 0) (R.even 1) (R.even 2) :=
    hBe
  have href' : oddAxis (B.core.reflect 6) = C κ * ((C (R.odd 0) - X) * (C (R.odd 1) - X)) := href
  have hl (i : Fin 5) : originGrowthReferenceCells i - 1 ≤ 5 := by fin_cases i <;> decide
  have hrev (i : Fin 5) : 5 - (originGrowthReferenceCells i - 1) = 6 - originGrowthReferenceCells i := by
    fin_cases i <;> decide
  have rOdd (i : Fin 5) (j : Fin 2) :
      (2 * j.val + 2 ≤ 6 - originGrowthReferenceCells i → R.odd j < x i) ∧
        (6 - originGrowthReferenceCells i < 2 * j.val + 2 → x i < R.odd j) := by
    simpa only [hrev i] using
      sextic_reflected_odd_root_cell B.monic hcore B.hurwitz (hl i) (rows i).1 (rows i).2.1 j
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ 6 - originGrowthReferenceCells i → R.even j < x i) ∧
        (6 - originGrowthReferenceCells i < 2 * j.val + 1 → x i < R.even j) := by
    simpa only [hrev i] using
      sextic_reflected_even_root_cell B.monic hcore B.hurwitz (hl i) (rows i).1 (rows i).2.1 j
  let a := parityCorner K true true
  have ha := parityCorner_mem K true true
  let F := septicReflectedAxisRoots ha.1 ha.2.1 (hs a ha)
  let F₀ := sourceRoots hs ha
  let α := F₀.odd 0 * F₀.odd 1 * F₀.odd 2
  obtain ⟨hα, _, hF, _⟩ := septic_reflected_axes_as_triples ha.1 ha.2.1 (hs a ha)
  have hF' : evenAxis (a.reflect 7) = C α * sourceTriple (F.even 0) (F.even 1) (F.even 2) := hF
  have hsle (i : Fin 5) : originGrowthSourceCells i ≤ 6 := by fin_cases i <;> decide
  have sEven (i : Fin 5) (j : Fin 3) (hi : originGrowthOdd i = true) :
      (2 * j.val + 1 ≤ 6 - originGrowthSourceCells i → F.even j < x i) ∧
        (6 - originGrowthSourceCells i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K (originGrowthEven i) (originGrowthOdd i)
    have hSame : (sourceRoots hs hc).odd = F₀.odd := by
      apply oddRoots_eq_of_oddAxis_eq hs hc
      rw [oddAxis_parityCorner, oddAxis_parityCorner, hi]
    have he : (septicReflectedAxisRoots hc.1 hc.2.1 (hs _ hc)).even j = F.even j := by
      change ((sourceRoots hs hc).odd j.rev)⁻¹ = (F₀.odd j.rev)⁻¹
      rw [hSame]
    rw [← he]
    exact (septic_reflected_cell_roots hc.1 hc.2.1 (hs _ hc) (hsle i)
      (rows i).1 (rows i).2.2.1 j).1
  have hBu : (evenAxis (B.core.reflect 6)).eval (R.odd 0) < 0 := by
    have h₀ := R.even_before_odd 0 0 (by decide)
    have h₁ := R.odd_before_even 0 1 (by decide)
    have h₂ := h₁.trans (R.even_order (show (1 : Fin 3) < 2 by decide))
    rw [hBe', eval_mul, eval_C, sourceTriple_eval]
    exact mul_neg_of_pos_of_neg hBg
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₀) (sub_pos.mpr h₁))
        (sub_pos.mpr h₂))
  have hBpos {i : Fin 5} (hi₁ : 3 ≤ 6 - originGrowthReferenceCells i)
      (hi₂ : 6 - originGrowthReferenceCells i < 5) :
      0 < (evenAxis (B.core.reflect 6)).eval (x i) := by
    have h₀ := (rEven i 0).1 (by simpa using (show 1 ≤ 3 by decide).trans hi₁)
    have h₁ := (rEven i 1).1 hi₁
    have h₂ := (rEven i 2).2 hi₂
    rw [hBe', eval_mul, eval_C, sourceTriple_eval]
    exact mul_pos hBg (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h₀) (sub_neg.mpr h₁))
      (sub_pos.mpr h₂))
  have hlp : 0 < (evenAxis ((parityCorner K true false).reflect 7)).eval (x 4) := by
    let a' := parityCorner K true false
    have ha' := parityCorner_mem K true false
    let F' := septicReflectedAxisRoots ha'.1 ha'.2.1 (hs a' ha')
    obtain ⟨hα', _, hF', _⟩ := septic_reflected_axes_as_triples ha'.1 ha'.2.1 (hs a' ha')
    change 0 < (evenAxis (a'.reflect 7)).eval (x 4)
    rw [hF', eval_mul, eval_C, sourceTriple_eval]
    have hcell (i : Fin 3) :
        (2 * i.val + 1 ≤ 4 → F'.even i < x 4) ∧ (4 < 2 * i.val + 1 → x 4 < F'.even i) :=
      (septic_reflected_cell_roots ha'.1 ha'.2.1 (hs a' ha') (by decide)
        (rows 4).1 (rows 4).2.2.1 i).1
    exact mul_pos hα' (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ((hcell 0).1 (by decide)))
      (sub_neg.mpr ((hcell 1).1 (by decide)))) (sub_pos.mpr ((hcell 2).2 (by decide))))
  refine ⟨⟨x, ho, hx, R.odd 0, R.odd 1, R.even 2, R.odd_pos 0,
    (rOdd 0 0).1 (by decide), (rOdd 1 1).2 (by decide), (rOdd 2 1).1 (by decide),
    (rEven 3 2).2 (by decide), (rEven 4 2).1 (by decide),
    H, I, hHdeg, hIdeg, hHn, hIn, hH0, hI0,
    F.even 0, F.even 1, F.even 2, α, F.even_pos 0, hα,
    ⟨(sEven 0 1 (by decide)).2 (by decide), (sEven 1 1 (by decide)).1 (by decide)⟩,
    ⟨(sEven 2 2 (by decide)).2 (by decide), (sEven 3 2 (by decide)).1 (by decide)⟩,
    hF', hBu, hBpos (by decide) (by decide), hBpos (by decide) (by decide), hlp,
    κ, hg, href', hI, hH, ?_, ?_⟩⟩
  · rw [originGrowthSpectrum_difference K hcore.le, href']
    ring
  · have h := originGrowthSpectrum_top_difference K hcore.le href'
    change (Q true).coeff 6 - (Q false).coeff 6 = _ at h
    rw [hI, hH, two_contact_top_coeff _ _ hIdeg, two_contact_top_coeff _ _ hHdeg] at h
    exact h

end SPR.N7
