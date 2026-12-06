import SPR.N7.InteriorWordGeometry
import SPR.N7.ReciprocalCornerSpectra
import SPR.N7.ProjectiveCubicWidth

/-!
# Reflected interior words with two middle upper contacts

The five rows are taken from the original monic box. Reflecting the two
selected corners gives one common even axis and a genuine cubic-or-lower
ordinary odd width. Their reciprocal contacts have the two-exchange
layout. The last contact selects either the early Hermite comparison
or the projective cubic comparison.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private theorem inv_order {x y : ℝ} (hx : 0 < x) (hxy : x < y) : y⁻¹ < x⁻¹ :=
  (inv_lt_inv₀ (hx.trans hxy) hx).mpr hxy

private def reciprocalRefCell (lowerTail : Bool) : Fin 5 → ℕ :=
  ![5, 5, 4, 4, if lowerTail then 1 else 0]

private def reciprocalSourceCell (lowerTail : Bool) : Fin 5 → ℕ :=
  ![6, 4, 5, 3, if lowerTail then 0 else 1]

private def reciprocalOldEven (lowerTail : Bool) : Fin 5 → Bool :=
  ![true, true, false, false, lowerTail]

private theorem reciprocal_rows_of_word {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (lowerTail : Bool) (row : Fin 5 → Fin 8)
    (hr : ∀ i, (T.phaseWord B)[(row i).val]? = some (reciprocalRefCell lowerTail i))
    (hp : ∀ i, (reciprocalSourceCell lowerTail i : ℤ) =
      sourceCellPrediction T.firstHeightPositive (row i).val (reciprocalRefCell lowerTail i)) :
    ∀ i, 0 < T.frequency (row i) ∧
      InPhaseCell (reciprocalRefCell lowerTail i) (rootPhase B.core (T.frequency (row i))) ∧
      InPhaseCell (reciprocalSourceCell lowerTail i)
        (rootPhase (parityCorner K (reciprocalOldEven lowerTail i) false) (T.frequency (row i))) ∧
      T.denominator (row i) = parityCorner K (reciprocalOldEven lowerTail i) false := by
  intro i
  obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk (row i) (hr i) (hp i)
  have he : quadrantEvenNegative (reciprocalRefCell lowerTail i) = reciprocalOldEven lowerTail i := by
    cases lowerTail <;> fin_cases i <;> decide +kernel
  have ho : quadrantOddNegative (reciprocalRefCell lowerTail i) = false := by
    cases lowerTail <;> fin_cases i <;> decide +kernel
  rw [he, ho] at hc
  rw [hc] at hden
  exact ⟨hw, href, hden, hc⟩

set_option maxHeartbeats 1600000 in
private theorem reciprocal_exchange_exclusion_of_rows {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (lowerTail : Bool) (row : Fin 5 → Fin 8) (hrow : StrictAnti row)
    (rows : ∀ i, 0 < T.frequency (row i) ∧
      InPhaseCell (reciprocalRefCell lowerTail i) (rootPhase B.core (T.frequency (row i))) ∧
      InPhaseCell (reciprocalSourceCell lowerTail i)
        (rootPhase (parityCorner K (reciprocalOldEven lowerTail i) false) (T.frequency (row i))) ∧
      T.denominator (row i) = parityCorner K (reciprocalOldEven lowerTail i) false) : False := by
  let rc := reciprocalRefCell lowerTail
  let sc := reciprocalSourceCell lowerTail
  let upperOld := reciprocalOldEven lowerTail
  let ω (i : Fin 5) := T.frequency (row i)
  let x (i : Fin 5) := (ω i) ^ 2
  let y (i : Fin 5) := (x i)⁻¹
  have xpos (i : Fin 5) : 0 < x i := sq_pos_of_pos (rows i).1
  have yord : StrictMono y := by
    intro i j hij
    apply inv_order (xpos j)
    apply T.ordered _ (interior_word_row_mem hs hf D B hk _) _
      (interior_word_row_mem hs hf D B hk _)
    exact hrow hij
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  let H₀ := parityCorner K false false
  let L₀ := parityCorner K true false
  have hH₀ := parityCorner_mem K false false
  have hL₀ := parityCorner_mem K true false
  let F := sourceRoots hs hH₀
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ rc i → R.even j < x i) ∧ (rc i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rOdd (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 2 ≤ rc i → R.odd j < x i) ∧ (rc i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have fOdd (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 2 ≤ sc i → F.odd j < x i) ∧ (sc i < 2 * j.val + 2 → x i < F.odd j) := by
    have hc := parityCorner_mem K (upperOld i) false
    have he : (sourceRoots hs hc).odd = F.odd := by
      apply oddRoots_eq_of_oddAxis_eq hs hc
      rw [oddAxis_parityCorner, oddAxis_parityCorner]
    rw [← he]
    exact septic_odd_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  let H := H₀.reflect 7
  let N := L₀.reflect 7
  let C₀ := B.core.reflect 7
  let Q := pairingSpectrum 7 H C₀
  let L := pairingSpectrum 7 N C₀
  have hrawQ : Q = (pairingSpectrum 7 H₀ B.core).reflect 7 :=
    pairingSpectrum_reflect_seven hH₀.2.1.le hcore.le
  have hrawL : L = (pairingSpectrum 7 L₀ B.core).reflect 7 :=
    pairingSpectrum_reflect_seven hL₀.2.1.le hcore.le
  obtain ⟨hQm, hQd, hQ₀⟩ := interior_core_spectrum_shape hs hf D B hk hH₀
  obtain ⟨hLm, hLd, hL₀pos⟩ := interior_core_spectrum_shape hs hf D B hk hL₀
  have hQ := reflected_septic_spectrum_shape hQm hQd hQ₀
    (fun _ ht ↦ interior_core_spectrum_nonneg hs hf D B hk hH₀ ht)
  have hL := reflected_septic_spectrum_shape hLm hLd hL₀pos
    (fun _ ht ↦ interior_core_spectrum_nonneg hs hf D B hk hL₀ ht)
  rw [← hrawQ] at hQ
  rw [← hrawL] at hL
  obtain ⟨hQdeg, hQlead, hQpos₀, hnQ⟩ := hQ
  obtain ⟨hLdeg, hLlead, hLpos₀, hnL⟩ := hL
  have hcontact (i : Fin 5) :
      (pairingSpectrum 7 ((parityCorner K (upperOld i) false).reflect 7) C₀).eval (y i) = 0 := by
    have hzero := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk (row i))
    rw [(rows i).2.2.2] at hzero
    have hdegree := (parityCorner_mem K (upperOld i) false).2.1.le
    change (pairingSpectrum 7 ((parityCorner K (upperOld i) false).reflect 7) C₀).eval (x i)⁻¹ = 0
    rw [pairingSpectrum_reflect_seven_eval hdegree hcore.le (inv_pos.mpr (xpos i)), inv_inv,
      hzero, mul_zero]
  have hLa : L.eval (y 0) = 0 := hcontact 0
  have hLb : L.eval (y 1) = 0 := hcontact 1
  have hQu : Q.eval (y 2) = 0 := hcontact 2
  have hQv : Q.eval (y 3) = 0 := hcontact 3
  have hQw (htail : lowerTail = false) : Q.eval (y 4) = 0 := by
    simpa only [upperOld, htail] using hcontact 4
  have hLw (htail : lowerTail = true) : L.eval (y 4) = 0 := by
    simpa only [upperOld, htail] using hcontact 4
  let r (i : Fin 3) := (R.odd i.rev)⁻¹
  let c (i : Fin 3) := (R.even i.rev)⁻¹
  let f (i : Fin 3) := (F.odd i.rev)⁻¹
  let er := R.odd 0 * R.odd 1 * R.odd 2
  let or := B.core.coeff 6 * (R.even 0 * R.even 1 * R.even 2)
  let ef := F.odd 0 * F.odd 1 * F.odd 2
  obtain ⟨her, hor, hBₑ, hBₒ⟩ := septic_reflected_axes_as_triples B.monic hcore B.hurwitz
  obtain ⟨hef, _, hHₑ, _⟩ := septic_reflected_axes_as_triples hH₀.1 hH₀.2.1 (hs _ hH₀)
  change 0 < er at her
  change 0 < or at hor
  change 0 < ef at hef
  change evenAxis C₀ = C er * sourceTriple (r 0) (r 1) (r 2) at hBₑ
  change oddAxis C₀ = C or * sourceTriple (c 0) (c 1) (c 2) at hBₒ
  change evenAxis H = C ef * sourceTriple (f 0) (f 1) (f 2) at hHₑ
  let A := referenceQuartic (c 0) (c 1) (c 2)
  let V := C or * reciprocalOddWidth K
  have hVd : V.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (reciprocalOddWidth_degree K)
  have hV (j : ℕ) : 0 ≤ V.coeff j := by
    change 0 ≤ (C or * reciprocalOddWidth K).coeff j
    rw [coeff_C_mul]
    exact mul_nonneg hor.le (reciprocalOddWidth_coeff_nonneg K j)
  have hHdeg : H.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hH₀.2.1.le)
  have hNdeg : N.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hL₀.2.1.le)
  have hCdeg : C₀.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl hcore.le)
  have hdiff (t : ℝ) (ht : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * V.eval t := by
    obtain ⟨he, ho⟩ := reciprocal_corner_axes K
    change evenAxis H = evenAxis N at he
    change oddAxis H - oddAxis N = reciprocalOddWidth K at ho
    have ho' := congrArg (eval t) ho
    rw [eval_sub] at ho'
    change (pairingSpectrum 7 H C₀).eval t = (pairingSpectrum 7 N C₀).eval t + A.eval t * V.eval t
    rw [septic_spectrum_axes_of_degree hHdeg hCdeg ht,
      septic_spectrum_axes_of_degree hNdeg hCdeg ht, he, hBₒ, eval_mul, eval_C, sourceTriple_eval,
      referenceQuartic_eval]
    change _ = _ + (t * (c 0 - t) * (c 1 - t) * (c 2 - t)) * (C or * reciprocalOddWidth K).eval t
    rw [eval_mul, eval_C, ← ho']
    ring
  have rpos (j : Fin 3) : 0 < r j := inv_pos.mpr (R.odd_pos _)
  have cpos (j : Fin 3) : 0 < c j := inv_pos.mpr (R.even_pos _)
  have hvc₁ : y 3 < c 1 := inv_order (R.even_pos 1) ((rEven 3 1).1 (by cases lowerTail <;> decide))
  have hc₁₂ : c 1 < c 2 := inv_order (R.even_pos 0) (R.even_order (by decide : (0 : Fin 3) < 1))
  have hc₂w (htail : lowerTail = false) : c 2 < y 4 := by
    apply inv_order (xpos 4) ((rEven 4 0).2 ?_)
    simp [rc, reciprocalRefCell, htail]
  have hwc₂ (htail : lowerTail = true) : y 4 < c 2 := by
    apply inv_order (R.even_pos 0) ((rEven 4 0).1 ?_)
    simp [rc, reciprocalRefCell, htail]
  have hfw (htail : lowerTail = true) : f 2 < y 4 := by
    apply inv_order (xpos 4) ((fOdd 4 0).2 ?_)
    simp [sc, reciprocalSourceCell, htail]
  have hfn₀ : f 0 < y 1 := inv_order (xpos 1) ((fOdd 1 2).2 (by cases lowerTail <;> decide))
  have hfn₁ : f 1 < y 3 := inv_order (xpos 3) ((fOdd 3 1).2 (by cases lowerTail <;> decide))
  have hfn₀' : f 0 < y 3 := hfn₀.trans (yord (by decide : (1 : Fin 5) < 3))
  have hAt (t : ℝ) (ht : 0 ≤ t) (hzero : t = 0 ∨ ∃ i : Fin 3, t = c i) :
      Q.eval t = (evenAxis C₀).eval t * (evenAxis H).eval t := by
    change (pairingSpectrum 7 H C₀).eval t = _
    rw [septic_spectrum_axes_of_degree hHdeg hCdeg ht]
    have hz : t * (oddAxis C₀).eval t = 0 := by
      rcases hzero with rfl | ⟨i, rfl⟩
      · rw [zero_mul]
      · rw [hBₒ, eval_mul, eval_C, sourceTriple_eval]
        fin_cases i <;> simp
    rw [hz, zero_mul, add_zero]
  have r₀c₁ : r 0 < c 1 := inv_order (R.even_pos 1) (R.even_before_odd 1 2 (by decide))
  have r₁c₁ : r 1 < c 1 := inv_order (R.even_pos 1) (R.even_before_odd 1 1 (by decide))
  have c₁r₂ : c 1 < r 2 := inv_order (R.odd_pos 0) (R.odd_before_even 0 1 (by decide))
  have r₂c₂ : r 2 < c 2 := inv_order (R.even_pos 0) (R.even_before_odd 0 0 (by decide))
  have hW (t : ℝ) (ht : 0 < t) : 0 < V.eval t := by
    change 0 < (C or * reciprocalOddWidth K).eval t
    rw [eval_mul, eval_C]
    exact mul_pos hor (reciprocalOddWidth_pos hs hf ht)
  have hb₁ : 0 < (evenAxis C₀).eval (c 1) := by
    rw [hBₑ, eval_mul, eval_C, sourceTriple_eval]
    exact mul_pos her (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr r₀c₁) (sub_neg.mpr r₁c₁))
      (sub_pos.mpr c₁r₂))
  have hb₂ : (evenAxis C₀).eval (c 2) < 0 := by
    rw [hBₑ, eval_mul, eval_C, sourceTriple_eval]
    exact mul_neg_of_pos_of_neg her (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (r₀c₁.trans hc₁₂)) (sub_neg.mpr (r₁c₁.trans hc₁₂))) (sub_neg.mpr r₂c₂))
  have hfront {t : ℝ} (ht : y 3 < t) : 0 < ef * ((f 0 - t) * (f 1 - t)) :=
    mul_pos hef (mul_pos_of_neg_of_neg (sub_neg.mpr (hfn₀'.trans ht)) (sub_neg.mpr (hfn₁.trans ht)))
  have hpos₁ : 0 < Q.eval (c 1) := by
    cases htail : lowerTail
    · exact saturated_reciprocal_spectrum_pos (leadingCoeff_ne_zero.mp hQlead.ne') hQdeg.le hnQ
        (inv_pos.mpr (xpos 2)) (yord (by decide : (2 : Fin 5) < 3)) hvc₁
        (hc₁₂.trans (hc₂w htail)) hQu hQv (hQw htail)
    · have h₀₁ : c 0 < c 1 := inv_order (R.even_pos 1)
        (R.even_order (by decide : (1 : Fin 3) < 2))
      exact upper_spectrum_pos_at_reference_middle (cpos 1) h₀₁ hc₁₂ hnL hnQ hdiff (hW _ (cpos 1))
  have hcz : c 1 < f 2 := by
    rw [hAt _ (cpos 1).le (Or.inr ⟨1, rfl⟩)] at hpos₁
    have hF₁ := pos_of_mul_pos_right hpos₁ hb₁.le
    simp only [hHₑ, eval_mul, eval_C, sourceTriple_eval, ← mul_assoc] at hF₁
    exact sub_pos.mp (pos_of_mul_pos_right hF₁ (by simpa only [mul_assoc] using (hfront hvc₁).le))
  have hzc₂ (htail : lowerTail = false) : f 2 < c 2 := by
    have hpos₂ := saturated_reciprocal_spectrum_pos (leadingCoeff_ne_zero.mp hQlead.ne')
      hQdeg.le hnQ (inv_pos.mpr (xpos 2)) (yord (by decide : (2 : Fin 5) < 3)) (hvc₁.trans hc₁₂)
      (hc₂w htail) hQu hQv (hQw htail)
    rw [hAt _ (cpos 2).le (Or.inr ⟨2, rfl⟩)] at hpos₂
    have hF₂ := neg_of_mul_pos_right hpos₂ hb₂.le
    simp only [hHₑ, eval_mul, eval_C, sourceTriple_eval, ← mul_assoc] at hF₂
    have ht := (mul_neg_iff.mp hF₂).resolve_right
      (fun h ↦ (hfront (hvc₁.trans hc₁₂)).not_gt (by simpa only [mul_assoc] using h.1))
    exact sub_neg.mp ht.2
  have hpoles (i : Fin 4) :
      let p := (![0, c 0, c 1, c 2] : Fin 4 → ℝ) i
      Q.eval p = (C (er * ef) * sourceTriple (r 0) (r 1) (r 2)).eval p *
        (sourceTriple (f 0) (f 1) (f 2)).eval p := by
    let p := (![0, c 0, c 1, c 2] : Fin 4 → ℝ) i
    have hE : Q.eval p = (evenAxis C₀).eval p * (evenAxis H).eval p := by
      fin_cases i
      · exact hAt 0 le_rfl (Or.inl rfl)
      · exact hAt _ (cpos 0).le (Or.inr ⟨0, rfl⟩)
      · exact hAt _ (cpos 1).le (Or.inr ⟨1, rfl⟩)
      · exact hAt _ (cpos 2).le (Or.inr ⟨2, rfl⟩)
    change Q.eval p = _
    rw [hE, hBₑ, hHₑ]
    simp only [eval_mul, eval_C]
    ring
  have hra : r 0 < y 0 := inv_order (xpos 0) ((rOdd 0 2).2 (by cases lowerTail <;> decide))
  have haf₁ : y 0 < f 0 := inv_order (F.odd_pos 2) ((fOdd 0 2).1 (by cases lowerTail <;> decide))
  have hbc : y 1 < c 0 := inv_order (R.even_pos 2) ((rEven 1 2).1 (by cases lowerTail <;> decide))
  have hcu : c 0 < y 2 := inv_order (xpos 2) ((rEven 2 2).2 (by cases lowerTail <;> decide))
  have huf₂ : y 2 < f 1 := inv_order (F.odd_pos 1) ((fOdd 2 1).1 (by cases lowerTail <;> decide))
  have hvr : y 3 < r 1 := inv_order (R.odd_pos 1) ((rOdd 3 1).1 (by cases lowerTail <;> decide))
  cases htail : lowerTail
  · exact twoExchange_exclusion_of_unnormalized_spectra (rpos 0) hra haf₁ hfn₀ hbc hcu huf₂ hfn₁
      hvr r₁c₁ hcz (hzc₂ htail) c₁r₂ r₂c₂ (hc₂w htail) (mul_pos her hef) hVd hV
      hQlead hQdeg hQpos₀ hQu hQv (hQw htail) hLa hLb hnQ hnL hdiff hpoles
  · exact projective_exclusion_of_cubic_corner_spectra (rpos 0) hra haf₁ hfn₀ hbc hcu huf₂ hfn₁
      hvr r₁c₁ hcz (hfw htail) (hwc₂ htail) c₁r₂ r₂c₂ (mul_pos her hef) hQlead hQdeg
      hLlead hLdeg hLpos₀ hQu hQv hLa hLb (hLw htail) hnQ hnL hdiff hVd hV hW hpoles

/-- Neither `02244556` nor `02344556` can occur in a real interior certificate
with positive first height. Both use the unnormalized reciprocal corners. -/
theorem reciprocal_twoExchange_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = true)
    (hword : T.phaseWord B = [0, 2, 2, 4, 4, 5, 5, 6] ∨
      T.phaseWord B = [0, 2, 3, 4, 4, 5, 5, 6]) : False := by
  let row : Fin 5 → Fin 8 := ![6, 5, 4, 3, 0]
  have hrow : StrictAnti row := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [row] at hij ⊢
  apply reciprocal_exchange_exclusion_of_rows hs hf D T B hk false row hrow
  apply reciprocal_rows_of_word hs hf D T B hk false row
  · intro i
    rcases hword with hw | hw <;> rw [hw] <;> fin_cases i <;> rfl
  · intro i
    rw [hfirst]
    fin_cases i <;> decide +kernel

/-- An actual interior certificate with negative first height cannot have
word `12334455`. Its reciprocal lower spectrum has the saturated late contact. -/
theorem reciprocal_projective_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = false)
    (hword : T.phaseWord B = [1, 2, 3, 3, 4, 4, 5, 5]) : False := by
  let row : Fin 5 → Fin 8 := ![7, 6, 5, 4, 0]
  have hrow : StrictAnti row := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [row] at hij ⊢
  apply reciprocal_exchange_exclusion_of_rows hs hf D T B hk true row hrow
  apply reciprocal_rows_of_word hs hf D T B hk true row
  · intro i
    rw [hword]
    fin_cases i <;> rfl
  · intro i
    rw [hfirst]
    fin_cases i <;> decide +kernel

end

end SPR.N7
