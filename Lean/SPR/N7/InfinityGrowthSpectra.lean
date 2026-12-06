import SPR.N7.InfinityGrowthRows
import SPR.N7.EightTailSaturation
import SPR.General.RadiusBound.NominalAxes

/-!
# The two actual spectra for the shared infinity growth price

The first four shared contacts give the two double-contact
factorizations. Their difference has exactly the original
odd width and the same three physical reference poles.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The lower-even spectrum with the chosen true odd corner. -/
noncomputable def infinityGrowthSpectrum (K : Box 7) (p : ℝ[X]) (o : Bool) : ℝ[X] :=
  pairingSpectrum 7 (parityCorner K false o) p

/-- The actual lower-even spectra with their contact nodes, reference
poles and nonnegative quadratic residuals. -/
structure InfinityGrowthSpectra (K : Box 7) (p : ℝ[X]) where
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
  source_even : evenEnd K false = C sourceGain * sourceTriple f j s
  reference_u_neg : (evenAxis p).eval u < 0
  reference_early_pos : 0 < (evenAxis p).eval (x 0)
  reference_late_pos : 0 < (evenAxis p).eval (x 3)
  upper_last_pos : 0 < (evenEnd K true).eval (x 4)
  gain_pos : 0 < p.coeff 5
  ref_odd : oddAxis p = C (p.coeff 5) * ((C u - X) * (C v - X))
  early_factor : infinityGrowthSpectrum K p true = ((X - C (x 0)) * (X - C (x 1))) ^ 2 * I
  late_factor : infinityGrowthSpectrum K p false = ((X - C (x 2)) * (X - C (x 3))) ^ 2 * H
  difference : infinityGrowthSpectrum K p true - infinityGrowthSpectrum K p false =
    (X * ((X - C u) * (X - C v))) * (C (p.coeff 5) * oddWidth K)

/-- The exact difference of the two actual spectra on the common
lower-even corner. -/
theorem infinityGrowthSpectrum_difference (K : Box 7) {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    infinityGrowthSpectrum K p true - infinityGrowthSpectrum K p false =
      X * (oddAxis p * oddWidth K) := by
  unfold infinityGrowthSpectrum
  have h₁ := (parityCorner_mem K false true).2.1.le
  have h₀ := (parityCorner_mem K false false).2.1.le
  rw [septic_spectrum_axes_eq h₁ hp, septic_spectrum_axes_eq h₀ hp]
  simp only [evenAxis_parityCorner, oddAxis_parityCorner]
  have hW : oddWidth K = oddEnd K true - oddEnd K false := by
    apply Polynomial.funext
    intro t
    simpa only [eval_sub] using (eval_oddEnd_sub_oddEnd K t).symm
  rw [hW]
  ring

/-- Each of the three original infinity words supplies the same
four-height spectra on its actual box and with its actual reference. -/
theorem FiniteContactWitness.infinity_growth_spectra {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B ∈ infinityGrowthWords) :
    Nonempty (InfinityGrowthSpectra K B.core) := by
  obtain ⟨ho, rows⟩ := T.infinity_growth_rows hs hf D B hk hword
  obtain ⟨_, hcore, _⟩ := infinity_reference_core_geometry hs hf D B hk
  let x (i : Fin 5) : ℝ := T.frequency (infinityGrowthRow i) ^ 2
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  let Q := infinityGrowthSpectrum K B.core
  have hx (i : Fin 5) : 0 < x i := sq_pos_of_pos (rows i).1
  have hp : B.core.natDegree ≤ 7 := hcore.trans_le (by decide)
  have hQn (o : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (Q o).eval t :=
    infinity_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K false o) ht
  have hQpos (o : Bool) : 0 < (Q o).eval 0 := by
    have hm := parityCorner_mem K false o
    change 0 < (pairingSpectrum 7 (parityCorner K false o) B.core).eval 0
    rw [septic_spectrum_axes_of_degree hm.2.1.le hp le_rfl, zero_mul, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    exact mul_pos (evenAxis_coeff_zero_pos B.monic B.hurwitz)
      (evenAxis_coeff_zero_pos hm.1 (hs _ hm))
  have hQdeg (o : Bool) : (Q o).natDegree ≤ 6 :=
    (infinity_spectrum_degree_and_coeff (parityCorner_mem K false o).2.1.le hcore.le).1
  have hQc₀ : (Q true).eval (x 0) = 0 := (rows 0).2.2.2.2
  have hQc₁ : (Q true).eval (x 1) = 0 := (rows 1).2.2.2.2
  have hQc₂ : (Q false).eval (x 2) = 0 := (rows 2).2.2.2.2
  have hQc₃ : (Q false).eval (x 3) = 0 := (rows 3).2.2.2.2
  obtain ⟨I, _, hId, hI0, hIn, hI⟩ :=
    weak_spectrum_two_contact_residual (hQpos true) (hQn true) (hx 0)
      (ho (show (0 : Fin 5) < 1 by decide)) hQc₀ hQc₁
  obtain ⟨H, _, hHd, hH0, hHn, hH⟩ :=
    weak_spectrum_two_contact_residual (hQpos false) (hQn false) (hx 2)
      (ho (show (2 : Fin 5) < 3 by decide)) hQc₂ hQc₃
  have hHdeg : H.natDegree ≤ 2 := by have h := hQdeg false; omega
  have hIdeg : I.natDegree ≤ 2 := by have h := hQdeg true; omega
  obtain ⟨hg, hBe, href⟩ := sextic_axes_as_factors B.monic hcore B.hurwitz
  have rOdd (i : Fin 5) (j : Fin 2) :
      (2 * j.val + 2 ≤ infinityGrowthReferenceCells i → R.odd j < x i) ∧
        (infinityGrowthReferenceCells i < 2 * j.val + 2 → x i < R.odd j) :=
    sextic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have rEven (i : Fin 5) (j : Fin 3) :
      (2 * j.val + 1 ≤ infinityGrowthReferenceCells i → R.even j < x i) ∧
        (infinityGrowthReferenceCells i < 2 * j.val + 1 → x i < R.even j) :=
    sextic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  let a := parityCorner K false false
  have ha := parityCorner_mem K false false
  let F := sourceRoots hs ha
  obtain ⟨hα, hF, _⟩ := septic_axes_as_triples ha.1 ha.2.1 (hs _ ha)
  have hfaxis : evenEnd K false = C (a.coeff 6) * sourceTriple (F.even 0) (F.even 1) (F.even 2) := by
    rw [← evenAxis_parityCorner K false false]
    exact hF
  have sEven (i : Fin 5) (j : Fin 3) (hi : infinityGrowthEven i = false) :
      (2 * j.val + 1 ≤ infinityGrowthSourceCells i → F.even j < x i) ∧
        (infinityGrowthSourceCells i < 2 * j.val + 1 → x i < F.even j) := by
    have hc := parityCorner_mem K (infinityGrowthEven i) (infinityGrowthOdd i)
    have hEq : (sourceRoots hs hc).even = F.even := by
      apply evenRoots_eq_of_evenAxis_eq hs hc
      rw [evenAxis_parityCorner, evenAxis_parityCorner, hi]
    rw [← hEq]
    exact septic_even_root_cell hc.1 hc.2.1 (hs _ hc) j (rows i).1 (rows i).2.2.1
  have hBu : (evenAxis B.core).eval (R.odd 0) < 0 := by
    have h₀ := R.even_before_odd 0 0 (by decide)
    have h₁ := R.odd_before_even 0 1 (by decide)
    have h₂ := h₁.trans (R.even_order (show (1 : Fin 3) < 2 by decide))
    rw [hBe, sourceTriple_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₀) (sub_pos.mpr h₁))
      (sub_pos.mpr h₂)
  have hBpos {i : Fin 5} (hi₁ : 3 ≤ infinityGrowthReferenceCells i)
      (hi₂ : infinityGrowthReferenceCells i < 5) : 0 < (evenAxis B.core).eval (x i) := by
    have h₀ := (rEven i 0).1 (by simpa using (show 1 ≤ 3 by decide).trans hi₁)
    have h₁ := (rEven i 1).1 hi₁
    have h₂ := (rEven i 2).2 hi₂
    rw [hBe, sourceTriple_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h₀) (sub_neg.mpr h₁)) (sub_pos.mpr h₂)
  have hlp : 0 < (evenEnd K true).eval (x 4) := by
    let source := parityCorner K true false
    have hmem := parityCorner_mem K true false
    let G := sourceRoots hs hmem
    have hcell (i : Fin 3) :
        (2 * i.val + 1 ≤ 4 → G.even i < x 4) ∧ (4 < 2 * i.val + 1 → x 4 < G.even i) :=
      septic_even_root_cell hmem.1 hmem.2.1 (hs source hmem) i (rows 4).1 (rows 4).2.2.1
    obtain ⟨hgain, hfactors⟩ := septic_even_axis_eval_scaled hmem.1 hmem.2.1 (hs source hmem)
    change 0 < (evenAxis source).eval (x 4)
    rw [hfactors]
    exact mul_pos hgain (mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr ((hcell 0).1 (by decide))) (sub_neg.mpr ((hcell 1).1 (by decide))))
      (sub_pos.mpr ((hcell 2).2 (by decide))))
  refine ⟨⟨x, ho, hx, R.odd 0, R.odd 1, R.even 2, R.odd_pos 0,
    (rOdd 0 0).1 (by decide), (rOdd 1 1).2 (by decide), (rOdd 2 1).1 (by decide),
    (rEven 3 2).2 (by decide), (rEven 4 2).1 (by decide), H, I,
    hHdeg, hIdeg, hHn, hIn, hH0, hI0,
    F.even 0, F.even 1, F.even 2, a.coeff 6, F.even_pos 0, hα,
    ⟨(sEven 0 1 (by decide)).2 (by decide), (sEven 1 1 (by decide)).1 (by decide)⟩,
    ⟨(sEven 2 2 (by decide)).2 (by decide), (sEven 3 2 (by decide)).1 (by decide)⟩,
    hfaxis, hBu, hBpos (by decide) (by decide), hBpos (by decide) (by decide), hlp,
    hg, href, hI, hH, ?_⟩⟩
  rw [infinityGrowthSpectrum_difference K hp,
    show oddAxis B.core = _ from href]
  ring

end SPR.N7
