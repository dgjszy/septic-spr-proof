import SPR.N7.DirectLastRows
import SPR.N7.LastWordSaturation
import SPR.General.RadiusBound.NominalAxes

/-!
# The actual five lower-odd spectra of the direct last word

The upper-even rows contribute all three squared contact factors.
The lower-even rows contribute two squared factors. Their
difference is the original ordinary even width times the
same sextic reference's even axis.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The weak spectrum sharing the original lower odd axis. -/
noncomputable def directLastSpectrum (K : Box 7) (p : ℝ[X]) (e : Bool) : ℝ[X] :=
  pairingSpectrum 7 (parityCorner K e false) p

/-- The actual parity difference keeps the ordinary even width. -/
theorem directLastSpectrum_difference (K : Box 7) {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    directLastSpectrum K p true - directLastSpectrum K p false = evenAxis p * evenWidth K := by
  unfold directLastSpectrum
  rw [septic_spectrum_axes_eq (parityCorner_mem K true false).2.1.le hp,
    septic_spectrum_axes_eq (parityCorner_mem K false false).2.1.le hp]
  simp only [evenAxis_parityCorner, oddAxis_parityCorner]
  have hW : evenWidth K = evenEnd K true - evenEnd K false := by
    apply Polynomial.funext
    intro x
    simpa only [eval_sub] using (eval_evenEnd_sub_evenEnd K x).symm
  rw [hW]
  ring

/-- The physical three-versus-two factorization at the five actual
lower-odd contacts of the final infinity word. -/
structure DirectLastSpectra (K : Box 7) (b : ℝ[X]) where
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
  gain_pos : 0 < gain
  residual_degree : H.natDegree ≤ 2
  residual_pos_zero : 0 < H.eval 0
  residual_nonneg : ∀ t ≥ 0, 0 ≤ H.eval t
  reference : evenAxis b = sourceTriple (p 0) (p 1) (p 2)
  upper_factor : directLastSpectrum K b true =
    C gain * (((X - C (x 0)) * (X - C (x 1))) * (X - C (x 6))) ^ 2
  lower_factor : directLastSpectrum K b false = ((X - C (x 4)) * (X - C (x 5))) ^ 2 * H

/-- The spectrum is read from those five actual rows of the selected
original dual witness, with all contacts and root intervals intact. -/
theorem FiniteContactWitness.direct_last_spectra {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hword : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    let hd := (infinity_reference_core_geometry hs hf D B hk).2.1
    ∃ Q : DirectLastSpectra K B.core,
      Q.x = (fun i ↦ T.frequency (directLastRow i) ^ 2) ∧
      Q.p = (axisRoots (by decide) B.monic hd B.hurwitz).even := by
  obtain ⟨_, ho, rows⟩ := T.direct_last_rows hs hf D B hk hword
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  let x (i : Fin 7) := T.frequency (directLastRow i) ^ 2
  let R := axisRoots (by decide) B.monic hd B.hurwitz
  let Q := directLastSpectrum K B.core
  have hx (i : Fin 7) : 0 < x i := sq_pos_of_pos (rows i).1
  have hp : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  have hQn (e : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (Q e).eval t :=
    infinity_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K e false) ht
  have hQpos (e : Bool) : 0 < (Q e).eval 0 := by
    have hm := parityCorner_mem K e false
    change 0 < (pairingSpectrum 7 (parityCorner K e false) B.core).eval 0
    rw [septic_spectrum_axes_of_degree hm.2.1.le hp le_rfl, zero_mul, zero_mul, add_zero,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    exact mul_pos (evenAxis_coeff_zero_pos B.monic B.hurwitz)
      (evenAxis_coeff_zero_pos hm.1 (hs _ hm))
  have hQd (e : Bool) : (Q e).natDegree ≤ 6 :=
    (infinity_spectrum_degree_and_coeff (parityCorner_mem K e false).2.1.le hd.le).1
  have hcontact (i : Fin 7) (hio : directLastOdd i = false) :
      (Q (directLastEven i)).eval (x i) = 0 := by
    obtain ⟨_, _, _, hden⟩ := rows i
    have hi : directLastRow i ∈ finiteContactIndices (numeratorPoly D.weak) := by
      rw [(physicalPhaseWordKind_geometry hs hf D B).1, hk]
      let j : Fin PhaseWordKind.infinity.rows := ⟨i.val, i.isLt⟩
      have hj : PhaseWordKind.rowIndex .infinity j = directLastRow i := by
        apply Fin.ext
        simp [PhaseWordKind.rowIndex, PhaseWordKind.offset, j, directLastRow]
      rw [← hj]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hz := T.infinity_core_spectrum_zero hs hf D B hk hi
    rw [hden, hio] at hz
    exact hz
  obtain ⟨γ, hγ, hupper⟩ := lastWord_three_contact_factor (hQd true) (hQpos true)
    (hQn true) (hx 0) (ho (show (0 : Fin 7) < 1 by decide))
    (ho (show (1 : Fin 7) < 6 by decide)) (hcontact 0 (by decide))
    (hcontact 1 (by decide)) (hcontact 6 (by decide))
  obtain ⟨H, _, hHd, hHpos, hHn, hlower⟩ :=
    weak_spectrum_two_contact_residual (hQpos false) (hQn false) (hx 4)
      (ho (show (4 : Fin 7) < 5 by decide)) (hcontact 4 (by decide)) (hcontact 5 (by decide))
  have hHdeg : H.natDegree ≤ 2 := by have h := hQd false; omega
  obtain ⟨_, hBe, _⟩ := sextic_axes_as_factors B.monic hd B.hurwitz
  have rEven (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastReferenceCell i → R.even j < x i) ∧
        (directLastReferenceCell i < 2 * j.val + 1 → x i < R.even j) :=
    sextic_even_root_cell B.monic hd B.hurwitz j (rows i).1 (rows i).2.1
  exact ⟨⟨R.even, x, hx, ho, R.even_order, R.even_pos 0, (rEven 0 0).1 (by decide),
    (rEven 1 1).2 (by decide), (rEven 4 1).1 (by decide), (rEven 5 2).2 (by decide),
    (rEven 6 2).1 (by decide), H, γ, hγ, hHdeg, hHpos, hHn, hBe, hupper, hlower⟩, rfl, rfl⟩

end SPR.N7
