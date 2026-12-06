import SPR.N7.EightTailExclusion
import SPR.N7.InteriorWordGeometry
import SPR.N7.SepticAxisGeometry

/-!
# Exclusion of the actual word 01123446 with positive first height

The five lower contacts and the last upper contact are selected from
the original eight rows. Their open cells order the required reference
roots and the three roots of the common lower odd axis.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

set_option maxHeartbeats 1000000 in
-- The eight rows instantiate the phase and spectrum lemmas at concrete cells.
/-- An actual all-interior first-loss certificate with positive first
height cannot have word `01123446`. -/
theorem eightTail_word_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .interior)
    (hfirst : T.firstHeightPositive = true) (hword : T.phaseWord B = [0, 1, 1, 2, 3, 4, 4, 6]) :
    False := by
  let refCell : Fin 8 → ℕ := ![0, 1, 1, 2, 3, 4, 4, 6]
  let srcCell : Fin 8 → ℕ := ![1, 0, 2, 1, 4, 3, 5, 5]
  let flags : Fin 8 → Bool × Bool := ![(false, false), (true, false), (true, false),
    (true, true), (false, true), (false, false), (false, false), (true, true)]
  let x (i : Fin 8) := (T.frequency i) ^ 2
  have rows (i : Fin 8) : 0 < T.frequency i ∧
      InPhaseCell (refCell i) (rootPhase B.core (T.frequency i)) ∧
      InPhaseCell (srcCell i) (rootPhase (parityCorner K (flags i).1 (flags i).2) (T.frequency i)) ∧
      T.denominator i = parityCorner K (flags i).1 (flags i).2 := by
    have hr : (T.phaseWord B)[i.val]? = some (refCell i) := by
      rw [hword]
      fin_cases i <;> rfl
    have hsrc : (srcCell i : ℤ) = sourceCellPrediction T.firstHeightPositive i.val (refCell i) := by
      rw [hfirst]
      fin_cases i <;> rfl
    obtain ⟨hw, href, hden, hc⟩ := T.interior_word_row_geometry hs hf D B hk i hr hsrc
    have hflags : (quadrantEvenNegative (refCell i), quadrantOddNegative (refCell i)) = flags i := by
      fin_cases i <;> decide +kernel
    have he : quadrantEvenNegative (refCell i) = (flags i).1 := congrArg Prod.fst hflags
    have ho : quadrantOddNegative (refCell i) = (flags i).2 := congrArg Prod.snd hflags
    rw [he, ho] at hc
    rw [hc] at hden
    exact ⟨hw, href, hden, hc⟩
  have hcore := (interior_reference_pairing hs hf D B hk).1
  let R := axisRoots (by decide) B.monic hcore B.hurwitz
  let L := sourceRoots hs (parityCorner_mem K false false)
  let M := sourceRoots hs (parityCorner_mem K true false)
  have hcommon : M.odd = L.odd := by
    apply oddRoots_eq_of_oddAxis_eq hs (parityCorner_mem K true false)
    rw [oddAxis_parityCorner, oddAxis_parityCorner]
  have evenRef (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 1 ≤ refCell i → R.even j < x i) ∧
        (refCell i < 2 * j.val + 1 → x i < R.even j) :=
    septic_even_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have oddRef (i : Fin 8) (j : Fin 3) :
      (2 * j.val + 2 ≤ refCell i → R.odd j < x i) ∧
        (refCell i < 2 * j.val + 2 → x i < R.odd j) :=
    septic_odd_root_cell B.monic hcore B.hurwitz j (rows i).1 (rows i).2.1
  have oddSrc (i : Fin 8) (j : Fin 3) (e : Bool)
      (hc : InPhaseCell (srcCell i) (rootPhase (parityCorner K e false) (T.frequency i))) :
      let A := sourceRoots hs (parityCorner_mem K e false)
      (2 * j.val + 2 ≤ srcCell i → A.odd j < x i) ∧
        (srcCell i < 2 * j.val + 2 → x i < A.odd j) :=
    septic_odd_root_cell (parityCorner_mem K e false).1 (parityCorner_mem K e false).2.1
      (hs _ (parityCorner_mem K e false)) j (rows i).1 hc
  have hMiss (i : Fin 8) (e o : Bool) (hc : T.denominator i = parityCorner K e o) :
      (pairingSpectrum 7 (parityCorner K e o) B.core).eval (x i) = 0 := by
    have h := T.interior_core_spectrum_zero hs hf D B hk (interior_word_row_mem hs hf D B hk i)
    rwa [hc] at h
  have hLower (t : ℝ) : (oddEnd K false).eval t =
      (L.odd 0 - t) * (L.odd 1 - t) * (L.odd 2 - t) :=
    septic_odd_axis_eval (parityCorner_mem K false false).1 (parityCorner_mem K false false).2.1
      (hs _ (parityCorner_mem K false false)) t
  have atEven (e : Bool) (j : Fin 3) :
      (pairingSpectrum 7 (parityCorner K e false) B.core).eval (R.even j) =
        R.even j * (oddAxis B.core).eval (R.even j) *
          ((L.odd 0 - R.even j) * (L.odd 1 - R.even j) * (L.odd 2 - R.even j)) := by
    rw [interior_corner_spectrum_at_even_root hs hf D B hk e false (R.even_pos j).le
      (septic_even_axis_root B.monic hcore B.hurwitz j), hLower]
  have hbA : x 1 < L.odd 0 := by
    rw [← hcommon]
    exact (oddSrc 1 0 true (rows 1).2.2.1).2 (by decide)
  have hAc : L.odd 0 < x 2 := by
    rw [← hcommon]
    exact (oddSrc 2 0 true (rows 2).2.2.1).1 (by decide)
  let S₀ := pairingSpectrum 7 (parityCorner K false false) B.core
  let S₁ := pairingSpectrum 7 (parityCorner K true false) B.core
  obtain ⟨hm₀, hd₀, hzero₀⟩ := interior_core_spectrum_shape hs hf D B hk
    (parityCorner_mem K false false)
  obtain ⟨hm₁, hd₁, hzero₁⟩ := interior_core_spectrum_shape hs hf D B hk
    (parityCorner_mem K true false)
  refine eightTail_exclusion_of_lower_contacts (K := K) (P₀ := oddAxis B.core) (S₀ := S₀) (S₁ := S₁)
    (a := x 0) (b := x 1) (c := x 2) (f := x 5) (s := x 6) (z := x 7)
    (u := R.even 0) (v := R.even 1) (p := R.odd 0) (q := R.odd 1) (τ := R.odd 2)
    (A := L.odd 0) (U := L.odd 1) (C := L.odd 2)
    (sq_pos_of_pos (rows 0).1) ((evenRef 0 0).2 (by decide)) ((evenRef 1 0).1 (by decide))
    hbA hAc ((oddRef 2 0).2 (by decide)) (R.odd_before_even 0 1 (by decide))
    (R.even_before_odd 1 1 (by decide)) ((oddRef 5 1).1 (by decide))
    ((oddSrc 5 1 false (rows 5).2.2.1).2 (by decide))
    ((oddSrc 6 1 false (rows 6).2.2.1).1 (by decide)) ((oddRef 6 2).2 (by decide))
    ((oddSrc 6 2 false (rows 6).2.2.1).2 (by decide)) ((oddRef 7 2).1 (by decide))
    (septic_odd_axis_eval B.monic hcore B.hurwitz) hm₀ hd₀ hzero₀ hm₁ hd₁ hzero₁
    (fun _ ht ↦ interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K false false) ht)
    (fun _ ht ↦ interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true false) ht)
    (hMiss 0 false false (rows 0).2.2.2) (hMiss 5 false false (rows 5).2.2.2)
    (hMiss 6 false false (rows 6).2.2.2) (hMiss 1 true false (rows 1).2.2.2)
    (hMiss 2 true false (rows 2).2.2.2) (atEven false 0) (atEven true 0)
    (atEven false 1) (atEven true 1) ?_ ?_
  · intro t ht
    rw [← interior_corner_add_odd_width hs hf D B hk true ht.le]
    exact interior_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true true) ht.le
  · rw [← interior_corner_add_odd_width hs hf D B hk true (sq_nonneg _)]
    exact hMiss 7 true true (rows 7).2.2.2

end

end SPR.N7
