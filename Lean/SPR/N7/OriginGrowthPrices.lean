import SPR.N7.OriginGrowthSpectra
import SPR.N7.EndFourHeightFromSpectra
import SPR.N7.InfinityGrowthTailPrice

/-!
# The strict benchmark in the actual reflected origin chart

The full reversed width enforces strict positivity at the first
odd reference pole. The common source calculation uses the
actual variable leading scale of the reflected cubic.
-/

namespace SPR.N7.OriginGrowthSpectra

open Polynomial SPR.General SPR.General.RadiusBound

variable {K : Box 7} {p : ℝ[X]} (E : OriginGrowthSpectra K p)

/-- The first odd reference pole is a simple zero in the uniform
reflected coordinate. -/
theorem reference_u_simple :
    (oddAxis (p.reflect 6)).eval E.u = 0 ∧ (oddAxis (p.reflect 6)).derivative.eval E.u ≠ 0 := by
  have huv := E.u_early.trans
    ((E.ordered (show (0 : Fin 5) < 1 by decide)).trans E.early_v)
  constructor
  · simp [E.ref_odd]
  · rw [E.ref_odd, derivative_C_mul, eval_mul, eval_C]
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_sub, eval_add,
      eval_mul, eval_neg, eval_one, eval_sub, eval_C, eval_X, sub_self, zero_mul, add_zero,
      neg_one_mul]
    exact mul_ne_zero E.gain_pos.ne' (neg_ne_zero.mpr (sub_ne_zero.mpr huv.ne.symm))

/-- The strict ordinary width and simple reference root force the
actual late spectrum to be positive at the first reference pole. -/
theorem late_spectrum_pos_at_u (hs : K.Stable) (hf : ¬ K.HasSPR) (hp : p.natDegree ≤ 6) :
    0 < (originGrowthSpectrum K p false).eval E.u := by
  let A := oddAxis (p.reflect 6)
  let W := X * reciprocalOddWidth K
  let L := originGrowthSpectrum K p false
  let Q := originGrowthSpectrum K p true
  obtain ⟨hA, hA'⟩ := E.reference_u_simple
  have hW : 0 < W.eval E.u := by
    unfold W
    rw [eval_mul, eval_X]
    exact mul_pos E.u_pos (reciprocalOddWidth_pos hs hf E.u_pos)
  have hL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := by
    rw [show L = originGrowthSpectrum K p false by rfl, E.late_factor]
    simp only [eval_mul, eval_pow]
    exact mul_nonneg (sq_nonneg _) (E.H_halfAxis t ht)
  have hQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t := by
    rw [show Q = originGrowthSpectrum K p true by rfl, E.early_factor]
    simp only [eval_mul, eval_pow]
    exact mul_nonneg (sq_nonneg _) (E.I_halfAxis t ht)
  have heq : Q = L + A * W := by
    have h := originGrowthSpectrum_difference K hp
    change Q - L = X * (A * reciprocalOddWidth K) at h
    unfold W
    linear_combination h
  have hdiff (t : ℝ) (_ : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * W.eval t := by
    rw [heq, eval_add, eval_mul]
  have h := upper_spectrum_pos_at_simple_width_gate E.u_pos hA hA' hL hQ hdiff hW
  change 0 < L.eval E.u
  rw [hdiff E.u E.u_pos.le, show A.eval E.u = 0 from hA, zero_mul, add_zero] at h
  exact h

/-- At each of the three reference poles the actual odd product
vanishes, leaving the reference even factor and the same source. -/
theorem late_spectrum_eval_at_pole (hp : p.natDegree ≤ 6) {t : ℝ}
    (ht : t ∈ ({0, E.u, E.v} : Set ℝ)) :
    (originGrowthSpectrum K p false).eval t = (evenAxis (p.reflect 6)).eval t *
      (evenAxis ((parityCorner K true true).reflect 7)).eval t := by
  let a := (parityCorner K true true).reflect 7
  let b := p.reflect 6
  have ha : a.natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le le_rfl (parityCorner_mem K true true).2.1.le)
  have hb : b.natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hp.trans (by decide)))
  change (pairingSpectrum 7 a b).eval t = (evenAxis b).eval t * (evenAxis a).eval t
  rw [septic_spectrum_axes_eq ha hb]
  simp only [eval_add, eval_mul, eval_X]
  have hh : t = 0 ∨ t = E.u ∨ t = E.v := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
  have hz : t * (oddAxis b).eval t = 0 := by
    rw [show oddAxis b = _ from E.ref_odd]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rcases hh with h | h | h <;> rw [h] <;> simp
  rw [← mul_assoc, hz, zero_mul, add_zero]

/-- The actual origin box gives the strict four-height price after
one uniform reflection, keeping the actual source scale. -/
theorem strict_price (hs : K.Stable) (hf : ¬ K.HasSPR) (hp : p.natDegree ≤ 6) :
    let R := fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3)
    (E.v - E.u) * Real.sqrt (R 0 * E.H.eval 0) + E.v * Real.sqrt (R E.u * E.H.eval E.u) <
      E.u * Real.sqrt (R E.v * E.H.eval E.v) := by
  have hp₇ : (p.reflect 6).natDegree ≤ 7 :=
    natDegree_reflect_le.trans (max_le (by decide) (hp.trans (by decide)))
  exact fourHeight_price_of_spectra E.u_pos E.u_early E.middle_gap.1 E.middle_gap.2
    E.early_v E.v_late E.last_gap.1 E.last_gap.2 E.f_pos E.source_gain_pos
    (evenAxis_degree_le hp₇) E.reference_u_neg E.reference_early_pos E.reference_late_pos
    E.source_even (E.late_spectrum_pos_at_u hs hf hp) E.late_factor
    (fun _ ht ↦ E.late_spectrum_eval_at_pole hp ht) E.H_halfAxis

end SPR.N7.OriginGrowthSpectra

/-!
# The same even-width tail price in the reflected origin chart

The reflected even width comes from the original odd width.
Its nonnegative coefficients control the two lower-even readings,
while the actual reflected corners enforce their upper signs.
-/

namespace SPR.N7.OriginGrowthSpectra

open Polynomial SPR.General SPR.General.RadiusBound

private theorem ordinaryWidth_div_cube_antitone {W : ℝ[X]} (hW : W.natDegree ≤ 3)
    (hn : ∀ i, 0 ≤ W.coeff i) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    W.eval v / v ^ 3 ≤ W.eval u / u ^ 3 := by
  have hsplit {t : ℝ} (ht : 0 < t) :
      W.eval t / t ^ 3 = W.coeff 0 / t ^ 3 + W.coeff 1 / t ^ 2 + W.coeff 2 / t + W.coeff 3 := by
    rw [eval_eq_sum_range' (show W.natDegree < 4 by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    field_simp [ht.ne']
  rw [hsplit (hu.trans_le huv), hsplit hu]
  have h₀ := div_le_div_of_nonneg_left (hn 0) (pow_pos hu 3)
    (pow_le_pow_left₀ hu.le huv 3)
  have h₁ := div_le_div_of_nonneg_left (hn 1) (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le huv 2)
  have h₂ := div_le_div_of_nonneg_left (hn 2) hu huv
  exact add_le_add_left (add_le_add (add_le_add h₀ h₁) h₂) _

private theorem upper_even_neg_at_u {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (E : OriginGrowthSpectra K B.core) :
    (evenAxis ((parityCorner K true false).reflect 7)).eval E.u < 0 := by
  let p := B.core.reflect 6
  let A := oddAxis p
  let W := X * reciprocalOddWidth K
  let hi := (parityCorner K false false).reflect 7
  let lo := (parityCorner K true false).reflect 7
  let Q := pairingSpectrum 7 hi p
  let L := pairingSpectrum 7 lo p
  obtain ⟨hA, hA'⟩ := E.reference_u_simple
  obtain ⟨_, hcore, _⟩ := origin_reference_core_geometry hs hf D B hk
  have hp : p.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le (by decide)
    (hcore.le.trans (by decide)))
  have hhi : hi.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl
    (parityCorner_mem K false false).2.1.le)
  have hlo : lo.natDegree ≤ 7 := natDegree_reflect_le.trans (max_le le_rfl
    (parityCorner_mem K true false).2.1.le)
  have hQ : ∀ t ≥ 0, 0 ≤ Q.eval t := (origin_reflected_spectrum_nonneg hs hf D B hk
    (parityCorner_mem K false false)).2
  have hL : ∀ t ≥ 0, 0 ≤ L.eval t := (origin_reflected_spectrum_nonneg hs hf D B hk
    (parityCorner_mem K true false)).2
  obtain ⟨he, ho⟩ := reciprocal_corner_axes K
  have hEq : Q - L = A * W := by
    unfold Q L A W
    rw [septic_spectrum_axes_eq hhi hp, septic_spectrum_axes_eq hlo hp,
      show evenAxis hi = evenAxis lo from he, ← show oddAxis hi - oddAxis lo = _ from ho]
    ring
  have hdiff (t : ℝ) (_ : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * W.eval t := by
    have h := congrArg (eval t) hEq
    simp only [eval_sub, eval_mul] at h
    linarith only [h]
  have hw : 0 < W.eval E.u := by
    unfold W
    rw [eval_mul, eval_X]
    exact mul_pos E.u_pos (reciprocalOddWidth_pos hs hf E.u_pos)
  have h := upper_spectrum_pos_at_simple_width_gate E.u_pos hA hA' hL hQ hdiff hw
  change 0 < Q.eval E.u at h
  rw [hdiff E.u E.u_pos.le, show A.eval E.u = 0 from hA, zero_mul, add_zero] at h
  unfold L at h
  rw [septic_spectrum_axes_of_degree hlo hp E.u_pos.le,
    show (oddAxis p).eval E.u = 0 from hA, mul_zero, zero_mul, add_zero] at h
  by_contra! hn
  have hp' : 0 < (evenAxis p).eval E.u * (evenAxis lo).eval E.u := h
  exact (not_le_of_gt hp') (mul_nonpos_of_nonpos_of_nonneg E.reference_u_neg.le hn)

/-- The ordinary reflected even width gives the strict tail fee at
the same first odd and last even reference poles. -/
theorem strict_tail_price {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (E : OriginGrowthSpectra K B.core) :
    let F := evenAxis ((parityCorner K true true).reflect 7);
    -F.eval E.r / E.r ^ 3 < -F.eval E.u / E.u ^ 3 := by
  let F := evenAxis ((parityCorner K true true).reflect 7);
  let U := evenAxis ((parityCorner K true false).reflect 7)
  let W := reciprocalEvenWidth K
  have hUu : U.eval E.u < 0 := upper_even_neg_at_u hs hf D B hk E
  have huj := E.u_early.trans E.middle_gap.1
  have hjr := E.middle_gap.2.trans (E.early_v.trans (E.v_late.trans
    ((E.ordered (show (2 : Fin 5) < 3 by decide)).trans E.late_r)))
  have hr := E.u_pos.trans (huj.trans hjr)
  have hgap : U - F = W := (reciprocal_corner_even_gap K true).2
  have hgapEval (t : ℝ) : U.eval t - F.eval t = W.eval t := by
    simpa only [eval_sub] using congrArg (eval t) hgap
  have hUj : 0 < U.eval E.j := by
    have hFj : F.eval E.j = 0 := by
      change (evenAxis ((parityCorner K true true).reflect 7)).eval E.j = 0
      simp [E.source_even, sourceTriple_eval]
    have he := hgapEval E.j
    rw [hFj, sub_zero] at he
    rw [he]
    exact reciprocalEvenWidth_pos hs hf (E.u_pos.trans huj)
  let a := parityCorner K true false
  have ha := parityCorner_mem K true false
  let Ra := sourceRoots hs ha
  let R := septicReflectedAxisRoots ha.1 ha.2.1 (hs a ha)
  let P := sourceTriple (R.even 0) (R.even 1) (R.even 2)
  let g := Ra.odd 0 * Ra.odd 1 * Ra.odd 2
  obtain ⟨hg, _, hU, _⟩ := septic_reflected_axes_as_triples ha.1 ha.2.1 (hs a ha)
  have heval (t : ℝ) : U.eval t = g * P.eval t := by
    rw [show U = C g * P from hU, eval_mul, eval_C]
  have hu : P.eval E.u < 0 := by
    have h := hUu
    rw [heval] at h
    exact neg_of_mul_neg_right h hg.le
  have hj : 0 < P.eval E.j := by
    rw [heval] at hUj
    exact pos_of_mul_pos_right hUj hg.le
  have hf' : 0 < P.eval (E.x 4) := by
    have h : 0 < U.eval (E.x 4) := E.upper_last_pos
    rw [heval] at h
    exact pos_of_mul_pos_right h hg.le
  have hPr : 0 < P.eval E.r := sourceTriple_pos_between_later_readings
    (R.even_order (by decide)) (R.even_order (by decide)) huj hjr E.r_last hu hj hf'
  have hUr : 0 < U.eval E.r := by rw [heval]; exact mul_pos hg hPr
  have hW : W.natDegree ≤ 3 := natDegree_reflect_le.trans (max_le le_rfl
    ((oddWidth_degree K).trans (by decide : 2 ≤ 3)))
  have hWc (i : ℕ) : 0 ≤ W.coeff i := by
    unfold W reciprocalEvenWidth
    rw [coeff_reflect]
    exact oddWidth_coeff_nonneg K _
  have hleft : -F.eval E.r < W.eval E.r := by rw [← hgapEval]; linarith only [hUr]
  have hright : W.eval E.u < -F.eval E.u := by rw [← hgapEval]; linarith only [hUu]
  have h₁ := (div_lt_div_iff_of_pos_right (pow_pos hr 3)).mpr hleft
  have h₂ := ordinaryWidth_div_cube_antitone hW hWc E.u_pos (huj.trans hjr).le
  have h₃ := (div_lt_div_iff_of_pos_right (pow_pos E.u_pos 3)).mpr hright
  exact (h₁.trans_le h₂).trans h₃

end SPR.N7.OriginGrowthSpectra
