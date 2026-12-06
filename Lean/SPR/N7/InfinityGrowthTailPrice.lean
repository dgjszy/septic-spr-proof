import SPR.N7.InfinityGrowthFirstPrice
import SPR.N7.CornerComparisons

/-!
# The ordinary even width at the two reference poles

The normalized width decreases across the positive axis. This
turns the opposite signs of the same upper even end into a
strict comparison of the actual lower even readings.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- The ordinary even width divided by the cube of the
squared-frequency coordinate is antitone for a septic box. -/
theorem evenWidth_div_cube_antitone (K : Box 7) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (evenWidth K).eval v / v ^ 3 ≤ (evenWidth K).eval u / u ^ 3 := by
  have hv := hu.trans_le huv
  have hsplit {t : ℝ} (ht : 0 < t) :
      (evenWidth K).eval t / t ^ 3 =
        width K 0 / t ^ 3 + width K 2 / t ^ 2 + width K 4 / t + width K 6 := by
    simp only [evenWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    field_simp [ht.ne']
  rw [hsplit hv, hsplit hu]
  have hc₀ := div_le_div_of_nonneg_left (width_nonneg K 0) (pow_pos hu 3)
    (pow_le_pow_left₀ hu.le huv 3)
  have hc₂ := div_le_div_of_nonneg_left (width_nonneg K 2) (sq_pos_of_pos hu)
    (pow_le_pow_left₀ hu.le huv 2)
  have hc₄ := div_le_div_of_nonneg_left (width_nonneg K 4) hu huv
  exact add_le_add_left (add_le_add (add_le_add hc₀ hc₂) hc₄) _

/-- The same two upper-even signs imply the strict lower-even tail
price of the growth chart. -/
theorem growth_even_tail_price (K : Box 7) {u r : ℝ} (hu : 0 < u) (hur : u < r)
    (hUu : (evenEnd K true).eval u < 0) (hUr : 0 < (evenEnd K true).eval r) :
    -(evenEnd K false).eval r / r ^ 3 < -(evenEnd K false).eval u / u ^ 3 := by
  have hr := hu.trans hur
  have hleft : -(evenEnd K false).eval r < (evenWidth K).eval r := by
    rw [← eval_evenEnd_sub_evenEnd]
    linarith only [hUr]
  have hright : (evenWidth K).eval u < -(evenEnd K false).eval u := by
    rw [← eval_evenEnd_sub_evenEnd]
    linarith only [hUu]
  have hl := (div_lt_div_iff_of_pos_right (pow_pos hr 3)).mpr hleft
  have hmid := evenWidth_div_cube_antitone K hu hur.le
  have hr' := (div_lt_div_iff_of_pos_right (pow_pos hu 3)).mpr hright
  exact (hl.trans_le hmid).trans hr'

end SPR.N7

/-!
# A sign interval of the actual upper even cubic

A negative reading precedes two later positive readings of the same
upper even end. Its middle and last roots then enclose every point
between those two positive readings.
-/

namespace SPR.N7

open Polynomial

private theorem sourceTriple_first_lt_of_neg {f j s u : ℝ}
    (hfj : f < j) (hjs : j < s) (hu : (sourceTriple f j s).eval u < 0) : f < u := by
  by_contra! h
  rw [sourceTriple_eval] at hu
  exact hu.not_ge (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans hfj.le)))
    (sub_nonneg.mpr (h.trans (hfj.trans hjs).le)))

private theorem sourceTriple_gap_of_pos {f j s t : ℝ}
    (hjs : j < s) (hft : f < t) (ht : 0 < (sourceTriple f j s).eval t) :
    t ∈ Set.Ioo j s := by
  rw [sourceTriple_eval, mul_assoc] at ht
  have hprod : (j - t) * (s - t) < 0 := by
    by_contra! h
    have hpos : 0 < (f - t) * ((j - t) * (s - t)) := ht
    exact (not_le_of_gt hpos) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft.le) h)
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact hprod.not_ge (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans hjs.le)))
  · by_contra! h
    exact hprod.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hjs.le.trans h)) (sub_nonpos.mpr h))

/-- Two positive readings past a negative reading of a negative-leading
cubic keep the entire intervening open interval positive. -/
theorem sourceTriple_pos_between_later_readings {f j s u x y t : ℝ}
    (hfj : f < j) (hjs : j < s) (hux : u < x) (hxt : x < t) (hty : t < y)
    (hu : (sourceTriple f j s).eval u < 0) (hx : 0 < (sourceTriple f j s).eval x)
    (hy : 0 < (sourceTriple f j s).eval y) : 0 < (sourceTriple f j s).eval t := by
  have hfu := sourceTriple_first_lt_of_neg hfj hjs hu
  have hfx := hfu.trans hux
  have hfy := hfx.trans (hxt.trans hty)
  have hx' := sourceTriple_gap_of_pos hjs hfx hx
  have hy' := sourceTriple_gap_of_pos hjs hfy hy
  rw [sourceTriple_eval]
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (hfx.trans hxt))
    (sub_neg.mpr (hx'.1.trans hxt))) (sub_pos.mpr (hty.trans hy'.2))

end SPR.N7

/-!
# Two readings of the same ordinary even end

At the first odd reference pole both weak spectra enforce a
negative upper-even value. The last physical row and the middle
lower-even root enforce a positive upper-even reading at the last
reference pole. This gives the ordinary-width tail comparison.
-/

namespace SPR.N7.InfinityGrowthSpectra

open Polynomial SPR.General SPR.General.RadiusBound

private theorem upper_even_neg_at_u {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (E : InfinityGrowthSpectra K B.core) : (evenEnd K true).eval E.u < 0 := by
  let A := oddAxis B.core
  let W := X * oddWidth K
  let corner (o : Bool) := parityCorner K true o
  let Q (o : Bool) := pairingSpectrum 7 (corner o) B.core
  obtain ⟨hA, hA'⟩ := E.reference_u_simple
  obtain ⟨_, hcore, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hp := hcore.trans_le (by decide : 6 ≤ 7)
  have hS (o : Bool) (t : ℝ) (ht : 0 ≤ t) :
      (Q o).eval t = (evenAxis B.core).eval t * (evenEnd K true).eval t +
        t * A.eval t * (oddEnd K o).eval t := by
    unfold Q corner A
    rw [septic_spectrum_axes_of_degree (parityCorner_mem K true o).2.1.le hp ht,
      evenAxis_parityCorner, oddAxis_parityCorner]
  have hN (o : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (Q o).eval t :=
    infinity_core_spectrum_nonneg hs hf D B hk (parityCorner_mem K true o) ht
  have hdiff (t : ℝ) (ht : 0 ≤ t) : (Q true).eval t = (Q false).eval t + A.eval t * W.eval t := by
    rw [hS true t ht, hS false t ht, show W = X * oddWidth K by rfl, eval_mul, eval_X,
      ← eval_oddEnd_sub_oddEnd]
    ring
  have hw : 0 < W.eval E.u := by
    rw [show W = X * oddWidth K by rfl, eval_mul, eval_X]
    exact mul_pos E.u_pos (parity_widths_pos hs hf E.u_pos).2
  have hQ := upper_spectrum_pos_at_simple_width_gate E.u_pos hA hA'
    (hN false) (hN true) hdiff hw
  change 0 < (Q true).eval E.u at hQ
  rw [hS true _ E.u_pos.le, show A.eval E.u = 0 from hA, mul_zero, zero_mul, add_zero] at hQ
  by_contra! h
  have hpos : 0 < (evenAxis B.core).eval E.u * (evenEnd K true).eval E.u := hQ
  exact (not_le_of_gt hpos) (mul_nonpos_of_nonpos_of_nonneg E.reference_u_neg.le h)

/-- The same original even width gives the strict tail price at
the first odd pole and the last even pole. -/
theorem strict_tail_price {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (E : InfinityGrowthSpectra K B.core) :
    -(evenEnd K false).eval E.r / E.r ^ 3 < -(evenEnd K false).eval E.u / E.u ^ 3 := by
  have hUu := upper_even_neg_at_u hs hf D B hk E
  have huj := E.u_early.trans E.middle_gap.1
  have hjr := E.middle_gap.2.trans (E.early_v.trans (E.v_late.trans
    ((E.ordered (show (2 : Fin 5) < 3 by decide)).trans E.late_r)))
  have hUj : 0 < (evenEnd K true).eval E.j := by
    have hFj : (evenEnd K false).eval E.j = 0 := by simp [E.source_even, sourceTriple_eval]
    have hdiff := eval_evenEnd_sub_evenEnd K E.j
    rw [hFj, sub_zero] at hdiff
    rw [hdiff]
    exact (parity_widths_pos hs hf (E.u_pos.trans huj)).1
  let a := parityCorner K true false
  have ha := parityCorner_mem K true false
  let F := sourceRoots hs ha
  obtain ⟨hG, hF, _⟩ := septic_axes_as_triples ha.1 ha.2.1 (hs a ha)
  let P := sourceTriple (F.even 0) (F.even 1) (F.even 2)
  have haxis : evenEnd K true = C (a.coeff 6) * P := by
    rw [← evenAxis_parityCorner K true false]
    exact hF
  have heval (t : ℝ) : (evenEnd K true).eval t = a.coeff 6 * P.eval t := by
    rw [haxis, eval_mul, eval_C]
  have hu : P.eval E.u < 0 := by
    have h := hUu
    rw [heval] at h
    exact neg_of_mul_neg_right h hG.le
  have hj : 0 < P.eval E.j := by
    rw [heval] at hUj
    exact pos_of_mul_pos_right hUj hG.le
  have hf' : 0 < P.eval (E.x 4) := by
    have h := E.upper_last_pos
    rw [heval] at h
    exact pos_of_mul_pos_right h hG.le
  have hPr : 0 < P.eval E.r := sourceTriple_pos_between_later_readings
    (F.even_order (by decide)) (F.even_order (by decide)) huj hjr E.r_last hu hj hf'
  have hUr : 0 < (evenEnd K true).eval E.r := by
    rw [heval]
    exact mul_pos hG hPr
  exact growth_even_tail_price K E.u_pos (huj.trans hjr) hUu hUr

end SPR.N7.InfinityGrowthSpectra
