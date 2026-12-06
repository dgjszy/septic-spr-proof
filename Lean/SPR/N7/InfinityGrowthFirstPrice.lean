import SPR.N7.InfinityGrowthSpectra
import SPR.N7.EndFourHeightShape
import SPR.N7.EndFourHeightSecant
import SPR.N7.ProjectiveContactChart

/-!
# The strict benchmark controls the actual growth residual

The two spectra agree at the three reference odd poles, including
the physical origin. The shared four-height price then imposes
the quadratic coefficient signs on the lower residual.
-/

namespace SPR.N7.InfinityGrowthSpectra

open Polynomial SPR.General

variable {K : Box 7} {p : ℝ[X]} (E : InfinityGrowthSpectra K p)

/-- The early and late spectra agree at the same three reference poles. -/
theorem residual_values_at_poles {t : ℝ} (ht : t ∈ ({0, E.u, E.v} : Set ℝ)) :
    E.I.eval t = fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) t ^ 2 * E.H.eval t := by
  have hh : t = 0 ∨ t = E.u ∨ t = E.v := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
  have hzero : t * ((t - E.u) * (t - E.v)) = 0 := by
    rcases hh with h | h | h <;> rw [h] <;> simp
  have hl := E.u_early
  have hlm := E.ordered (show (0 : Fin 5) < 1 by decide)
  have hv0 := hlm.trans E.early_v
  have hne₀ : t ≠ E.x 0 := by
    rcases hh with rfl | rfl | rfl
    · exact (E.x_pos 0).ne
    · exact hl.ne
    · exact hv0.ne.symm
  have hne₁ : t ≠ E.x 1 := by
    rcases hh with rfl | rfl | rfl
    · exact (E.x_pos 1).ne
    · exact (hl.trans hlm).ne
    · exact E.early_v.ne.symm
  have he := congrArg (eval t) E.difference
  rw [E.early_factor, E.late_factor] at he
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at he
  rw [hzero, zero_mul] at he
  unfold fourHeightRatio
  field_simp [sub_ne_zero.mpr hne₀, sub_ne_zero.mpr hne₁]
  linear_combination he

private theorem quadratic_eval {P : ℝ[X]} (h : P.natDegree ≤ 2) (t : ℝ) :
    P.eval t = P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
  rw [eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]
  ring

/-- The same actual lower residual has positive quadratic coefficient
and is nonnegative on the entire real line once its four-contact
benchmark is strict. -/
theorem residual_shape_of_price
    (hprice : let R := fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3)
      (E.v - E.u) * Real.sqrt (R 0 * E.H.eval 0) + E.v * Real.sqrt (R E.u * E.H.eval E.u) <
        E.u * Real.sqrt (R E.v * E.H.eval E.v)) :
    0 < E.H.coeff 2 ∧ E.H.coeff 1 < 0 ∧ (∀ t : ℝ, 0 ≤ E.H.eval t) ∧
      1 < fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) 0 ∧
      fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) 0 <
        fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) E.v ∧
      fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) E.v <
        fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3) E.u := by
  have hlm := E.ordered (show (0 : Fin 5) < 1 by decide)
  have hcd := E.ordered (show (2 : Fin 5) < 3 by decide)
  simp only [quadratic_eval E.H_degree] at hprice ⊢
  have hH (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ E.H.coeff 2 * t ^ 2 + E.H.coeff 1 * t + E.H.coeff 0 := by
    rw [← quadratic_eval E.H_degree]
    exact E.H_halfAxis t ht
  have hI (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ E.I.coeff 2 * t ^ 2 + E.I.coeff 1 * t + E.I.coeff 0 := by
    rw [← quadratic_eval E.I_degree]
    exact E.I_halfAxis t ht
  refine fourHeight_residual_shape E.u_pos E.u_early hlm E.early_v E.v_late hcd hH hI ?_ hprice
  intro t ht
  rw [← quadratic_eval E.I_degree, ← quadratic_eval E.H_degree]
  exact E.residual_values_at_poles ht

end SPR.N7.InfinityGrowthSpectra

/-!
# The original four-contact source pays the strict benchmark

The common spectrum at the first odd reference pole is strictly
positive. This puts the first source root in the physical interval.
A secant of the actual reference gives the three signed terms,
which retain the same source, width, and nodes in the price.
-/

namespace SPR.N7.InfinityGrowthSpectra

open Polynomial SPR.General SPR.General.RadiusBound

variable {K : Box 7} {p : ℝ[X]} (E : InfinityGrowthSpectra K p)

/-- At each of the three reference poles the actual odd product
vanishes, leaving the reference even factor and the same source. -/
theorem late_spectrum_eval_at_pole (hp : p.natDegree ≤ 7) {t : ℝ}
    (ht : t = 0 ∨ t = E.u ∨ t = E.v) :
    (infinityGrowthSpectrum K p false).eval t =
      (evenAxis p).eval t * (evenEnd K false).eval t := by
  unfold infinityGrowthSpectrum
  rw [septic_spectrum_axes_eq (parityCorner_mem K false false).2.1.le hp,
    evenAxis_parityCorner]
  simp only [eval_add, eval_mul, eval_X]
  have hz : t * (oddAxis p).eval t = 0 := by
    rw [E.ref_odd]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rcases ht with h | h | h <;> rw [h] <;> simp
  rw [← mul_assoc, hz, zero_mul, add_zero]

/-- The first odd reference pole is a simple positive root of its
actual odd-axis polynomial. -/
theorem reference_u_simple :
    (oddAxis p).eval E.u = 0 ∧ (oddAxis p).derivative.eval E.u ≠ 0 := by
  have huv := E.u_early.trans
    ((E.ordered (show (0 : Fin 5) < 1 by decide)).trans E.early_v)
  have hA : (oddAxis p).eval E.u = 0 := by simp [E.ref_odd]
  have hA' : (oddAxis p).derivative.eval E.u ≠ 0 := by
    rw [E.ref_odd, derivative_C_mul, eval_mul, eval_C]
    simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_sub, eval_add,
      eval_mul, eval_neg, eval_one, eval_sub, eval_C, eval_X, sub_self, zero_mul, add_zero,
      neg_one_mul]
    exact mul_ne_zero E.gain_pos.ne' (neg_ne_zero.mpr (sub_ne_zero.mpr huv.ne.symm))
  exact ⟨hA, hA'⟩

/-- The strict ordinary width and simple reference root force the
actual late spectrum to be positive at the first reference pole. -/
theorem late_spectrum_pos_at_u (hs : K.Stable) (hf : ¬ K.HasSPR) (hp : p.natDegree ≤ 7) :
    0 < (infinityGrowthSpectrum K p false).eval E.u := by
  let A := oddAxis p
  let W := X * oddWidth K
  let L := infinityGrowthSpectrum K p false
  let Q := infinityGrowthSpectrum K p true
  obtain ⟨hA, hA'⟩ := E.reference_u_simple
  have hW : 0 < W.eval E.u := by
    unfold W
    rw [eval_mul, eval_X]
    exact mul_pos E.u_pos (parity_widths_pos hs hf E.u_pos).2
  have hL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L.eval t := by
    rw [show L = infinityGrowthSpectrum K p false by rfl, E.late_factor]
    simp only [eval_mul, eval_pow]
    exact mul_nonneg (sq_nonneg _) (E.H_halfAxis t ht)
  have hQ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q.eval t := by
    rw [show Q = infinityGrowthSpectrum K p true by rfl, E.early_factor]
    simp only [eval_mul, eval_pow]
    exact mul_nonneg (sq_nonneg _) (E.I_halfAxis t ht)
  have heq : Q = L + A * W := by
    have h := infinityGrowthSpectrum_difference K hp
    change Q - L = X * (A * oddWidth K) at h
    unfold W
    linear_combination h
  have hdiff (t : ℝ) (_ : 0 ≤ t) : Q.eval t = L.eval t + A.eval t * W.eval t := by
    rw [heq, eval_add, eval_mul]
  have h := upper_spectrum_pos_at_simple_width_gate E.u_pos hA hA' hL hQ hdiff hW
  change 0 < L.eval E.u
  rw [hdiff E.u E.u_pos.le, hA, zero_mul, add_zero] at h
  exact h

/-- The actual original lower-even source supplies the strict
four-contact benchmark with no change to the source or the width. -/
theorem strict_price (hs : K.Stable) (hf : ¬ K.HasSPR) (hp : p.natDegree ≤ 7) :
    let R := fourHeightRatio (E.x 0) (E.x 1) (E.x 2) (E.x 3)
    (E.v - E.u) * Real.sqrt (R 0 * E.H.eval 0) + E.v * Real.sqrt (R E.u * E.H.eval E.u) <
      E.u * Real.sqrt (R E.v * E.H.eval E.v) := by
  let B := evenAxis p
  let l := E.x 0
  let m := E.x 1
  let c := E.x 2
  let d := E.x 3
  let R := fourHeightRatio l m c d
  let Z := fun t : ℝ ↦ R t * E.H.eval t
  have hlm : l < m := E.ordered (show (0 : Fin 5) < 1 by decide)
  have hcd : c < d := E.ordered (show (2 : Fin 5) < 3 by decide)
  have hul : E.u < l := E.u_early
  have hmv : m < E.v := E.early_v
  have hvc : E.v < c := E.v_late
  have huv := hul.trans (hlm.trans hmv)
  have hv := E.u_pos.trans huv
  have hzero := E.late_spectrum_pos_at_u hs hf hp
  rw [E.late_spectrum_eval_at_pole hp (Or.inr (Or.inl rfl))] at hzero
  have hFu : (evenEnd K false).eval E.u < 0 := by
    by_contra! h
    have hz : 0 < (evenAxis p).eval E.u * (evenEnd K false).eval E.u := hzero
    exact (not_le_of_gt hz) (mul_nonpos_of_nonpos_of_nonneg E.reference_u_neg.le h)
  have hfu : E.f < E.u := by
    by_contra! hfu
    rw [E.source_even, eval_mul, eval_C, sourceTriple_eval] at hFu
    have hj := hul.trans E.middle_gap.1
    have hs' := huv.trans (hvc.trans E.last_gap.1)
    exact hFu.not_ge (mul_nonneg E.source_gain_pos.le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hfu) (sub_nonneg.mpr hj.le)) (sub_nonneg.mpr hs'.le)))
  obtain ⟨hR0, hR01, hRv⟩ := fourHeight_ratio_at_poles E.u_pos hul hlm hmv hvc hcd
  have hZ0 : 0 ≤ Z 0 := mul_nonneg (zero_lt_one.trans hR0).le (E.H_halfAxis 0 le_rfl)
  have hZu : 0 ≤ Z E.u :=
    mul_nonneg ((zero_lt_one.trans hR0).trans hR01).le (E.H_halfAxis _ E.u_pos.le)
  have hZv : 0 ≤ Z E.v := mul_nonneg hRv.le (E.H_halfAxis _ hv.le)
  have hEq {t : ℝ} (ht : t = 0 ∨ t = E.u ∨ t = E.v) :
      (E.sourceGain * B.eval t) * ((E.f - t) * (E.j - t) * (E.s - t)) =
        (l - t) * (m - t) * (c - t) * (d - t) * Z t := by
    have hne₀ : l ≠ t := by
      rcases ht with rfl | rfl | rfl
      · exact (E.x_pos 0).ne'
      · exact hul.ne.symm
      · exact (hlm.trans hmv).ne
    have hne₁ : m ≠ t := by
      rcases ht with rfl | rfl | rfl
      · exact (E.x_pos 1).ne'
      · exact (hul.trans hlm).ne.symm
      · exact hmv.ne
    calc
      _ = (infinityGrowthSpectrum K p false).eval t := by
        rw [E.late_spectrum_eval_at_pole hp ht, E.source_even, eval_mul, eval_C, sourceTriple_eval]
        unfold B
        ring
      _ = _ := by
        rw [E.late_factor]
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        let G := (t - l) * (t - m)
        let Dq := (t - c) * (t - d)
        have hG : G ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne₀.symm) (sub_ne_zero.mpr hne₁.symm)
        have hprod : (l - t) * (m - t) * (c - t) * (d - t) = G * Dq := by
          unfold G Dq
          ring
        change Dq ^ 2 * E.H.eval t =
          (l - t) * (m - t) * (c - t) * (d - t) * (Dq / G * E.H.eval t)
        rw [hprod]
        field_simp [hG]
  have hsec := fourHeight_secant_pole_sum (evenAxis_degree_le hp) E.u_pos hul (hlm.trans hmv)
    (hvc.trans hcd) E.reference_early_pos E.reference_late_pos
  exact fourHeight_price_of_source_roots E.f_pos hfu hul E.middle_gap.1 E.middle_gap.2 hmv hvc
    E.last_gap.1 E.last_gap.2 E.source_gain_pos hZ0 hZu hZv
    (by simpa only [sub_zero] using hEq (t := 0) (Or.inl rfl))
    (hEq (Or.inr (Or.inl rfl))) (hEq (Or.inr (Or.inr rfl))) hsec

end SPR.N7.InfinityGrowthSpectra
