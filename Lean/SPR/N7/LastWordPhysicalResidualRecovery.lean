import SPR.N7.LastWordZeroConstantChart
import SPR.N7.DirectLastNormalizedChart
import SPR.N7.LastWordLateHeightCharge

/-!
# A normalized chart determines the original residual exactly

At each of the original three poles the same two contact spectra
have equal values. The normalized spectrum therefore fixes the
actual degree-two residual at three distinct positions.
-/

namespace SPR.N7

open Polynomial

/-- One pole retains the original residual after undoing the common
positive scale on all positions. -/
theorem lastWord_residual_at_normalized_pole {p s a d e f l A k γ G : ℝ}
    (hl : 0 < l) (hd : p ≠ d) (he : p ≠ e)
    (hPhys : γ * ((p - s) * (p - a) * (p - f)) ^ 2 = ((p - d) * (p - e)) ^ 2 * G)
    (hNorm : ((p / l - s / l) * (p / l - a / l) * (p / l - f / l)) ^ 2 =
      ((p / l - d / l) * (p / l - e / l)) ^ 2 * (k ^ 2 * ((p / l - A) ^ 2 + 4))) :
    G = γ * k ^ 2 * lastWordLateDistanceSq (l * A) (2 * l) p := by
  have hn : ((p - s) * (p - a) * (p - f)) ^ 2 =
      ((p - d) * (p - e)) ^ 2 * (k ^ 2 * lastWordLateDistanceSq (l * A) (2 * l) p) := by
    unfold lastWordLateDistanceSq
    field_simp [hl.ne'] at hNorm
    linear_combination hNorm
  rw [hn] at hPhys
  apply (mul_left_inj' (pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hd) (sub_ne_zero.mpr he)))).mp
  linear_combination -hPhys

/-- Three actual reference poles identify the entire physical
residual and link the two upper jets to its same normalization. -/
theorem lastWord_physical_residual_recovery {p : Fin 3 → ℝ} {s a d e f l A k γ ρ : ℝ}
    {G W : ℝ[X]} (hp : Function.Injective p) (hl : 0 < l) (hG : G.natDegree ≤ 2)
    (hd : ∀ i, p i ≠ d) (he : ∀ i, p i ≠ e)
    (hSpec : C γ * ((X - C s) * (X - C a) * (X - C f)) ^ 2 -
      ((X - C d) * (X - C e)) ^ 2 * G = C ρ * sourceTriple (p 0) (p 1) (p 2) * W)
    (hNorm : ∀ i : Fin 3,
      ((p i / l - s / l) * (p i / l - a / l) * (p i / l - f / l)) ^ 2 =
        ((p i / l - d / l) * (p i / l - e / l)) ^ 2 * (k ^ 2 * ((p i / l - A) ^ 2 + 4))) :
    G = C (γ * k ^ 2) * ((X - C (l * A)) ^ 2 + C ((2 * l) ^ 2)) := by
  let R : ℝ[X] := C (γ * k ^ 2) * ((X - C (l * A)) ^ 2 + C ((2 * l) ^ 2))
  have hR : R.natDegree ≤ 2 := by unfold R; compute_degree
  apply eq_of_natDegree_lt_card_of_eval_eq G R hp _
    (max_lt (hG.trans_lt (by decide)) (hR.trans_lt (by decide)))
  intro i
  have hroot : (sourceTriple (p 0) (p 1) (p 2)).eval (p i) = 0 := by
    rw [sourceTriple_eval]
    fin_cases i <;> simp
  have hh := congrArg (eval (p i)) hSpec
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hroot, zero_mul, mul_zero] at hh
  have hm := lastWord_residual_at_normalized_pole hl (hd i) (he i) (sub_eq_zero.mp hh) (hNorm i)
  simpa only [R, eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X, lastWordLateDistanceSq] using hm

/-- The common zero-constant chart returns the exact physical
residual center and radius for that same source. -/
theorem LastWordZeroConstantChart.physical_residual {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (N : LastWordZeroConstantChart p x) {G W : ℝ[X]} {γ ρ : ℝ}
    (hp : Function.Injective p) (hG : G.natDegree ≤ 2)
    (hd : ∀ i, p i ≠ x 4) (he : ∀ i, p i ≠ x 5)
    (hSpec : C γ * ((X - C (x 0)) * (X - C (x 1)) * (X - C (x 6))) ^ 2 -
      ((X - C (x 4)) * (X - C (x 5))) ^ 2 * G = C ρ * sourceTriple (p 0) (p 1) (p 2) * W) :
    G = C (γ * N.amp ^ 2) * ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2)) := by
  apply lastWord_physical_residual_recovery hp N.scale_pos hG hd he hSpec
  intro i
  fin_cases i
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (p 0 / N.scale))
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (p 1 / N.scale))
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (p 2 / N.scale))

/-- The direct positive-constant chart returns the exact physical
residual of the same five lower contacts. -/
theorem DirectLastNormalizedChart.physical_residual {K : SPR.General.Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) (hb : b.natDegree ≤ 7)
    (hd : ∀ i, Q.p i ≠ Q.x 4) (he : ∀ i, Q.p i ≠ Q.x 5) :
    Q.H = C (Q.gain * N.amp ^ 2) * ((X - C (N.scale * N.center)) ^ 2 + C ((2 * N.scale) ^ 2)) := by
  have hSpec := Q.square_difference hb
  rw [← one_mul (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K), ← C_1,
    ← mul_assoc] at hSpec
  apply lastWord_physical_residual_recovery Q.p_order.injective N.scale_pos Q.residual_degree
    hd he hSpec
  intro i
  fin_cases i
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (Q.p 0 / N.scale))
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (Q.p 1 / N.scale))
  · simpa only [sub_self, zero_mul, mul_zero, sub_eq_zero] using
      (N.spectrum (Q.p 2 / N.scale))

end SPR.N7
