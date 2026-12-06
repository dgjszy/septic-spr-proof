import SPR.N7.DirectLastFeeReadings
import SPR.N7.LastWordScalarPoleRatio
import SPR.N7.LastWordSquareResidualBridge

/-!
# Strict positive-definite residual for the actual direct last word

The two latest reference values come from the same lower
odd source. Their ratio uses the actual reference gain, then
cancels both that gain and the common square amplitude.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- Two scalar spectral equalities read the same exact ratio. -/
theorem lastWord_ratio_from_spectral_heights {q w A B G F Pq Pw γ κ : ℝ}
    (hw : 0 < w) (hA : 0 < A) (hF : 0 < F) (hPq : 0 < Pq) (hγ : 0 < γ)
    (hqeq : γ * Pq ^ 2 = q * κ * A * G)
    (hweq : γ * Pw ^ 2 = w * κ * B * F) :
    B / A = q / w * (Pw / Pq) ^ 2 * (G / F) := by
  apply (div_eq_iff hA.ne').mpr
  rw [div_pow]
  field_simp [hw.ne', hF.ne', hPq.ne']
  apply mul_right_cancel₀ hγ.ne'
  linear_combination w * B * F * hqeq - q * A * G * hweq

variable {K : Box 7} {b : ℝ[X]} {Q : DirectLastSpectra K b}

/-- The original lower spectrum forces the strict ratio at the last
two reference poles on the same fixed choice of roots. -/
theorem DirectLastSourceRoots.late_residual_ratio (R : DirectLastSourceRoots Q)
    (hb : b.natDegree ≤ 7) :
    Q.H.eval (Q.p 1) / (Q.p 1) ^ 2 < Q.H.eval (Q.p 2) / (Q.p 2) ^ 2 := by
  let p := Q.p 1
  let w := Q.p 2
  let a := Q.x 0
  let b₀ := Q.x 1
  let c := Q.x 4
  let d := Q.x 5
  let e := Q.x 6
  let A := (p - R.u) * (R.v - p)
  let B := (w - R.u) * (w - R.v)
  let G := (p - R.g) * (R.z - p) * (R.f - p)
  let F := (w - R.g) * (w - R.z) * (R.f - w)
  let Pq := (p - a) * (p - b₀) * (e - p)
  let Pw := (w - a) * (w - b₀) * (e - w)
  have hpa : a < p := (Q.x_order (by decide : (0 : Fin 7) < 1)).trans Q.first_p
  have hpb : b₀ < p := Q.first_p
  have hpw : p < w := Q.p_order (by decide)
  have hpc : p < c := Q.p_second
  have hcd : c < d := Q.x_order (by decide)
  have hdw : d < w := Q.second_p
  have hwe : w < e := Q.p_last
  have hp : 0 < p := Q.p_pos.trans (Q.p_order (by decide : (0 : Fin 3) < 1))
  have hw : 0 < w := hp.trans hpw
  have hA : 0 < A := mul_pos (sub_pos.mpr R.u_middle) (sub_pos.mpr R.middle_v)
  have hF : 0 < F := mul_pos (mul_pos (sub_pos.mpr (R.early.2.trans (hpb.trans hpw)))
    (sub_pos.mpr (R.middle.2.trans hdw))) (sub_pos.mpr (hwe.trans R.late))
  have hPq : 0 < Pq := mul_pos (mul_pos (sub_pos.mpr hpa) (sub_pos.mpr hpb))
    (sub_pos.mpr (hpw.trans hwe))
  have heval (t : ℝ) : Q.upperCubic.eval t = (t - a) * (t - b₀) * (t - e) := by
    simp only [DirectLastSpectra.upperCubic, eval_mul, eval_sub, eval_X, eval_C]
    rfl
  have hD (t : ℝ) : Q.lowerPair.eval t = (t - c) * (t - d) := by
    simp only [DirectLastSpectra.lowerPair, eval_mul, eval_sub, eval_X, eval_C]
    rfl
  have hqprice : Q.gain * Pq ^ 2 = p * R.gain * A * G := by
    have h := Q.upper_at_pole hb 1
    change Q.gain * Q.upperCubic.eval p ^ 2 = p * (oddAxis b).eval p * (oddEnd K false).eval p
      at h
    rw [heval, R.reference_odd, R.source_odd] at h
    simp only [eval_mul, eval_C, eval_sub, eval_X, sourceTriple_eval] at h
    unfold Pq A G
    linear_combination h
  have hwprice : Q.gain * Pw ^ 2 = w * R.gain * B * F := by
    have h := Q.upper_at_pole hb 2
    change Q.gain * Q.upperCubic.eval w ^ 2 = w * (oddAxis b).eval w * (oddEnd K false).eval w
      at h
    rw [heval, R.reference_odd, R.source_odd] at h
    simp only [eval_mul, eval_C, eval_sub, eval_X, sourceTriple_eval] at h
    unfold Pw B F
    linear_combination h
  have hratio := lastWord_ratio_from_spectral_heights hw hA hF hPq Q.gain_pos hqprice hwprice
  have hspec (i : Fin 3) : Q.gain * Q.upperCubic.eval (Q.p i) ^ 2 =
      (Q.lowerPair.eval (Q.p i)) ^ 2 * Q.H.eval (Q.p i) := by
    have hz : (sourceTriple (Q.p 0) (Q.p 1) (Q.p 2)).eval (Q.p i) = 0 := by
      fin_cases i <;> simp [sourceTriple_eval]
    have h := congrArg (eval (Q.p i)) (Q.square_difference hb)
    simpa only [eval_sub, eval_mul, eval_pow, eval_C, hz, zero_mul, sub_eq_zero] using h
  have hspecp : Q.gain * Pq ^ 2 = ((c - p) * (d - p)) ^ 2 * Q.H.eval p := by
    have h := hspec 1
    change Q.gain * Q.upperCubic.eval p ^ 2 =
      (Q.lowerPair.eval p) ^ 2 * Q.H.eval p at h
    rw [heval, hD] at h
    unfold Pq
    linear_combination h
  have hspecw : Q.gain * Pw ^ 2 = ((w - c) * (w - d)) ^ 2 * Q.H.eval w := by
    have h := hspec 2
    change Q.gain * Q.upperCubic.eval w ^ 2 =
      (Q.lowerPair.eval w) ^ 2 * Q.H.eval w at h
    rw [heval, hD] at h
    unfold Pw
    linear_combination h
  exact lastWord_same_source_pole_ratio R.early.1 R.early.2 R.early_u R.u_middle
    R.middle_v R.v_late R.middle.1 R.middle.2 hdw hwe R.late hp Q.gain_pos hratio hspecp hspecw

/-- The exact real residual alternative is excluded on the selected
minimum ordinary even-width face. -/
theorem DirectLastSourceRoots.definite_residual (R : DirectLastSourceRoots Q)
    (hb : b.natDegree ≤ 7) (hW : ∀ t > 0, 0 < (evenWidth K).eval t)
    (hWn : ∀ i, 0 ≤ (evenWidth K).coeff i)
    (hzero : (evenWidth K).coeff 0 = 0 ∨ (evenWidth K).coeff 2 = 0) :
    Q.H.coeff 1 < 0 ∧ Q.H.coeff 1 ^ 2 < 4 * Q.H.coeff 0 * Q.H.coeff 2 := by
  have hp := Q.p_pos.trans (Q.p_order (by decide : (0 : Fin 3) < 1))
  have hqw := Q.p_order (by decide : (1 : Fin 3) < 2)
  have htop := Q.residual_top hb
  have htop_pos : 0 < Q.H.coeff 2 := by
    rw [htop]
    exact add_pos_of_pos_of_nonneg Q.gain_pos (hWn 3)
  obtain ⟨hlin, hdisc⟩ := lastWord_residual_shape_of_late_ratio hp hqw
    Q.residual_degree Q.residual_pos_zero htop_pos Q.residual_nonneg
    (R.late_residual_ratio hb)
  have hc₀ : 0 < Q.H.coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact Q.residual_pos_zero
  have h₁ : Q.H.coeff 1 < 0 :=
    hlin.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hc₀)
      (add_pos (inv_pos.mpr hp) (inv_pos.mpr (hp.trans hqw))))
  obtain ⟨hf, hs⟩ := R.strict_divided_differences hb
  have hep : C Q.gain * Q.upperCubic ^ 2 - Q.lowerPair ^ 2 * Q.H =
      C (1 : ℝ) * sourceTriple (Q.p 0) (Q.p 1) (Q.p 2) * evenWidth K := by
    simpa only [map_one, one_mul] using Q.square_difference hb
  exact ⟨h₁, lastWord_residual_discriminant_strict Q.p_pos Q.p_first (Q.x_order (by decide))
    Q.first_p Q.p_second (Q.x_order (by decide)) Q.second_p Q.p_last Q.gain_pos zero_lt_one
    hW hWn hzero Q.residual_degree (by simpa only [one_mul] using htop) h₁ hdisc
    (Q.residual_pos_at_poles hb 0) (Q.residual_pos_at_poles hb 1)
    (Q.residual_pos_at_poles hb 2) hep hf hs⟩

end SPR.N7
