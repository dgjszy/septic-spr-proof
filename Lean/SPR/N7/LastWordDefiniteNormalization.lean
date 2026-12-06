import SPR.N7.LastWordSquareResidualBridge

/-!
# Positive frequency normalization of the actual definite residual

Completing the square fixes the residual's real part and its
positive imaginary radius. Rescaling the same seven positions by
one positive constant normalizes that radius to two. The ordinary
width coefficients and their vanishing coordinates are preserved.
-/

namespace SPR.N7

open Polynomial

/-- One exact completion of the lower residual square, with positive radius. -/
theorem lastWord_definite_residual_form {H : ℝ[X]}
    (hH : H.natDegree ≤ 2) (h₂ : 0 < H.coeff 2) (h₁ : H.coeff 1 < 0)
    (hd : H.coeff 1 ^ 2 < 4 * H.coeff 0 * H.coeff 2) :
    ∃ A > 0, ∃ B > 0, ∀ t : ℝ,
      H.eval t = H.coeff 2 * ((t - A) ^ 2 + B ^ 2) := by
  let A := -H.coeff 1 / (2 * H.coeff 2)
  let D := (4 * H.coeff 0 * H.coeff 2 - H.coeff 1 ^ 2) / (4 * H.coeff 2 ^ 2)
  let B := Real.sqrt D
  have hA : 0 < A := div_pos (neg_pos.mpr h₁) (mul_pos (by norm_num) h₂)
  have hD : 0 < D := div_pos (sub_pos.mpr hd) (mul_pos (by norm_num) (sq_pos_of_pos h₂))
  have hB : 0 < B := Real.sqrt_pos.mpr hD
  have hB₂ : B ^ 2 = D := Real.sq_sqrt hD.le
  refine ⟨A, hA, B, hB, fun t ↦ ?_⟩
  rw [motionQuadratic_eval hH, hB₂]
  unfold A D
  field_simp [h₂.ne']
  ring

/-- The ordinary affine rescaling at the lower residual amplitude
uses half the imaginary radius as the one positive frequency scale. -/
theorem lastWord_definite_residual_unit_height {H : ℝ[X]} {γ A B : ℝ}
    (hγ : 0 < γ) (hB : 0 < B)
    (hH : ∀ t : ℝ, H.eval t = H.coeff 2 * ((t - A) ^ 2 + B ^ 2)) :
    let l := B / 2
    let k₂ := H.coeff 2 / γ
    ∀ t : ℝ, H.eval (l * t) / (γ * l ^ 2) = k₂ * ((t - A / l) ^ 2 + 4) := by
  let l := B / 2
  have hl : 0 < l := div_pos hB (by norm_num)
  dsimp only
  intro t
  change H.eval (l * t) / (γ * l ^ 2) = (H.coeff 2 / γ) * ((t - A / l) ^ 2 + 4)
  rw [hH]
  field_simp [hγ.ne', hl.ne']
  unfold l
  ring

/-- A physical half-axis rescaling keeps each ordinary coefficient
up to an explicitly positive factor. -/
theorem lastWord_width_scale_coeff (W : ℝ[X]) {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m) (i : ℕ) :
    (C m * W.comp (C l * X)).coeff i = (m * l ^ i) * W.coeff i := by
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  ring

/-- The exact lower spectrum after the one positive rescaling of
all its physical contact positions and actual reference poles. -/
theorem lastWord_definite_residual_scale {p q w s a d e f γ σ A B : ℝ} {W H : ℝ[X]}
    (hγ : 0 < γ) (hB : 0 < B)
    (hH : ∀ t : ℝ, H.eval t = H.coeff 2 * ((t - A) ^ 2 + B ^ 2))
    (hS : C γ * ((X - C s) * (X - C a) * (X - C f)) ^ 2 -
      ((X - C d) * (X - C e)) ^ 2 * H = C σ * sourceTriple p q w * W) :
    let l := B / 2
    let k₂ := H.coeff 2 / γ
    let W' := C (σ / (γ * l ^ 3)) * W.comp (C l * X)
    ∀ t : ℝ,
      ((t - s / l) * (t - a / l) * (t - f / l)) ^ 2 -
          ((t - d / l) * (t - e / l)) ^ 2 * (k₂ * ((t - A / l) ^ 2 + 4)) =
        (p / l - t) * (q / l - t) * (w / l - t) * W'.eval t := by
  let l := B / 2
  have hl : 0 < l := div_pos hB (by norm_num)
  dsimp only
  intro t
  have h := congrArg (eval (l * t)) hS
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, sourceTriple_eval] at h
  have hH' := lastWord_definite_residual_unit_height hγ hB hH t
  change H.eval (l * t) / (γ * l ^ 2) = (H.coeff 2 / γ) * ((t - A / l) ^ 2 + 4) at hH'
  change ((t - s / l) * (t - a / l) * (t - f / l)) ^ 2 -
      ((t - d / l) * (t - e / l)) ^ 2 * ((H.coeff 2 / γ) * ((t - A / l) ^ 2 + 4)) =
    (p / l - t) * (q / l - t) * (w / l - t) *
      (C (σ / (γ * l ^ 3)) * W.comp (C l * X)).eval t
  rw [← hH']
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  generalize H.eval (l * t) = E at h ⊢
  generalize W.eval (l * t) = Z at h ⊢
  calc
    _ = (γ * ((l * t - s) * (l * t - a) * (l * t - f)) ^ 2 -
        ((l * t - d) * (l * t - e)) ^ 2 * E) / (γ * l ^ 6) := by
      field_simp [hγ.ne', hl.ne']
      <;> ring
    _ = _ := by
      rw [h]
      field_simp [hγ.ne', hl.ne']
      <;> ring

end SPR.N7
