import SPR.N7.ZeroWidthProjectiveBudget

/-!
# Common normalization of both projective Taylor factors

Both squared spectra are divided by the same square of their
nonzero constant amplitude. The contact and early scaling
multiply to exactly that amplitude, preserving the true width.
-/

namespace SPR.N7

open Polynomial

/-- The projective lower cubic at its true negative factors. -/
theorem zeroWidth_lowerCubic_factor {B F x : ℝ} (hB : 0 < B) (hF : 0 < F) (hx : 0 < x) :
    (X + C B) * (X + C F) * (X - C x) =
      C (B * F * x) * zeroWidthLower x⁻¹ (B⁻¹ + F⁻¹) (B⁻¹ * F⁻¹) := by
  apply Polynomial.funext
  intro z
  simp only [zeroWidthLower, eval_add, eval_neg, eval_one, eval_mul, eval_sub, eval_C,
    eval_pow, eval_X]
  field_simp [hB.ne', hF.ne', hx.ne']
  ring

/-- The positive amplitude at zero is common to the two
factors, so both normalized squares have the same width fee. -/
theorem zeroWidth_normalized_taylor_identity {A μ : ℝ} {D G I W C₁ C₂ C₃ : ℝ[X]}
    (hA : 0 < A) {a g : ℝ} (hscale : g * a = A)
    (hD : D = C A * C₁) (hG : G = C g * C₂) (hI : I = C (a ^ 2) * C₃)
    (hS : D ^ 2 - G ^ 2 * I = C μ * (X * (X - 1) * W)) :
    C₁ ^ 2 - C₂ ^ 2 * C₃ = C (μ / A ^ 2) * (X * (X - 1) * W) := by
  rw [hD, hG, hI] at hS
  apply Polynomial.funext
  intro z
  have hh := congrArg (eval z) hS
  simp only [eval_pow, eval_sub, eval_mul, eval_add, eval_X, eval_C, eval_one] at hh ⊢
  field_simp [hA.ne']
  rw [← hscale] at hh ⊢
  linear_combination hh

end SPR.N7
