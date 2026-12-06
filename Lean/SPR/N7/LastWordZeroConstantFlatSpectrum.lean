import SPR.N7.LastWordZeroConstantFlatWidthEndpoint
import SPR.N7.DirectFlatContactZeros

/-!
# The two flat lower polynomials of the true zero-constant branch

The common residual has an affine tilt. Its two contact equations
become one ordinary quadratic and one ordinary cubic with exact
nonvanishing top coefficients.
-/

namespace SPR.N7

open Polynomial

/-- The affine tilt of the same flat pair. -/
noncomputable def zeroConstantTilt (S D : ℝ) : ℝ[X] :=
  C (S / (1 + D)) - C (D / (1 + D)) * X

/-- The original three reference parameters fix the quadratic and
cubic expressions shared by both sheets. -/
noncomputable def zeroConstantFlatSpectra (u v w S D : ℝ) : ℝ[X] × ℝ[X] :=
  let R := C (u + v + w + u * v * w) - X
  let D₀ := X ^ 2 - C (u + v + w) * X + C (1 + u * v + v * w + u * w)
  let G := zeroConstantTilt S D
  (D₀ - G * R, -X * D₀ + C 2 * R - G * (X * R + C 2 * D₀))

/-- The tilt is the same residual reading from the product with its
physical-origin root at zero. -/
theorem zeroConstantTilt_eval {S D t : ℝ} (hD : 0 ≤ D) :
    (zeroConstantTilt S D).eval t = directResidualG (-S) D 0 t := by
  simp only [zeroConstantTilt, eval_sub, eval_C, eval_mul, eval_X,
    directResidualG, directResidualJ, zero_mul, add_zero, sub_zero]
  field_simp [(show 0 < 1 + D by positivity).ne']
  ring

/-- Both exact top coefficients stay nonzero under the same physical
pair bound. All lower ordinary coefficients are unrestricted. -/
theorem zeroConstantFlatSpectra_top {u v w S D : ℝ} (hD : 0 ≤ D) :
    let P := zeroConstantFlatSpectra u v w S D
    P.1.natDegree ≤ 2 ∧ P.2.natDegree ≤ 3 ∧
      P.1.coeff 2 = (1 + D)⁻¹ ∧ P.2.coeff 3 = -(1 + D)⁻¹ := by
  let a := S / (1 + D)
  let b := D / (1 + D)
  let N := u + v + w
  let E := N + u * v * w
  let K := 1 + u * v + v * w + u * w
  let F := zeroConstantFlatSpectra u v w S D
  have hD₀ : F.1 = C (1 - b) * X ^ 2 + C (-N + a + b * E) * X + C (K - a * E) := by
    dsimp only [F, zeroConstantFlatSpectra, zeroConstantTilt, a, b, N, E, K]
    simp only [map_sub, map_add, map_mul, map_neg, map_one]
    ring
  have hP₀ : F.2 = C (-1 + b) * X ^ 3 + C (N - a + b * (E - 2 * N)) * X ^ 2 +
      C (-K - 2 - a * (E - 2 * N) + 2 * b * K) * X + C (2 * E - 2 * a * K) := by
    dsimp only [F, zeroConstantFlatSpectra, zeroConstantTilt, a, b, N, E, K]
    simp only [map_sub, map_add, map_mul, map_neg, map_one, map_ofNat]
    ring
  have hden : 0 < 1 + D := by positivity
  have htop : 1 - b = (1 + D)⁻¹ := by
    unfold b
    field_simp [hden.ne']
    ring
  change F.1.natDegree ≤ 2 ∧ F.2.natDegree ≤ 3 ∧
    F.1.coeff 2 = (1 + D)⁻¹ ∧ F.2.coeff 3 = -(1 + D)⁻¹
  rw [hD₀, hP₀]
  refine ⟨by compute_degree, by compute_degree, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    exact htop
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
    linarith only [htop]

/-- The two polynomial evaluations are exactly the same contact
expressions supplied by the two physical sheets. -/
theorem zeroConstantFlatSpectra_eval {u v w S D t : ℝ} (hD : 0 ≤ D) :
    let P := zeroConstantFlatSpectra u v w S D
    let S₁ := u + v + w
    let S₂ := u * v + v * w + u * w
    let S₃ := u * v * w
    let g := directResidualG (-S) D 0 t
    P.1.eval t = directFilledQuadratic u v w g t ∧
      P.2.eval t = directFlatP₀ S₁ S₂ S₃ t - g * directFlatC₀ S₁ S₂ S₃ t := by
  have he := zeroConstantTilt_eval (S := S) (t := t) hD
  have hf := directFlat_filled (u := u) (v := v) (w := w)
    (g := directResidualG (-S) D 0 t) (t := t)
  simp only [zeroConstantFlatSpectra, eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_C,
    eval_neg, he, directFlatP₀, directFlatC₀, directFlatR, directFlatD₀, and_true]
  simp only [directFlatD₀, directFlatR] at hf
  constructor
  · linear_combination hf
  · ring

end SPR.N7
