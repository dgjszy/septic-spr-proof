import SPR.N7.LastWordCayleyRootReadouts

/-!
# Recovering ordinary width coefficients from the two Cayley sheets

The two sheet products of the real residue and its conjugate pair
produce a cubic in the original squared-frequency variable.
Its vanishing quadratic and nonnegative linear coefficients give
the exact two scalar tests of the same residual root product.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The physical one-variable cubic read from the residual factor. -/
noncomputable def directResidualWidthShape (A x δ σ : ℝ) : ℝ[X] :=
  (X + C (x - A)) *
    (C δ * (X - C A) ^ 2 + C (σ * (δ - 1)) * (X - C A) + C ((1 + δ) ^ 2 - σ ^ 2))

/-- The exact quadratic and linear ordinary width coefficients
of the cubic recovered from the same two sheet products. -/
theorem directResidualWidthShape_coeff (A x δ σ : ℝ) :
    (directResidualWidthShape A x δ σ).coeff 2 = δ * (x - 3 * A) + σ * (δ - 1) ∧
    (directResidualWidthShape A x δ σ).coeff 1 =
      (1 + δ) ^ 2 - σ ^ 2 + δ * (3 * A ^ 2 - 2 * A * x) + σ * (δ - 1) * (x - 2 * A) := by
  let f := δ * (x - 3 * A) + σ * (δ - 1)
  let g := (1 + δ) ^ 2 - σ ^ 2 + δ * (3 * A ^ 2 - 2 * A * x) + σ * (δ - 1) * (x - 2 * A)
  let z := (x - A) * (δ * A ^ 2 - σ * (δ - 1) * A + (1 + δ) ^ 2 - σ ^ 2)
  have he : directResidualWidthShape A x δ σ = C δ * X ^ 3 + C f * X ^ 2 + C g * X + C z := by
    simp only [directResidualWidthShape, f, g, z, map_add, map_sub, map_mul, map_pow, map_one]
    norm_num only [map_ofNat]
    ring
  rw [he]
  constructor
  · change (C δ * X ^ 3 + C f * X ^ 2 + C g * X + C z).coeff 2 = f
    norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  · change (C δ * X ^ 3 + C f * X ^ 2 + C g * X + C z).coeff 1 = g
    norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- The same actual missing quadratic-width coefficient and positive
scaling give the two root inequalities, including a zero linear width. -/
theorem directResidual_ordinary_readouts {W : ℝ[X]} {A x δ σ μ : ℝ}
    (hμ : 0 < μ) (he : W = C μ * directResidualWidthShape A x δ σ)
    (h₂ : W.coeff 2 = 0) (h₁ : 0 ≤ W.coeff 1) :
    (1 - δ) * σ = δ * (x - 3 * A) ∧
      0 ≤ (1 + δ) ^ 2 - σ ^ 2 - δ * (x ^ 2 - 3 * A * x + 3 * A ^ 2) := by
  obtain ⟨hQ, hL⟩ := directResidualWidthShape_coeff A x δ σ
  rw [he, coeff_C_mul, hQ] at h₂
  have hl : δ * (x - 3 * A) + σ * (δ - 1) = 0 := (mul_eq_zero.mp h₂).resolve_left hμ.ne'
  have hs : (1 - δ) * σ = δ * (x - 3 * A) := by linear_combination -hl
  refine ⟨hs, ?_⟩
  rw [he, coeff_C_mul, hL] at h₁
  have hp := nonneg_of_mul_nonneg_right h₁ hμ
  have hx :
      (1 + δ) ^ 2 - σ ^ 2 + δ * (3 * A ^ 2 - 2 * A * x) + σ * (δ - 1) * (x - 2 * A) =
        (1 + δ) ^ 2 - σ ^ 2 - δ * (x ^ 2 - 3 * A * x + 3 * A ^ 2) := by
    linear_combination (x - 2 * A) * hl
  rwa [hx] at hp

/-- The reflected affine factor evaluates in the same ordinary variable. -/
theorem lastWordCayley_linear_pair {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (q - r) * (-q⁻¹ - r) = -r * ((q - q⁻¹) + (r⁻¹ - r)) := by
  field_simp [hq, hr]
  ring

/-- The residual conjugate pair evaluates to one quadratic in the
same relative frequency, with no dependence on the choice of sheet. -/
theorem lastWordCayley_quadratic_pair {q : ℝ} (hq : q ≠ 0) (σ δ : ℝ) :
    (q ^ 2 + σ * q + δ) * ((-q⁻¹) ^ 2 + σ * (-q⁻¹) + δ) =
      δ * (q - q⁻¹) ^ 2 + σ * (δ - 1) * (q - q⁻¹) + (1 + δ) ^ 2 - σ ^ 2 := by
  field_simp [hq]
  ring

/-- The fixed leading coefficient of the sextic reads the product
of the three genuine reference roots and the three residual roots. -/
theorem lastWordCayley_conjugate_root_product {k r δ u v w : ℝ}
    (hk : 0 < k) (hconst : 1 - k = -(1 + k) * (u * v * w) * (r * δ)) :
    r * δ * u * v * w = (k - 1) / (1 + k) ∧ r * δ * u * v * w < 1 := by
  have hden : 0 < 1 + k := add_pos zero_lt_one hk
  have he : r * δ * u * v * w = (k - 1) / (1 + k) := by
    apply (eq_div_iff hden.ne').mpr
    linear_combination hconst
  refine ⟨he, ?_⟩
  rw [he]
  exact (div_lt_one hden).mpr (by linarith)

end SPR.N7
