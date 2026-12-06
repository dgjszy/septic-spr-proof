import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Extracting the first two ordinary width budgets at zero constant width

The identities use only the first four coefficients of one
exact polynomial equation. The truncated Taylor coefficients
are obtained from the squared residual and finite arithmetic.
-/

namespace SPR.N7

open Polynomial

/-- The normalized contribution of the physical lower square. -/
noncomputable def zeroWidthLower (n S L : ℝ) : ℝ[X] :=
  -1 + C (n - S) * X + C (n * S - L) * X ^ 2 + C (n * L) * X ^ 3

/-- The normalized contact polynomial in the zero-width chart. -/
noncomputable def zeroWidthContact (A₁ A₂ : ℝ) : ℝ[X] :=
  1 - C A₁ * X + C A₂ * X ^ 2

/-- The squared early Taylor readout through ordinary degree two. -/
noncomputable def zeroWidthEarly (k j : ℝ) : ℝ[X] :=
  1 + C (2 * k) * X + C (k ^ 2 + 2 * j) * X ^ 2

/-- The second Taylor payment after the constant and linear
terms cancel. -/
noncomputable def zeroWidthD₂ (k j n S L A₂ : ℝ) : ℝ :=
  j - k * (k + n - S) + A₂ - L + n * S

/-- The third Taylor payment after the same two cancellations. -/
noncomputable def zeroWidthD₃ (k j n S L A₂ : ℝ) : ℝ :=
  -(2 * k + n - S) * j + A₂ * k + n * L

private theorem zeroWidth_mul_coeff (P Q : ℝ[X]) (n : ℕ) :
    (P * Q).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * Q.coeff (n - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ P.coeff i * Q.coeff j) n]

private theorem zeroWidth_mul_coeff_one (P Q : ℝ[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [zeroWidth_mul_coeff]
  norm_num [Finset.sum_range_succ]

private theorem zeroWidth_mul_coeff_two (P Q : ℝ[X]) :
    (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [zeroWidth_mul_coeff]
  norm_num [Finset.sum_range_succ]

private theorem zeroWidth_mul_coeff_three (P Q : ℝ[X]) :
    (P * Q).coeff 3 = P.coeff 0 * Q.coeff 3 + P.coeff 1 * Q.coeff 2 +
      P.coeff 2 * Q.coeff 1 + P.coeff 3 * Q.coeff 0 := by
  rw [zeroWidth_mul_coeff]
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
/-- The zero constant width makes the first jets agree and
gives the next two exact ordinary width equations. -/
theorem zeroWidth_taylor_readout {k j n S L A₁ A₂ μ : ℝ} {W : ℝ[X]}
    (h₀ : W.coeff 0 = 0)
    (hS : zeroWidthLower n S L ^ 2 - zeroWidthContact A₁ A₂ ^ 2 * zeroWidthEarly k j =
      C μ * (X * (X - 1) * W)) :
    let D₂ := zeroWidthD₂ k j n S L A₂
    let D₃ := zeroWidthD₃ k j n S L A₂
    A₁ = k + n - S ∧ μ * W.coeff 1 = 2 * D₂ ∧
      μ * W.coeff 2 = 2 * (D₃ + (1 - n + S) * D₂) := by
  let D₂ := zeroWidthD₂ k j n S L A₂
  let D₃ := zeroWidthD₃ k j n S L A₂
  have hSf : zeroWidthLower n S L ^ 2 - zeroWidthContact A₁ A₂ ^ 2 * zeroWidthEarly k j =
      C μ * (X ^ 2 * W - X * W) := by
    rw [hS]
    ring
  have he₁ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 1) hSf
  have he₂ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 2) hSf
  have he₃ := congrArg (fun Q : ℝ[X] ↦ Q.coeff 3) hSf
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul] at he₁ he₂ he₃
  simp only [zeroWidthLower, zeroWidthContact, zeroWidthEarly, pow_two,
    coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X,
    mul_coeff_zero, coeff_one, zeroWidth_mul_coeff_one, zeroWidth_mul_coeff_two,
    zeroWidth_mul_coeff_three]
    at he₁ he₂ he₃
  norm_num [h₀] at he₁ he₂ he₃
  have hA : A₁ = k + n - S := by linarith only [he₁]
  rw [hA] at he₂ he₃
  change A₁ = k + n - S ∧ μ * W.coeff 1 = 2 * D₂ ∧
    μ * W.coeff 2 = 2 * (D₃ + (1 - n + S) * D₂)
  unfold D₂ D₃ zeroWidthD₂ zeroWidthD₃
  refine ⟨hA, ?_, ?_⟩
  · linear_combination he₂
  · linear_combination he₃ + he₂

/-- The two true ordinary nonnegative width coefficients give
the zero-width face inequalities of the three-price chart. -/
theorem zeroWidth_ordinary_budgets {D₂ D₃ n b c B μ U₁ U₂ : ℝ}
    (hμ : 0 < μ) (hB : 0 < B) (hb : B * b = 1)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    (h₁ : μ * (B ^ 2 * U₁) = 2 * D₂)
    (h₂ : μ * (B * (2 * U₁ + U₂)) = 2 * (D₃ + (1 - n + (b + c)) * D₂)) :
    0 ≤ D₂ ∧ 0 ≤ D₃ - (n - 1 + (b - c)) * D₂ := by
  have hD₂ : 0 ≤ D₂ := by
    have h := mul_nonneg hμ.le (mul_nonneg (sq_nonneg B) hU₁)
    rw [h₁] at h
    linarith only [h]
  have he : μ * B * U₂ = 2 * (D₃ - (n - 1 + (b - c)) * D₂) := by
    linear_combination h₂ - 2 * b * h₁ + 2 * μ * B * U₁ * hb
  have h := mul_nonneg (mul_nonneg hμ.le hB.le) hU₂
  rw [he] at h
  exact ⟨hD₂, by linarith only [h]⟩

end SPR.N7
