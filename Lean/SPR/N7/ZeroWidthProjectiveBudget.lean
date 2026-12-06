import SPR.N7.ZeroWidthProjectiveReadings
import SPR.N7.ZeroWidthHalfDistance

/-!
# The physical zero-width budgets after homogenization

The Taylor equality uses the same product of both reciprocal
negative gaps. Its two nonnegative physical width entries and
the genuine half-distance bound give exactly the affine tests.
-/

namespace SPR.N7

open Polynomial

/-- The scalar relation at the second reference pole is the
same reciprocal sum and product relation for the two packets. -/
theorem zeroWidth_reciprocal_relation {b c P Q n k A₁ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hA : A₁ = k + n - (b + c))
    (hf : (1 - A₁ + P * (b * c)) / (P * (b * c)) =
      (1 + b⁻¹) * (1 + c⁻¹) * Q) :
    (1 - P * Q) * (b + c) + P * (1 - Q) * (b * c) = k + n - 1 + P * Q := by
  have hden := mul_pos hP (mul_pos hb hc)
  have hv := (div_eq_iff hden.ne').mp hf
  rw [hA] at hv
  have hbp : (1 + b⁻¹) * b = b + 1 := by rw [add_mul, one_mul, inv_mul_cancel₀ hb.ne']
  have hcp : (1 + c⁻¹) * c = c + 1 := by rw [add_mul, one_mul, inv_mul_cancel₀ hc.ne']
  have hmul : (1 + b⁻¹) * (1 + c⁻¹) * Q * (P * (b * c)) = P * Q * ((b + 1) * (c + 1)) := by
    rw [← hbp, ← hcp]
    ring
  rw [hmul] at hv
  linear_combination hv

/-- From the two true Taylor entries one obtains the exact
two affine prices in the common reciprocal sum. -/
theorem zeroWidth_affine_budget_readout {b c P Q a k j n S L μ U₁ U₂ : ℝ}
    {W : ℝ[X]} (hb : 0 < b) (hc : 0 < c) (hbc : c < b)
    (hP : 0 < P) (hQ : Q < 1) (ha : P = a * n)
    (hS : S = b + c) (hL : L = b * c)
    (hμ : 0 < μ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    {A₁ : ℝ}
    (hcontact : (1 - A₁ + P * L) / (P * L) = (1 + b⁻¹) * (1 + c⁻¹) * Q)
    (hW₀ : W.coeff 0 = 0)
    (hW₁ : W.coeff 1 = (b⁻¹) ^ 2 * U₁)
    (hW₂ : W.coeff 2 = b⁻¹ * (2 * U₁ + U₂))
    (hspec : zeroWidthLower n S L ^ 2 - zeroWidthContact A₁ (P * L) ^ 2 *
      zeroWidthEarly k j = C μ * (X * (X - 1) * W)) :
    let η := (1 - P * Q) / (P * (1 - Q))
    let Z := (k + n - 1 + P * Q) / (P * (1 - Q))
    let M₂ := k + n + (1 - P) * η
    let C₂ := j - k * (k + n) - (1 - P) * Z
    let M₃ := j - n * (1 + a * k) * η
    let C₃ := -(2 * k + n) * j + n * (1 + a * k) * Z
    L = Z - η * S ∧ 0 ≤ M₂ * S + C₂ ∧
      0 ≤ M₃ * S + C₃ - (n - 1) * (M₂ * S + C₂) := by
  let η := (1 - P * Q) / (P * (1 - Q))
  let Z := (k + n - 1 + P * Q) / (P * (1 - Q))
  let M₂ := k + n + (1 - P) * η
  let C₂ := j - k * (k + n) - (1 - P) * Z
  let M₃ := j - n * (1 + a * k) * η
  let C₃ := -(2 * k + n) * j + n * (1 + a * k) * Z
  let D₂ := zeroWidthD₂ k j n S L (P * L)
  let D₃ := zeroWidthD₃ k j n S L (P * L)
  obtain ⟨hA, hfirst, hsecond⟩ := zeroWidth_taylor_readout hW₀ hspec
  change μ * W.coeff 1 = 2 * D₂ at hfirst
  change μ * W.coeff 2 = 2 * (D₃ + (1 - n + S) * D₂) at hsecond
  have hc' : (1 - A₁ + P * (b * c)) / (P * (b * c)) =
      (1 + b⁻¹) * (1 + c⁻¹) * Q := by rwa [← hL]
  have hA' : A₁ = k + n - (b + c) := by rwa [← hS]
  have hrel := zeroWidth_reciprocal_relation hb hc hP hA' hc'
  rw [← hS, ← hL] at hrel
  have hden := mul_pos hP (sub_pos.mpr hQ)
  have hprod : L = Z - η * S := by
    apply mul_right_cancel₀ hden.ne'
    unfold Z η
    field_simp [hden.ne', hP.ne', (sub_pos.mpr hQ).ne']
    linear_combination hrel
  have hB : 0 < b⁻¹ := inv_pos.mpr hb
  have hBi : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
  rw [hW₁] at hfirst
  rw [hW₂, hS] at hsecond
  obtain ⟨hD₂, hD₃⟩ := zeroWidth_ordinary_budgets hμ hB hBi hU₁ hU₂ hfirst hsecond
  have hD₂' : D₂ = M₂ * S + C₂ := by
    unfold D₂ zeroWidthD₂ M₂ C₂
    linear_combination (P - 1) * hprod
  have hD₃' : D₃ = M₃ * S + C₃ := by
    unfold D₃ zeroWidthD₃ M₃ C₃
    linear_combination n * (1 + a * k) * hprod + k * L * ha
  have hcheap : 0 ≤ D₃ - (n - 1) * D₂ := by
    have h := mul_nonneg (sub_pos.mpr hbc).le hD₂
    nlinarith only [hD₃, h]
  rw [hD₂'] at hD₂
  rw [hD₂', hD₃'] at hcheap
  exact ⟨hprod, hD₂, hcheap⟩

end SPR.N7
