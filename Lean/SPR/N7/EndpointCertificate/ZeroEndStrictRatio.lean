import SPR.N7.EndpointCertificate.ZeroEndPackedPricePos
import SPR.N7.EndpointCertificate.ZeroEndComplement
import SPR.N7.EndpointCertificate.ZeroEndRatio

/-!
# The two terminal polynomials pay the complete algebraic ratio

The square-root comparison and both exact polynomial signs apply at
the same closed-domain point. A nonpositive late bracket is handled
by the positive complement at the same ordinary parameter values.
-/

namespace SPR.N7.EndpointCertificate

/-- The terminal ratio comparison with the actual polynomials from equation (20). -/
theorem zeroEnd_strict_ratio_on_region {c k ℓ : ℝ} (hk : k ∈ Set.Icc 0 (5 / 6))
    (hk₀ : 0 < k) (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7))
    (hline : 0 < 1 + (c - (1 - 2 * c) * ℓ) * k ^ 2) :
    let h := 1 - c
    let t := k ^ 2
    let x := (1 + ℓ) * t
    let D := 1 + (c + ℓ) * t
    let Q := D ^ 2 + 4 * h * t
    let Dh := 1 + h * t
    let Dc := 1 + c * ℓ * t
    let W := 7 + 10 * x
    let B := W * (1 + 2 * h ^ 2 +
      (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t) + 21 * h ^ 2 * t
    let C₀ := (1 + (c - (1 - 2 * c) * ℓ) * t) * Q * B
    let C₁ := 4 * h * Dc * W * (Q - ℓ * (1 + ℓ) * t * D)
    let b := √((h + c ^ 2 * t) * x / (Dh * Dc))
    t * C₁ / C₀ < 1 - Q * (1 - c * t) / ((Dh ^ 2 * Dc) * (1 + b) ^ 2) := by
  dsimp only
  let h := 1 - c
  let t := k ^ 2
  let x := (1 + ℓ) * t
  let D := 1 + (c + ℓ) * t
  let Q := D ^ 2 + 4 * h * t
  let Dh := 1 + h * t
  let Dc := 1 + c * ℓ * t
  let W := 7 + 10 * x
  let B := W * (1 + 2 * h ^ 2 +
      (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t) + 21 * h ^ 2 * t
  let L := 1 + (c - (1 - 2 * c) * ℓ) * t
  let C₀ := L * Q * B
  let C₁ := 4 * h * Dc * W * (Q - ℓ * (1 + ℓ) * t * D)
  let b₀ := h + c ^ 2 * t
  let b := √(b₀ * x / (Dh * Dc))
  let δ := Dh ^ 2 * Dc
  let d := Dh * (Dh * Dc + b₀ * x)
  let E := (1 + ℓ) * (1 + (ℓ - 2) * t - (c * ℓ + c ^ 2) * t ^ 2)
  let B₁ := (2 + 4 * h + 3 * c ^ 2 * t) * (7 + 3 * ℓ)
  let B₂ := 21 * (2 + (h + c * ℓ) * t)
  change k ^ 2 * C₁ / C₀ < 1 - Q * (1 - c * t) / (δ * (1 + b) ^ 2)
  have hc₀ : 0 ≤ c := by linarith only [hc.1, hk.1]
  have hh : 0 < h := by unfold h; linarith only [hc.2]
  have hℓ₀ := hℓ.1
  have hDh : 0 < Dh := by unfold Dh; positivity
  have hDc : 0 < Dc := by unfold Dc; positivity
  have hQ : 0 < Q := by unfold Q D; positivity
  have hB : 0 < B := by unfold B W x; positivity
  have hC₀ : 0 < C₀ := mul_pos (mul_pos hline hQ) hB
  have hδ : 0 < δ := by positivity
  have hB₂ : 0 < B₂ := by unfold B₂; positivity
  have hb := Real.sqrt_nonneg (b₀ * x / (Dh * Dc))
  have hb₂ : b ^ 2 = b₀ * x / (Dh * Dc) := by
    unfold b
    apply Real.sq_sqrt
    unfold b₀ x
    positivity
  have hprod : δ * (1 + b) ^ 2 = d + 2 * b * δ := by
    have hp : Dh * Dc * b ^ 2 = b₀ * x := by
      rw [hb₂, mul_div_cancel₀ _ (mul_pos hDh hDc).ne']
    unfold δ d
    linear_combination Dh * hp
  have hnum : Q * (1 - c * t) = d + k ^ 2 * E := by
    have hp := zeroEnd_numerator_identity c k ℓ
    dsimp only at hp
    unfold Q D d Dh Dc E b₀ x h t
    linear_combination hp
  have hA : 0 < C₀ - k ^ 2 * C₁ := by
    have hp := zeroEndComplement_pos hk hc hℓ
    simpa only [zeroEndPolynomials, Rat.cast_ofNat, Rat.cast_one,
      C₀, C₁, L, B, W, x, Q, D, Dh, Dc, h, t] using hp
  have hP : 0 < 2 * B₁ * δ * (C₀ - k ^ 2 * C₁) -
      k * B₂ * (E * C₀ + d * C₁) := by
    have hp := zeroEndPricePolynomial_pos hk hc hℓ
    simp only [zeroEndPolynomials, Rat.cast_ofNat, Rat.cast_one] at hp
    unfold B₁ B₂ δ C₀ C₁ E d L B W x Q D Dh Dc b₀ h t
    convert hp using 1 <;> ring
  have hlow : k * B₁ ≤ b * B₂ := by
    simpa only [B₁, B₂, b, b₀, x, Dh, Dc, h, t, mul_assoc] using
      zeroEnd_radical_lower_on_region hk hc hℓ
  exact zeroEnd_ratio_bound hk₀ hb hδ hC₀ hB₂ hlow hprod hnum hA hP

end SPR.N7.EndpointCertificate
