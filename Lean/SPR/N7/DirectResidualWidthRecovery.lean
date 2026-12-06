import SPR.N7.DirectResidualOrdinaryCoefficients
import SPR.N7.TwoExchangePrice

/-!
# The true ordinary width from the factored Cayley sextic

Both sheets use the same original physical equation.
The three reference-root factors supply the identical
reference cubic, which cancels as a polynomial identity.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- One exact polynomial representation of the lifted conjugate pair. -/
noncomputable def lastWordCayleyQuadratic (σ δ : ℝ) : ℝ[X] := X ^ 2 + C σ * X + C δ

/-- The lift is already factored with the same genuine roots,
so the product of its two sheets recovers the physical width. -/
theorem directResidual_recover_width
    {A s a d e f k u v w r δ σ : ℝ} {W : ℝ[X]}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hF : lastWordCayleySextic A s a d e f k =
      C (-(1 + k)) * ((X - C u) * (X - C v) * (X - C w)) *
        ((X - C r) * lastWordCayleyQuadratic σ δ))
    (hS : ∀ t : ℝ,
      ((t - s) * (t - a) * (t - f)) ^ 2 -
          ((t - d) * (t - e)) ^ 2 * (k ^ 2 * ((t - A) ^ 2 + 4)) =
        (lastWordCayleyFrequency A u - t) * (lastWordCayleyFrequency A v - t) *
          (lastWordCayleyFrequency A w - t) * W.eval t) :
    W = C ((1 + k) ^ 2 * u * v * w * r) * directResidualWidthShape A (r⁻¹ - r) δ σ := by
  let p₁ := lastWordCayleyFrequency A u
  let p₂ := lastWordCayleyFrequency A v
  let p₃ := lastWordCayleyFrequency A w
  let B := sourceTriple p₁ p₂ p₃
  let μ := (1 + k) ^ 2 * u * v * w * r
  have hB : B ≠ 0 := by
    have h := sourceTriple_lc p₁ p₂ p₃
    change B.leadingCoeff = -1 at h
    intro hzero
    rw [hzero, leadingCoeff_zero] at h
    exact (by norm_num : (0 : ℝ) ≠ -1) h
  apply mul_left_cancel₀ hB
  apply Polynomial.funext
  intro t
  let q := lastWordCayleyCoordinate A t
  have hq : 0 < q := lastWordCayleyCoordinate_pos A t
  have hT : lastWordCayleyFrequency A q = t := lastWordCayleyFrequency_coordinate A t
  have hFval (x : ℝ) :
      (lastWordCayleySextic A s a d e f k).eval x =
        -(1 + k) * ((x - u) * (x - v) * (x - w)) *
          ((x - r) * (x ^ 2 + σ * x + δ)) := by
    rw [hF]
    simp only [lastWordCayleyQuadratic, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X]
  have hpA (a : ℝ) (ha : a ≠ 0) :
      (q - a) * (-q⁻¹ - a) = a * (lastWordCayleyFrequency A a - t) := by
    rw [lastWordCayley_linear_pair hq.ne' ha, ← hT]
    unfold lastWordCayleyFrequency
    ring
  have hpR : (q - r) * (-q⁻¹ - r) = -r * (t + (r⁻¹ - r - A)) := by
    rw [lastWordCayley_linear_pair hq.ne' hr.ne', ← hT]
    unfold lastWordCayleyFrequency
    ring
  have hqT : q - q⁻¹ = t - A := by unfold lastWordCayleyFrequency at hT; linarith only [hT]
  have hQ := lastWordCayley_quadratic_pair hq.ne' σ δ
  rw [hqT] at hQ
  have hpair := lastWordCayleySextic_partner_product (A := A) (s := s) (a := a)
    (d := d) (e := e) (f := f) (k := k) hq.ne'
  dsimp only at hpair
  rw [hT, hFval, hFval, hS t] at hpair
  have hfactor :
      (-(1 + k) * ((q - u) * (q - v) * (q - w)) *
        ((q - r) * (q ^ 2 + σ * q + δ))) *
      (-(1 + k) * ((-q⁻¹ - u) * (-q⁻¹ - v) * (-q⁻¹ - w)) *
        ((-q⁻¹ - r) * ((-q⁻¹) ^ 2 + σ * (-q⁻¹) + δ))) =
      (1 + k) ^ 2 * ((q - u) * (-q⁻¹ - u)) * ((q - v) * (-q⁻¹ - v)) *
        ((q - w) * (-q⁻¹ - w)) * ((q - r) * (-q⁻¹ - r)) *
        ((q ^ 2 + σ * q + δ) * ((-q⁻¹) ^ 2 + σ * (-q⁻¹) + δ)) := by ring
  rw [hfactor, hpA u hu.ne', hpA v hv.ne', hpA w hw.ne', hpR, hQ] at hpair
  simp only [B, μ, p₁, p₂, p₃, eval_mul, eval_C, sourceTriple_eval, directResidualWidthShape,
    eval_add, eval_X, eval_sub, eval_pow]
  linear_combination hpair

end SPR.N7
