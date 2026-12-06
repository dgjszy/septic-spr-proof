import SPR.N7.LastWordEarlyJetCharge
import SPR.N7.LastWordUpperJets

/-!
# Exact logarithmic slopes at the two genuine upper jets

The upper contact value and derivative identify the same
ratio without changing the odd width. Squaring factors in
the lower spectrum gives the exact early and late charges.
-/

namespace SPR.N7

open Polynomial

/-- Equality of the actual value and derivative gives the
logarithmic slope of the reference quadratic at a single contact. -/
theorem lastWord_jet_log_ratio {γ p p' U U' q q' : ℝ}
    (hp : p ≠ 0) (hU : U ≠ 0) (hq : q ≠ 0)
    (hv : γ * p ^ 2 = U * q)
    (hd : γ * (2 * p * p') = U' * q + U * q') :
    q' / (2 * q) = p' / p - U' / (2 * U) := by
  field_simp [hp, hU, hq]
  linear_combination -p * hd + 2 * p' * hv

/-- The exact corresponding identity on the lower-even residual branch. -/
theorem lastWord_late_jet_log_ratio {d d' H H' U U' q q' : ℝ}
    (hd₀ : d ≠ 0) (hH : H ≠ 0) (hU : U ≠ 0) (hq : q ≠ 0)
    (hv : d ^ 2 * H = U * q)
    (hd : 2 * d * d' * H + d ^ 2 * H' = U' * q + U * q') :
    q' / (2 * q) = d' / d + H' / (2 * H) - U' / (2 * U) := by
  field_simp [hd₀, hH, hU, hq]
  linear_combination -d * H * hd + (2 * d' * H + d * H') * hv

/-- The polynomial for the positive physical reference factor. -/
noncomputable def lastWordOddQuadratic (u v : ℝ) : ℝ[X] := (X - C u) * (C v - X)

/-- Both readings of the reference quadratic are in the same coordinate. -/
theorem lastWordOddQuadratic_jet (u v t : ℝ) :
    (lastWordOddQuadratic u v).eval t = lastWordOddWindow u v t ∧
      (lastWordOddQuadratic u v).derivative.eval t = lastWordOddWindowSlope u v t := by
  constructor
  · simp [lastWordOddQuadratic, lastWordOddWindow]
  · simp only [lastWordOddQuadratic, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, zero_sub, eval_add, eval_mul, eval_sub, eval_C,
      eval_X, eval_neg, eval_one, lastWordOddWindowSlope]
    ring

/-- The real logarithmic derivative of the same three actual
upper-even contact factors in the early window. -/
theorem lastWord_early_factor_log {s a b f : ℝ}
    (hs : s < b) (ha : a < b) (hf : b < f) :
    let P : ℝ[X] := (X - C s) * (X - C a) * (C f - X)
    P.derivative.eval b / P.eval b =
      1 / (b - a) + 1 / (b - s) - 1 / (f - b) := by
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    zero_sub, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_neg, eval_one]
  field_simp [(sub_pos.mpr hs).ne', (sub_pos.mpr ha).ne', (sub_pos.mpr hf).ne']
  ring

/-- The two exact early zero jets give the same tangent fee
with the ordinary physical logarithmic derivative of the width. -/
theorem lastWord_early_log_of_actual_jet {s a b f u v γ : ℝ} {U S : ℝ[X]}
    (hs : s < b) (ha : a < b) (hf : b < f) (hu : u < b) (hv : b < v)
    (hU : 0 < U.eval b)
    (hS : S = C γ * ((X - C s) * (X - C a) * (C f - X)) ^ 2 -
      U * lastWordOddQuadratic u v)
    (h0 : S.eval b = 0) (h1 : S.derivative.eval b = 0) :
    lastWordOddWindowSlope u v b / (2 * lastWordOddWindow u v b) =
      1 / (b - a) + 1 / (b - s) - 1 / (f - b) - (U.derivative.eval b / U.eval b) / 2 := by
  let P : ℝ[X] := (X - C s) * (X - C a) * (C f - X)
  let Q := lastWordOddQuadratic u v
  have hP : P.eval b ≠ 0 := by
    simp only [P, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (mul_ne_zero (sub_pos.mpr hs).ne' (sub_pos.mpr ha).ne') (sub_pos.mpr hf).ne'
  have hQ : Q.eval b ≠ 0 := by
    rw [(lastWordOddQuadratic_jet u v b).1]
    exact (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)).ne'
  have hS' : S = C γ * P ^ 2 - U * Q := hS
  have hV := congrArg (eval b) hS'
  rw [h0] at hV
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eq_comm (a := (0 : ℝ)), sub_eq_zero] at hV
  have hD := congrArg (fun p : ℝ[X] ↦ p.derivative.eval b) hS'
  dsimp only at hD
  rw [h1] at hD
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_C, zero_mul, zero_add,
    eval_sub, eval_add, eval_mul, eval_C, eval_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hD
  have hE : γ * (2 * P.eval b * P.derivative.eval b) =
      U.derivative.eval b * Q.eval b + U.eval b * Q.derivative.eval b := by
    linear_combination -hD
  have h := lastWord_jet_log_ratio hP hU.ne' hQ hV hE
  rw [(lastWordOddQuadratic_jet u v b).1, (lastWordOddQuadratic_jet u v b).2,
    lastWord_early_factor_log hs ha hf] at h
  rw [h]
  ring

end SPR.N7
