import SPR.N7.LastWordJetLogarithms
import SPR.N7.LastWordHeightReadings

/-!
# The actual upper spectra in the common two-root shape

The same true odd axis is read by both upper contacts. Reordering
the two squared factors and attaching the actual ordinary odd
width gives the polynomials used by the physical jet formulas.
-/

namespace SPR.N7

open Polynomial

/-- The common positive width multiplier in the physical squared frequency. -/
noncomputable def lastWordPhysicalOddMultiplier (ν : ℝ) (V : ℝ[X]) : ℝ[X] :=
  C ν * X * V

/-- Reorder the squared cubic and keep the actual width in the upper spectrum. -/
theorem lastWord_physical_early_shape {S G V : ℝ[X]} {s a f u v γ ν : ℝ}
    (hG : G = C γ * (((X - C s) * (X - C a)) * (X - C f)) ^ 2)
    (hS : S = G + X * ((C ν * ((X - C u) * (X - C v))) * V)) :
    S = C γ * ((X - C s) * (X - C a) * (C f - X)) ^ 2 -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v := by
  rw [hS, hG]
  unfold lastWordPhysicalOddMultiplier lastWordOddQuadratic
  ring

/-- Retain the true two late square factors and the identical ordinary odd width. -/
theorem lastWord_physical_late_shape {S G I V : ℝ[X]} {d e u v ν : ℝ}
    (hG : G = ((X - C d) * (X - C e)) ^ 2 * I)
    (hS : S = G + X * ((C ν * ((X - C u) * (X - C v))) * V)) :
    S = ((C d - X) * (C e - X)) ^ 2 * I -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v := by
  rw [hS, hG]
  unfold lastWordPhysicalOddMultiplier lastWordOddQuadratic
  ring

/-- Evaluate the positive width multiplier at the same actual contact. -/
theorem lastWord_physical_oddMultiplier_pos {V : ℝ[X]} {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hV : 0 < V.eval t) :
    0 < (lastWordPhysicalOddMultiplier ν V).eval t := by
  simpa only [lastWordPhysicalOddMultiplier, eval_mul, eval_C, eval_X] using
    mul_pos (mul_pos hν ht) hV

/-- The true early upper zero has the exact same width and cubic reading. -/
theorem lastWord_physical_early_value {S V : ℝ[X]} {s a b f u v γ ν : ℝ}
    (hS : S = C γ * ((X - C s) * (X - C a) * (C f - X)) ^ 2 -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (h0 : S.eval b = 0) :
    b * ν * lastWordOddWindow u v b * V.eval b = γ * ((b - s) * (b - a) * (f - b)) ^ 2 := by
  rw [hS] at h0
  simp only [lastWordPhysicalOddMultiplier, lastWordOddQuadratic, eval_add, eval_sub,
    eval_mul, eval_C, eval_X, eval_pow] at h0
  unfold lastWordOddWindow
  linear_combination -h0

/-- The true late upper zero has the exact same width and residual reading. -/
theorem lastWord_physical_late_value {S I V : ℝ[X]} {c d e u v ν : ℝ}
    (hS : S = ((C d - X) * (C e - X)) ^ 2 * I -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (h0 : S.eval c = 0) :
    c * ν * lastWordOddWindow u v c * V.eval c = ((d - c) * (e - c)) ^ 2 * I.eval c := by
  rw [hS] at h0
  simp only [lastWordPhysicalOddMultiplier, lastWordOddQuadratic, eval_add, eval_sub,
    eval_mul, eval_C, eval_X, eval_pow] at h0
  unfold lastWordOddWindow
  linear_combination -h0

end SPR.N7
