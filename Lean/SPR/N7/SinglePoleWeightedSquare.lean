import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The weighted square inequality for the common price

Two positive weights let the real quadratic chord bound be applied
to the exact sum of the two early prices.
-/

namespace SPR.N7

/-- The weighted two-term square bound, including a degenerate
amplitude of either summand. -/
theorem singlePole_weighted_square {x y r s k l : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < k) (hl : 0 < l) :
    (r * Real.sqrt x + s * Real.sqrt y) ^ 2 ≤
      (x / k + y / l) * (r ^ 2 * k + s ^ 2 * l) := by
  let X := Real.sqrt x
  let Y := Real.sqrt y
  let K := Real.sqrt k
  let L := Real.sqrt l
  have hX : X ^ 2 = x := Real.sq_sqrt hx
  have hY : Y ^ 2 = y := Real.sq_sqrt hy
  have hK : K ^ 2 = k := Real.sq_sqrt hk.le
  have hL : L ^ 2 = l := Real.sq_sqrt hl.le
  have hK₀ : 0 < K := Real.sqrt_pos.mpr hk
  have hL₀ : 0 < L := Real.sqrt_pos.mpr hl
  change (r * X + s * Y) ^ 2 ≤ (x / k + y / l) * (r ^ 2 * k + s ^ 2 * l)
  apply sub_nonneg.mp
  calc
    _ = (r * K * Y / L - s * L * X / K) ^ 2 := by
      rw [← hX, ← hY, ← hK, ← hL]
      field_simp [hK₀.ne', hL₀.ne']
      ring
    _ ≥ 0 := sq_nonneg _

end SPR.N7
