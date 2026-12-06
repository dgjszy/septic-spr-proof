import SPR.N7.EndpointCertificate.MidpointIntegerData
import SPR.N7.EndpointCertificate.MidpointCertificate

/-!
# The five fixed comparisons for the dyadic midpoint cover

The first three are the individual signs. Each remaining
comparison is a fixed nonnegative combination of these signs.
-/

namespace SPR.N7.EndpointCertificate

/-- A power polynomial obtained by applying the same rational
factor to every ordinary term. -/
def PowerBasis.scaleCoeffs (a : ℚ) (p : PowerBasis) : PowerBasis :=
  ⟨p.terms.map fun b ↦ ⟨b.index, a * b.coeff⟩⟩

/-- Scaling the data scales the true power polynomial value. -/
theorem PowerBasis.scaleCoeffs_eval (a : ℚ) (p : PowerBasis) (x y z : ℝ) :
    (p.scaleCoeffs a).eval x y z = (a : ℝ) * p.eval x y z := by
  simp only [PowerBasis.scaleCoeffs, PowerBasis.eval, weighted, List.map_map, Function.comp_def,
    Rat.cast_mul, mul_assoc, List.sum_map_mul_left]

/-- The five common positive scalings of the sign comparisons. -/
def midpointIntegerComparisons (i : Fin 5) : PowerBasis :=
  match i with
  | 0 => midpointIntegerH
  | 1 => midpointIntegerN
  | 2 => midpointIntegerW
  | 3 => midpointIntegerH + midpointIntegerN
  | 4 => midpointIntegerH.scaleCoeffs 2 + midpointIntegerN

/-- The exact list expressions are positive if and only if
the corresponding original midpoint comparison is positive. -/
theorem midpointIntegerComparisons_eval (i : Fin 5) (x y z : ℝ) :
    (midpointIntegerComparisons i).eval x y z =
      1048576 * (midpointComparisons i).eval x y z := by
  have h := midpointIntegerData_eval x y z
  have hH := congrArg Prod.fst h
  have hN := congrArg (fun w : ℝ × ℝ × ℝ ↦ w.2.1) h
  have hW := congrArg (fun w : ℝ × ℝ × ℝ ↦ w.2.2) h
  dsimp only at hH hN hW
  fin_cases i
  · exact hH
  · exact hN
  · exact hW
  · change (midpointIntegerH + midpointIntegerN).eval x y z =
      1048576 * (midpointCubeExpansion.1 + midpointCubeExpansion.2.1).eval x y z
    rw [PowerBasis.eval_add, PowerBasis.eval_add, hH, hN]
    ring
  · change (midpointIntegerH.scaleCoeffs 2 + midpointIntegerN).eval x y z =
      1048576 * (2 * midpointCubeExpansion.1 + midpointCubeExpansion.2.1).eval x y z
    rw [PowerBasis.eval_add, PowerBasis.eval_add, PowerBasis.scaleCoeffs_eval,
      PowerBasis.eval_mul, show (2 : PowerBasis) = PowerBasis.constant 2 from rfl,
      PowerBasis.eval_constant, hH, hN]
    norm_num
    ring

end SPR.N7.EndpointCertificate
