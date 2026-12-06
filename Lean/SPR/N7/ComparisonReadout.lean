import SPR.N7.SourceEventSigns

/-!
# The seven comparison values at an arbitrary sample

The four P01 comparisons, the symmetric comparison, and both diagonal
comparisons are read at one and the same squared frequency. If their
two summands have matching signs, their sum has the sign read by the sieve.
-/

namespace SPR.N7

open Polynomial SPR.General EventSign

noncomputable section

/-- The comparison polynomials in the order of the sign-change counters. -/
def comparisonPolynomial (K : Box 7) (b : ℝ[X]) : Fin 7 → ℝ[X] :=
  let P := comparisonEven b
  let Q := comparisonOdd b
  ![evenComparison K P Q false, evenComparison K P Q true,
    oddComparison K P Q false, oddComparison K P Q true, symmetricComparison K P Q,
    widthComparison K false, widthComparison K true]

/-- Scalar sums in the same order and with the same associations as
the sign program. A factor of two converts a midpoint to a sum of ends. -/
private def comparisonSample (p q : ℝ) (f : Fin 6 → ℝ) : Fin 7 → ℝ :=
  ![p * f 0 * f 2 + 2 * (q * f 3 * f 1), p * f 0 * f 2 + 2 * (q * f 5 * f 1),
    q * f 3 * f 5 + 2 * (p * f 0 * f 4), q * f 3 * f 5 + 2 * (p * f 2 * f 4),
    2 * (p * f 0 * f 2 * f 4) + 2 * (q * f 3 * f 5 * f 1),
    f 2 * f 3 + -(f 0 * f 5), f 2 * f 5 + -(f 0 * f 3)]

private theorem comparisonPolynomial_eval (K : Box 7) (b : ℝ[X]) (x : ℝ) (i : Fin 7) :
    (comparisonPolynomial K b i).eval x =
      comparisonSample ((comparisonEven b).eval x) ((comparisonOdd b).eval x)
        (fun c ↦ (sourceAxis K c).eval x) i := by
  fin_cases i <;>
    simp [comparisonPolynomial, comparisonSample, sourceAxis, evenComparison, oddComparison,
      symmetricComparison, widthComparison, evenCenter, oddCenter, ← eval_evenEnd_sub_evenEnd,
      ← eval_oddEnd_sub_oddEnd] <;> ring

private theorem agree_mul_two (u v : ℝ) :
    (agree (ofReal u) (ofReal v)).Reads (u + 2 * v) := by
  simpa only [ofReal_mul_pos (by norm_num : (0 : ℝ) < 2)] using agrees_add u (2 * v)

private theorem agree_both_mul_two (u v : ℝ) :
    (agree (ofReal u) (ofReal v)).Reads (2 * u + 2 * v) := by
  simpa only [ofReal_mul_pos (by norm_num : (0 : ℝ) < 2)] using agrees_add (2 * u) (2 * v)

private theorem comparisonSample_readout (p q : ℝ) (f : Fin 6 → ℝ) (i : Fin 7) :
    (readComparisonSigns (ofReal p) (ofReal q) (fun j ↦ ofReal (f j)) none i).Reads
      (comparisonSample p q f i) := by
  fin_cases i <;> simp only [readComparisonSigns, comparisonSample, ← ofReal_neg, ← ofReal_mul]
  · exact agree_mul_two _ _
  · exact agree_mul_two _ _
  · exact agree_mul_two _ _
  · exact agree_mul_two _ _
  · exact agree_both_mul_two _ _
  · exact agrees_add _ _
  · exact agrees_add _ _

/-- Every ordinary comparison readout certifies its strict sign.
This includes samples at either kind of root and at shared roots, with
the zero coordinates recorded exactly. -/
theorem comparisonPolynomial_readout (K : Box 7) (b : ℝ[X]) (x : ℝ) (i : Fin 7) :
    (readComparisonSigns (ofReal ((comparisonEven b).eval x))
      (ofReal ((comparisonOdd b).eval x))
      (fun j ↦ ofReal ((sourceAxis K j).eval x)) none i).Reads
      ((comparisonPolynomial K b i).eval x) := by
  rw [comparisonPolynomial_eval]
  apply comparisonSample_readout

end

end SPR.N7
