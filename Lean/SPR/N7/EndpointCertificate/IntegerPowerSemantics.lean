import SPR.N7.EndpointCertificate.IntegerPowerCircuit
import SPR.N7.EndpointCertificate.IntegerPolynomialDecoding

/-!
# Checking a compact power identity at one exact integer point

The integral base is larger than both coefficient budgets together.
The evaluated identity then implies equality of signed digits. The
fixed radix bounds recover the original real power expression.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

section Evaluation

variable {R : Type*} [CommRing R]

/-- Evaluate a list of ordinary terms over a commutative ring. -/
def integralTermSum (x y z : R) (p : List IntegralPowerTerm) : R :=
  (p.map fun a ↦ (a.2 : R) * x ^ a.1.1 * y ^ a.1.2.1 * z ^ a.1.2.2).sum

theorem integralTermSum_append (x y z : R) (p q : List IntegralPowerTerm) :
    integralTermSum x y z (p ++ q) = integralTermSum x y z p + integralTermSum x y z q := by
  simp only [integralTermSum, List.map_append, List.sum_append]

theorem integralTermSum_neg (x y z : R) (p : List IntegralPowerTerm) :
    integralTermSum x y z (p.map fun a ↦ (a.1, -a.2)) = -integralTermSum x y z p := by
  induction p with
  | nil => simp [integralTermSum]
  | cons a p ih =>
    simp only [List.map_cons, integralTermSum, List.sum_cons, Int.cast_neg, neg_mul] at ih ⊢
    rw [ih, neg_add]

theorem integralTermSum_prod (x y z : R) (p q : List IntegralPowerTerm) :
    integralTermSum x y z (integralPowerProduct p q) =
      integralTermSum x y z p * integralTermSum x y z q := by
  induction p with
  | nil => simp [integralPowerProduct, integralTermSum]
  | cons a p ih =>
    simp only [integralPowerProduct, List.flatMap_cons, integralTermSum, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, add_mul]
    simp only [integralPowerProduct, integralTermSum] at ih
    rw [ih]
    congr 1
    rw [← List.sum_map_mul_left]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply, exponentAdd, Int.cast_mul, pow_add]
    ring

theorem IntegralPowerCircuit.test_eq_termSum (x y z : R) (p : IntegralPowerCircuit) :
    p.test (fun a : ℤ ↦ (a : R)) x y z = integralTermSum x y z p.terms := by
  induction p with
  | atom p => rfl
  | add p q hp hq => simp only [test, terms, integralTermSum_append, hp, hq]
  | sub p q hp hq =>
    simp only [test, terms, integralTermSum_append, integralTermSum_neg, hp, hq, sub_eq_add_neg]
  | mul p q hp hq => simp only [test, terms, integralTermSum_prod, hp, hq]

end Evaluation

/-- The integer base uses exactly the same exponent code as the
real evaluation decoding. -/
theorem encodePowerTerms_eval (B : ℤ) (p : List IntegralPowerTerm) :
    (encodePowerTerms p).eval B = integralTermSum B (B ^ 64) (B ^ 4096) p := by
  induction p with
  | nil => simp [encodePowerTerms, integralTermSum]
  | cons a p ih =>
    simp only [encodePowerTerms, List.map_cons, List.sum_cons, eval_add, eval_monomial,
      integralTermSum] at ih ⊢
    rw [ih, powerCode, pow_add, pow_add, ← pow_mul, ← pow_mul]
    simp only [Int.cast_id]
    ring

/-- The real readout and the direct term evaluation share their
monomial value. -/
theorem realIntegralTermSum_eq (x y z : ℝ) (p : List IntegralPowerTerm) :
    integralTermSum x y z p = integralPowerEval x y z p := by
  unfold integralTermSum integralPowerEval
  congr 1
  apply List.map_congr_left
  intro a _
  unfold PowerBasis.power
  ring

/-- One exact integer identity with an explicit budget implies the
original equality on all real points. -/
theorem IntegralPowerCircuit.test_eq_of_base {p q : IntegralPowerCircuit} {B : ℤ}
    (hB : 0 < B) (hbound : p.budget + q.budget < B)
    (hp : p.degree.1 < 64 ∧ p.degree.2.1 < 64)
    (hq : q.degree.1 < 64 ∧ q.degree.2.1 < 64)
    (he : p.test id B (B ^ 64) (B ^ 4096) = q.test id B (B ^ 64) (B ^ 4096))
    (x y z : ℝ) : p.test (fun a ↦ (a : ℝ)) x y z = q.test (fun a ↦ (a : ℝ)) x y z := by
  have hpb (a : IntegralPowerTerm) (ha : a ∈ p.terms) : a.1.1 < 64 ∧ a.1.2.1 < 64 := by
    have h := decide_eq_true_eq.mp (p.degree_bound ha)
    exact ⟨h.1.trans_lt hp.1, h.2.1.trans_lt hp.2⟩
  have hqb (a : IntegralPowerTerm) (ha : a ∈ q.terms) : a.1.1 < 64 ∧ a.1.2.1 < 64 := by
    have h := decide_eq_true_eq.mp (q.degree_bound ha)
    exact ⟨h.1.trans_lt hq.1, h.2.1.trans_lt hq.2⟩
  let U := encodePowerTerms p.terms
  let V := encodePowerTerms q.terms
  have hcoeff (i : ℕ) : |(U - V).coeff i| < B := by
    have h₁ := encodePowerTerms_coeff_bound p.terms i
    have h₂ := encodePowerTerms_coeff_bound q.terms i
    rw [p.budget_exact] at h₁
    rw [q.budget_exact] at h₂
    rw [coeff_sub]
    have habs : |U.coeff i - V.coeff i| ≤ |U.coeff i| + |V.coeff i| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (U.coeff i) (-V.coeff i)
    exact habs.trans_lt ((add_le_add h₁ h₂).trans_lt hbound)
  have hval : (U - V).eval B = 0 := by
    unfold U V
    rw [eval_sub, encodePowerTerms_eval, encodePowerTerms_eval,
      ← IntegralPowerCircuit.test_eq_termSum, ← IntegralPowerCircuit.test_eq_termSum]
    simpa only [Int.cast_id, sub_eq_zero] using he
  have hzero := intPolynomial_zero_of_bounded_value hB (U - V) hcoeff hval
  have h := congrArg (decodePowerEval x y z) (sub_eq_zero.mp hzero)
  unfold U V at h
  rw [decodePowerEval_encode x y z _ hpb, decodePowerEval_encode x y z _ hqb,
    ← realIntegralTermSum_eq, ← realIntegralTermSum_eq,
    ← IntegralPowerCircuit.test_eq_termSum, ← IntegralPowerCircuit.test_eq_termSum] at h
  exact h

end SPR.N7.EndpointCertificate
