import SPR.N7.EndpointCertificate.IntegerPowerReadouts
import SPR.N6.Algebra.Tail.UpperRatio.DigitSign

/-!
# Reading the sign of the exact encoded control coefficients

The existing signed-digit criterion applies to the encoded
univariate polynomial. Its actual coefficient bound is obtained
from the compact circuit, without expanding the ordinary expression.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

/-- The common positive integral base. -/
def powerSignBase (bits : ℕ) : ℤ := ((2 ^ bits : ℕ) : ℤ)

/-- Compute the sign mask from the same circuit that denotes the
real polynomial. -/
def IntegralPowerCircuit.signCheck (p : IntegralPowerCircuit) (bits slots : ℕ) : Bool :=
  let B := powerSignBase bits
  SPR.N6.Tail.DigitSign.unsignedSlots bits slots (p.test id B (B ^ 64) (B ^ 4096))

/-- A passed sign mask proves that each encoded polynomial
coefficient is nonnegative. -/
theorem IntegralPowerCircuit.coeff_nonnegative
    (p : IntegralPowerCircuit) {bits slots : ℕ} (hb : 1 < 2 ^ bits)
    (hmass : p.budget + ((2 ^ (bits - 1) - 1 : ℕ) : ℤ) < powerSignBase bits)
    (hcheck : p.signCheck bits slots = true) :
    ∀ i, 0 ≤ (encodePowerTerms p.terms).coeff i := by
  let B := powerSignBase bits
  let P := encodePowerTerms p.terms
  have hv : P.eval B = p.test id B (B ^ 64) (B ^ 4096) := by
    unfold P
    rw [encodePowerTerms_eval, ← IntegralPowerCircuit.test_eq_termSum]
    simp only [Int.cast_id]
    rfl
  change SPR.N6.Tail.DigitSign.unsignedSlots bits slots (p.test id B (B ^ 64) (B ^ 4096)) = true at hcheck
  rw [← hv] at hcheck
  simp only [SPR.N6.Tail.DigitSign.unsignedSlots, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hcheck
  apply SPR.N6.Tail.DigitSign.coeff_nonnegative P bits (2 ^ (bits - 1) - 1) slots hb
  · intro i
    have hi := encodePowerTerms_coeff_bound p.terms i
    rw [p.budget_exact] at hi
    change |P.coeff i| ≤ p.budget at hi
    let D : ℕ := 2 ^ (bits - 1) - 1
    have hmass' : p.budget + (D : ℤ) < B := hmass
    have h : |P.coeff i| + (D : ℤ) < B :=
      (add_le_add hi (le_refl (D : ℤ))).trans_lt hmass'
    change (P.coeff i).natAbs + D < 2 ^ bits
    change |P.coeff i| + (D : ℤ) < ((2 ^ bits : ℕ) : ℤ) at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · exact hcheck.1
  · simpa only [Nat.shiftLeft_eq, one_mul, Nat.pow_mul] using hcheck.2

/-- If the encoded value is strictly positive then the same
coefficient list is not the zero list. -/
theorem IntegralPowerCircuit.support_nonempty_of_packed_pos
    (p : IntegralPowerCircuit) {bits : ℕ}
    (hpos : let B := powerSignBase bits; 0 < p.test id B (B ^ 64) (B ^ 4096)) :
    (encodePowerTerms p.terms).support.Nonempty := by
  apply support_nonempty.mpr
  intro he
  have hz := congrArg (eval (powerSignBase bits)) he
  rw [encodePowerTerms_eval, ← IntegralPowerCircuit.test_eq_termSum, eval_zero] at hz
  simp only [Int.cast_id, id_eq] at hz
  exact hpos.ne' hz

end SPR.N7.EndpointCertificate
