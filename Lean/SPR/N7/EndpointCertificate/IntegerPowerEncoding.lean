import SPR.N7.EndpointCertificate.BernsteinDyadicTensor
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Encoding ordinary trivariate terms as signed integer digits

The code preserves the sum of exponent vectors. Within its first
two radix bounds the exponent vector can be read uniquely from its
code, so equality of encoded polynomials preserves real evaluation.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

/-- One ordinary coefficient with an integral value. -/
abbrev IntegralPowerTerm := Index × ℤ

/-- Two coordinates have fixed radix 64; the last has no radix bound. -/
def powerCode (i : Index) : ℕ := i.1 + 64 * i.2.1 + 4096 * i.2.2

/-- Recover each coordinate from the encoded univariate exponent. -/
def powerDecode (n : ℕ) : Index := (n % 64, (n / 64) % 64, n / 4096)

theorem powerDecode_code {i : Index} (h₁ : i.1 < 64) (h₂ : i.2.1 < 64) :
    powerDecode (powerCode i) = i := by
  obtain ⟨a,b,c⟩ := i
  simp only [powerCode, powerDecode, Prod.mk.injEq] at h₁ h₂ ⊢
  have ha : a % 64 = a := Nat.mod_eq_of_lt h₁
  have hb : b % 64 = b := Nat.mod_eq_of_lt h₂
  omega

/-- Encode terms into one integral polynomial without a normalization
requirement on the source list. -/
noncomputable def encodePowerTerms (p : List IntegralPowerTerm) : ℤ[X] :=
  (p.map (fun a ↦ monomial (powerCode a.1) a.2)).sum

/-- Read real values from the monomial exponent code. -/
noncomputable def decodePowerEval (x y z : ℝ) (p : ℤ[X]) : ℝ :=
  p.sum (fun n a ↦ (a : ℝ) * PowerBasis.power x y z (powerDecode n))

/-- Evaluate the original integer terms directly in the real power basis. -/
noncomputable def integralPowerEval (x y z : ℝ) (p : List IntegralPowerTerm) : ℝ :=
  (p.map (fun a ↦ (a.2 : ℝ) * PowerBasis.power x y z a.1)).sum

theorem decodePowerEval_add (x y z : ℝ) (p q : ℤ[X]) :
    decodePowerEval x y z (p + q) = decodePowerEval x y z p + decodePowerEval x y z q := by
  unfold decodePowerEval
  apply sum_add_index
  · intro i
    simp
  · intro i u v
    simp only [Int.cast_add, add_mul]

/-- Decoding an encoded polynomial returns its ordinary evaluation. -/
theorem decodePowerEval_encode (x y z : ℝ) (p : List IntegralPowerTerm)
    (h : ∀ a ∈ p, a.1.1 < 64 ∧ a.1.2.1 < 64) :
    decodePowerEval x y z (encodePowerTerms p) = integralPowerEval x y z p := by
  induction p with
  | nil => simp [encodePowerTerms, decodePowerEval, integralPowerEval]
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    have hp (v : IntegralPowerTerm) (hv : v ∈ p) := h v (List.mem_cons_of_mem _ hv)
    simp only [encodePowerTerms, List.map_cons, List.sum_cons, decodePowerEval_add]
    rw [show decodePowerEval x y z ((List.map _ p).sum) =
      integralPowerEval x y z p from ih hp]
    let f (n : ℕ) (b : ℤ) := (b : ℝ) * PowerBasis.power x y z (powerDecode n)
    have hf : f (powerCode a.1) 0 = 0 := by simp [f]
    have he := sum_monomial_index a.2 f hf
    simp only [decodePowerEval, integralPowerEval, List.map_cons, List.sum_cons]
    change ((monomial (powerCode a.1)) a.2).sum f + _ = _
    rw [he]
    unfold f
    rw [powerDecode_code ha.1 ha.2]


/-- The sum of absolute coefficients bounds every encoded coefficient
even when two exponents coincide. -/
def integralPowerBudget (p : List IntegralPowerTerm) : ℤ :=
  (p.map (fun a ↦ |a.2|)).sum

theorem encodePowerTerms_coeff_bound (p : List IntegralPowerTerm) (i : ℕ) :
    |(encodePowerTerms p).coeff i| ≤ integralPowerBudget p := by
  induction p with
  | nil => simp [encodePowerTerms, integralPowerBudget]
  | cons a p ih =>
    simp only [encodePowerTerms, List.map_cons, List.sum_cons, coeff_add, integralPowerBudget]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [coeff_monomial]
    split_ifs
    · exact le_rfl
    · simpa only [abs_zero] using abs_nonneg a.2

end SPR.N7.EndpointCertificate
