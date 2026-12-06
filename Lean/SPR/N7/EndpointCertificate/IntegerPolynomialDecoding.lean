import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# Injectivity of a finite signed digit representation

A vanishing value at a positive integral base determines a polynomial
when each coefficient has absolute value strictly less than that base.
The constant term is recovered by reduction modulo the base, and the
quotient by the indeterminate recovers the remaining coefficients.
-/

namespace SPR.N7.EndpointCertificate

open Polynomial

/-- A sufficiently large positive integral base detects a zero integer
polynomial whose individual coefficients are smaller than the base. -/
theorem intPolynomial_zero_of_bounded_value {B : ℤ} (hB : 0 < B) (p : ℤ[X])
    (hc : ∀ i, |p.coeff i| < B) (he : p.eval B = 0) : p = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hstep := congrArg (eval B) (X_mul_divX_add p)
    rw [eval_add, eval_mul, eval_X, eval_C, he] at hstep
    have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B, by linarith only [hstep]⟩
    have hzero : p.coeff 0 = 0 := by
      obtain ⟨k, hk⟩ := hd
      by_contra hne
      have hk₀ : k ≠ 0 := by
        intro he
        rw [he, mul_zero] at hk
        exact hne hk
      have hk₁ : 1 ≤ |k| := by
        have hpos := abs_pos.mpr hk₀
        omega
      have hs := mul_le_mul_of_nonneg_left hk₁ hB.le
      rw [mul_one, ← abs_of_pos hB, ← abs_mul, ← hk] at hs
      rw [abs_of_pos hB] at hs
      exact (not_le_of_gt (hc 0)) hs
    have hq : p.divX.eval B = 0 := by
      rw [hzero, add_zero] at hstep
      exact (mul_eq_zero.mp hstep).resolve_left hB.ne'
    by_cases hn₀ : n = 0
    · rw [eq_C_of_natDegree_eq_zero (hn.trans hn₀), hzero, C_0]
    have hp : p.divX.natDegree < n := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hn]
      omega
    -- The induction applies to the shifted list of coefficients.
    have hdiv := ih p.divX.natDegree hp p.divX (fun i ↦ by rw [coeff_divX]; exact hc _) hq rfl
    rw [← X_mul_divX_add p, hdiv, hzero, C_0, mul_zero, add_zero]

end SPR.N7.EndpointCertificate
