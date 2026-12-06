import SPR.N7.DirectHeadPrice
import SPR.N7.TwoExchangePrice
import Mathlib.Tactic

/-!
# The degree-five polynomial of the two square-root sheets

Replacing the normalized coordinate by `q - q⁻¹` and clearing two
powers of the parameter gives an ordinary polynomial. The three
reference roots leave an exact monic quadratic factor.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The degree-five polynomial obtained by clearing the square-root
sheet `U - A φ`. -/
noncomputable def fiveContactPolynomial (u v w a b : ℝ) : ℝ[X] :=
  let s₁ := u + v + w
  let s₂ := u * v + u * w + v * w
  let s₃ := u * v * w
  C (-2) * X ^ 5 + C (s₁ + a + b) * X ^ 4 + C (4 - s₂ - a * b) * X ^ 3 +
    C (s₃ - 2 * s₁) * X ^ 2 + C (s₂ - a * b - 2) * X + C (s₁ - a - b)

/-- The cleared polynomial agrees exactly with the contact sheet at
every nonzero parameter. -/
theorem fiveContactPolynomial_eval (u v w a b : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (fiveContactPolynomial u v w a b).eval q =
      q ^ 2 * ((sourceTriple u v w).eval (headCoordinate q) -
        (headCoordinate q - a) * (headCoordinate q - b) * (q + q⁻¹)) := by
  simp only [fiveContactPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    sourceTriple_eval, headCoordinate]
  field_simp [hq]
  ring

/-- The cleared polynomial has degree five and leading coefficient
minus two, independently of all contact coordinates. -/
theorem fiveContactPolynomial_shape (u v w a b : ℝ) :
    (fiveContactPolynomial u v w a b).natDegree = 5 ∧
      (fiveContactPolynomial u v w a b).leadingCoeff = -2 := by
  let P := fiveContactPolynomial u v w a b
  have ht : P.coeff 5 = -2 := by
    simp only [P, fiveContactPolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hd : P.natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    simp only [P, fiveContactPolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      h0, h1, h2, h3, h4, h5, if_false, mul_zero, add_zero]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [ht]; norm_num)
  exact ⟨he, (congrArg P.coeff he).trans ht⟩

/-- Three distinct zeros of the physical sheet produce the exact
quadratic factor after dividing the cleared polynomial by their
monic node product. -/
theorem fiveContactPolynomial_factor (u v w a b : ℝ) {r : Fin 3 → ℝ}
    (hr : Function.Injective r) (hn : ∀ i, r i ≠ 0)
    (hzero : ∀ i, (sourceTriple u v w).eval (headCoordinate (r i)) =
      (headCoordinate (r i) - a) * (headCoordinate (r i) - b) * (r i + (r i)⁻¹)) :
    ∃ s d : ℝ, fiveContactPolynomial u v w a b =
      C (-2) * nodeProduct r * (X ^ 2 + C s * X + C d) := by
  let P := fiveContactPolynomial u v w a b
  obtain ⟨hd, hc⟩ := fiveContactPolynomial_shape u v w a b
  have hdiv : nodeProduct r ∣ P := by
    apply nodeProduct_dvd hr
    intro i
    rw [show P = fiveContactPolynomial u v w a b by rfl,
      fiveContactPolynomial_eval u v w a b (hn i), hzero i, sub_self, mul_zero]
  obtain ⟨Q, hQ⟩ := hdiv
  have hPn : P ≠ 0 := leadingCoeff_ne_zero.mp (by rw [show P.leadingCoeff = -2 from hc]; norm_num)
  have hQn : Q ≠ 0 := fun he ↦ hPn (by simp [hQ, he])
  have hQd : Q.natDegree = 2 := by
    change P.natDegree = 5 at hd
    rw [hQ, (nodeProduct_monic r).natDegree_mul' hQn, nodeProduct_degree] at hd
    change 3 + Q.natDegree = 5 at hd
    omega
  have hQc : Q.leadingCoeff = -2 := by
    change P.leadingCoeff = -2 at hc
    rwa [hQ, leadingCoeff_mul, (nodeProduct_monic r).leadingCoeff, one_mul] at hc
  have ht : Q.coeff 2 = -2 := by
    exact (congrArg Q.coeff hQd).symm.trans (coeff_natDegree.trans hQc)
  have hform : Q = C (Q.coeff 0) + C (Q.coeff 1) * X + C (-2) * X ^ 2 := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, ht]
  let s := -(Q.coeff 1) / 2
  let d := -(Q.coeff 0) / 2
  have hs : C (-2 : ℝ) * C s = C (Q.coeff 1) := by
    rw [← map_mul]
    congr 1
    unfold s
    ring
  have hd : C (-2 : ℝ) * C d = C (Q.coeff 0) := by
    rw [← map_mul]
    congr 1
    unfold d
    ring
  refine ⟨s, d, ?_⟩
  change P = _
  rw [hQ, hform, mul_comm (C (-2 : ℝ)) (nodeProduct r), mul_assoc]
  congr 1
  rw [mul_add, mul_add, ← mul_assoc, hs, hd]
  ring

end SPR.N7
