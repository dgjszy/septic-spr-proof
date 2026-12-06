import SPR.N7.DirectFiveSqrtProduct
import SPR.N7.DirectFiveCubicComparison
import SPR.N7.TwoExchangePrice
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Four-point comparison for a weighted saturated cubic

A shift by the smaller outer constant puts the square-root multiplier
in the positive chart. The third-derivative bound and three applications
of Rolle then give the required test at the fourth positive coordinate.
-/

namespace SPR.N7

open Polynomial

/-- Opposite signs fix the relative sign of two equal positive square spectra. -/
theorem sqrt_contact_sum_zero {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : y < 0) (he : a * x ^ 2 = b * y ^ 2) :
    x + Real.sqrt (b / a) * y = 0 := by
  have hR : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hs : (Real.sqrt (b / a) * y) ^ 2 = x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le)]
    field_simp [ha.ne']
    linarith only [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ((mul_neg_of_pos_of_neg hR hy).not_gt (h.symm ▸ hx)).elim
  · linarith only [h]

private theorem weighted_cubic_derivatives {d e z₁ z₂ z₃ : ℝ}
    (he : 0 ≤ e) (hde : e ≤ d)
    (hz₁ : 0 ≤ z₁ + e) (hz₂ : 0 ≤ z₂ + e) (hz₃ : 0 ≤ z₃ + e) :
    ∃ D₁ D₂ D₃ : ℝ → ℝ,
      (∀ t > 0, HasDerivAt (fun s ↦ Real.sqrt ((s + d) / (s + e)) *
        (z₁ - s) * (z₂ - s) * (z₃ - s)) (D₁ t) t) ∧
      (∀ t > 0, HasDerivAt D₁ (D₂ t) t) ∧
      (∀ t > 0, HasDerivAt D₂ (D₃ t) t) ∧
      (∀ t > 0, D₃ t ≤ -6) := by
  let δ := d - e
  let a₁ := z₁ + e
  let a₂ := z₂ + e
  let a₃ := z₃ + e
  let B := a₁ + a₂ + a₃
  let C₂ := a₁ * a₂ + a₁ * a₃ + a₂ * a₃
  let C₃ := a₁ * a₂ * a₃
  have hδ : 0 ≤ δ := sub_nonneg.mpr hde
  have hB : 0 ≤ B := add_nonneg (add_nonneg hz₁ hz₂) hz₃
  have hC₂ : 0 ≤ C₂ := add_nonneg (add_nonneg (mul_nonneg hz₁ hz₂) (mul_nonneg hz₁ hz₃))
    (mul_nonneg hz₂ hz₃)
  have hC₃ : 0 ≤ C₃ := mul_nonneg (mul_nonneg hz₁ hz₂) hz₃
  let P (t : ℝ) := cubicRootProduct δ B C₂ C₃ (t + e)
  let D₁ (t : ℝ) := cubicRootProductFirst δ B C₂ C₃ (t + e)
  let D₂ (t : ℝ) := cubicRootProductSecond δ B C₂ C₃ (t + e)
  let D₃ (t : ℝ) := cubicRootProductThird δ B C₂ C₃ (t + e)
  have hEq {t : ℝ} (ht : 0 < t) :
      Real.sqrt ((t + d) / (t + e)) * (z₁ - t) * (z₂ - t) * (z₃ - t) = P t := by
    let r := t + e
    have hr : 0 < r := add_pos_of_pos_of_nonneg ht he
    have heq : t + d = r + δ := by unfold r δ; ring
    have hR : Real.sqrt ((t + d) / (t + e)) = outerSqrt δ r / r := by
      rw [heq, show t + e = r by rfl, Real.sqrt_div (add_nonneg hr.le hδ), outerSqrt,
        Real.sqrt_mul hr.le]
      have hsr := Real.sqrt_pos.mpr hr
      field_simp [hr.ne', hsr.ne']
      exact (Real.sq_sqrt hr.le).symm
    have hW : (z₁ - t) * (z₂ - t) * (z₃ - t) = r * cubicRootMultiplier B C₂ C₃ r := by
      unfold cubicRootMultiplier
      field_simp [hr.ne']
      unfold r B C₂ C₃ a₁ a₂ a₃
      ring
    rw [hR]
    calc
      _ = (outerSqrt δ r / r) * ((z₁ - t) * (z₂ - t) * (z₃ - t)) := by ring
      _ = P t := by
        rw [hW]
        change _ = outerSqrt δ r * cubicRootMultiplier B C₂ C₃ r
        field_simp [hr.ne']
  refine ⟨D₁, D₂, D₃, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hs : HasDerivAt P (D₁ t) t := by
      have h := (hasDerivAt_cubicRootProduct hδ B C₂ C₃ (add_pos_of_pos_of_nonneg ht he)).comp t
        ((hasDerivAt_id t).add_const e)
      simpa only [P, D₁, Function.comp_def, id_eq, mul_one] using h
    apply hs.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hEq hs
  · intro t ht
    have h := (hasDerivAt_cubicRootProductFirst hδ B C₂ C₃ (add_pos_of_pos_of_nonneg ht he)).comp t
      ((hasDerivAt_id t).add_const e)
    simpa only [D₁, D₂, Function.comp_def, id_eq, mul_one] using h
  · intro t ht
    have h := (hasDerivAt_cubicRootProductSecond hδ B C₂ C₃ (add_pos_of_pos_of_nonneg ht he)).comp t
      ((hasDerivAt_id t).add_const e)
    simpa only [D₂, D₃, Function.comp_def, id_eq, mul_one] using h
  · intro t ht
    exact cubicRootProductThird_le hδ hB hC₂ hC₃ (add_pos_of_pos_of_nonneg ht he)

/-- The sum of one ordinary normalized cubic and a square-root
weighted normalized cubic has the same four-point bound as the
sum of two normalized cubics. -/
theorem direct_sqrt_four_point_bound {d e z₁ z₂ z₃ x₁ x₂ x₃ a b c v : ℝ}
    (he : 0 ≤ e) (hde : e ≤ d)
    (hz₁ : 0 ≤ z₁ + e) (hz₂ : 0 ≤ z₂ + e) (hz₃ : 0 ≤ z₃ + e)
    (ha : 0 < a) (hav : a < v) (hvb : v < b) (hbc : b < c)
    (hzeros :
      let P (t : ℝ) := (sourceTriple x₁ x₂ x₃).eval t +
        Real.sqrt ((t + d) / (t + e)) * (z₁ - t) * (z₂ - t) * (z₃ - t)
      P a = 0 ∧ P b = 0 ∧ P c = 0) :
    let P (t : ℝ) := (sourceTriple x₁ x₂ x₃).eval t +
      Real.sqrt ((t + d) / (t + e)) * (z₁ - t) * (z₂ - t) * (z₃ - t)
    2 ≤ P v / ((a - v) * (b - v) * (c - v)) := by
  let Q := sourceTriple x₁ x₂ x₃
  let P (t : ℝ) := Q.eval t + Real.sqrt ((t + d) / (t + e)) * (z₁ - t) * (z₂ - t) * (z₃ - t)
  obtain ⟨D₁, D₂, D₃, h₁, h₂, h₃, hBound⟩ := weighted_cubic_derivatives he hde hz₁ hz₂ hz₃
  have hQ₃ : Q.derivative.derivative.derivative = C (-6) := by
    simp [Q, sourceTriple, derivative_mul, derivative_sub, derivative_add, C_ofNat]
    ring
  have hsum₁ (t : ℝ) (ht : 0 < t) :
      HasDerivAt P (Q.derivative.eval t + D₁ t) t := (Q.hasDerivAt t).add (h₁ t ht)
  have hsum₂ (t : ℝ) (ht : 0 < t) := (Q.derivative.hasDerivAt t).add (h₂ t ht)
  have hsum₃ (t : ℝ) (ht : 0 < t) := (Q.derivative.derivative.hasDerivAt t).add (h₃ t ht)
  have hh (t : ℝ) (ht : 0 < t) : Q.derivative.derivative.derivative.eval t + D₃ t ≤ -6 * 2 := by
    rw [hQ₃, eval_C]
    linarith only [hBound t ht]
  exact direct_four_point_cubic_comparison hsum₁ hsum₂ hsum₃ hh ha hav hvb hbc
    hzeros.1 hzeros.2.1 hzeros.2.2

end SPR.N7
