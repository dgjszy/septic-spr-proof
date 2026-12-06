import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The four-point comparison in the saturated terminal case

Three applications of Rolle compare the original function with the
cubic through its three zeros and the single test value.
-/

namespace SPR.N7

open Set

private theorem rolle_positive {P D : ℝ → ℝ}
    (hD : ∀ t > 0, HasDerivAt P (D t) t) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (he : P x = P y) :
    ∃ z ∈ Ioo x y, D z = 0 := by
  have hc : ContinuousOn P (Icc x y) := by
    intro t ht
    exact (hD t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_zero hxy hc he (fun t ht ↦ hD t (hx.trans ht.1))

private theorem rolle_three_positive {P D₁ D₂ D₃ : ℝ → ℝ}
    (h₁ : ∀ t > 0, HasDerivAt P (D₁ t) t)
    (h₂ : ∀ t > 0, HasDerivAt D₁ (D₂ t) t)
    (h₃ : ∀ t > 0, HasDerivAt D₂ (D₃ t) t)
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hPa : P a = 0) (hPb : P b = 0) (hPc : P c = 0) (hPd : P d = 0) :
    ∃ t ∈ Ioo a d, D₃ t = 0 := by
  obtain ⟨x, hx, he⟩ := rolle_positive h₁ ha hab (hPa.trans hPb.symm)
  obtain ⟨y, hy, hf⟩ := rolle_positive h₁ (ha.trans hab) hbc (hPb.trans hPc.symm)
  obtain ⟨z, hz, hg⟩ := rolle_positive h₁ (ha.trans (hab.trans hbc)) hcd (hPc.trans hPd.symm)
  obtain ⟨u, hu, hu0⟩ := rolle_positive h₂ (ha.trans hx.1) (hx.2.trans hy.1) (he.trans hf.symm)
  obtain ⟨v, hv, hv0⟩ := rolle_positive h₂ (ha.trans (hab.trans hy.1)) (hy.2.trans hz.1)
    (hf.trans hg.symm)
  obtain ⟨t, ht, ht0⟩ := rolle_positive h₃ (ha.trans (hx.1.trans hu.1)) (hu.2.trans hv.1)
    (hu0.trans hv0.symm)
  exact ⟨t, ⟨hx.1.trans (hu.1.trans ht.1), ht.2.trans (hv.2.trans hz.2)⟩, ht0⟩

/-- A bound on the third derivative controls the value at the fourth
positive node relative to the cubic with the other three nodes as roots. -/
theorem direct_four_point_cubic_comparison {P D₁ D₂ D₃ : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t > 0, HasDerivAt P (D₁ t) t)
    (h₂ : ∀ t > 0, HasDerivAt D₁ (D₂ t) t)
    (h₃ : ∀ t > 0, HasDerivAt D₂ (D₃ t) t)
    (hBound : ∀ t > 0, D₃ t ≤ -6 * m) {a b c v : ℝ}
    (ha : 0 < a) (hav : a < v) (hvb : v < b) (hbc : b < c)
    (hPa : P a = 0) (hPb : P b = 0) (hPc : P c = 0) :
    m ≤ P v / ((a - v) * (b - v) * (c - v)) := by
  let Q (t : ℝ) := a * b * c - (a * b + a * c + b * c) * t + (a + b + c) * t ^ 2 - t ^ 3
  let Q₁ (t : ℝ) := -(a * b + a * c + b * c) + 2 * (a + b + c) * t - 3 * t ^ 2
  let Q₂ (t : ℝ) := 2 * (a + b + c) - 6 * t
  let k := P v / ((a - v) * (b - v) * (c - v))
  have hQ (t : ℝ) : Q t = (a - t) * (b - t) * (c - t) := by unfold Q; ring
  have hQ₁ (t : ℝ) : HasDerivAt Q (Q₁ t) t := by
    unfold Q Q₁
    convert (((((hasDerivAt_id t).const_mul (a * b + a * c + b * c)).const_sub
      (a * b * c)).add (((hasDerivAt_id t).pow 2).const_mul (a + b + c))).sub
      ((hasDerivAt_id t).pow 3)) using 1 <;> simp <;> ring
  have hQ₂ (t : ℝ) : HasDerivAt Q₁ (Q₂ t) t := by
    unfold Q₁ Q₂
    convert ((((hasDerivAt_id t).const_mul (2 * (a + b + c))).const_add
      (-(a * b + a * c + b * c))).sub (((hasDerivAt_id t).pow 2).const_mul 3))
      using 1 <;> simp <;> ring
  have hQ₃ (t : ℝ) : HasDerivAt Q₂ (-6) t := by
    simpa [Q₂] using (((hasDerivAt_id t).const_mul 6).const_sub (2 * (a + b + c)))
  have hf₁ (t : ℝ) (ht : 0 < t) :=
    (h₁ t ht).sub ((hQ₁ t).const_mul k)
  have hf₂ (t : ℝ) (ht : 0 < t) :=
    (h₂ t ht).sub ((hQ₂ t).const_mul k)
  have hf₃ (t : ℝ) (ht : 0 < t) :=
    (h₃ t ht).sub ((hQ₃ t).const_mul k)
  have hzA : P a - k * Q a = 0 := by rw [hPa, hQ]; ring
  have hzB : P b - k * Q b = 0 := by rw [hPb, hQ]; ring
  have hzC : P c - k * Q c = 0 := by rw [hPc, hQ]; ring
  have hzV : P v - k * Q v = 0 := by
    rw [hQ]
    unfold k
    rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hav.ne)
      (sub_ne_zero.mpr hvb.ne')) (sub_ne_zero.mpr (hvb.trans hbc).ne')), sub_self]
  obtain ⟨t, ht, h0⟩ := rolle_three_positive hf₁ hf₂ hf₃ ha hav hvb hbc hzA hzV hzB hzC
  have hf := hBound t (ha.trans ht.1)
  change m ≤ k
  linarith only [hf, h0]

end SPR.N7
