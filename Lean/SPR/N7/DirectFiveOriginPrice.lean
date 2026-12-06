import SPR.N7.PoleInterpolation
import SPR.N7.TwoExchangePrice

/-!
# Moving the reduced head price to the physical origin

For a normalized cubic with three positive simple poles, the reduced
degree-four numerator has negative, positive, negative residues at the
three poles. Comparing against the fixed node between the first two
poles reverses the middle and last signs. Moving the head to zero then
scales the two positive terms by smaller factors than the negative one.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

private theorem pole_sum_zero_negative {a b c f l₁ l₂ l₃ : ℝ}
    (hf : 0 < f) (hfa : f < a) (hab : a < b) (hbc : b < c)
    (hl₁ : l₁ < 0) (hl₂ : l₂ < 0)
    (h : l₁ / (f - a) + l₂ / (f - b) + l₃ / (f - c) < 0) :
    l₁ / (0 - a) + l₂ / (0 - b) + l₃ / (0 - c) < 0 := by
  have ha := hf.trans hfa
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hfc := hfa.trans (hab.trans hbc)
  have hfb := hfa.trans hab
  have α {x : ℝ} (hx : 0 < x) (hxc : x ≤ c) :
      (x - f) / x ≤ (c - f) / c := by
    apply (div_le_div_iff₀ hx hc).mpr
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hxc)]
  have scale {x l : ℝ} (hx : 0 < x) (hfx : f < x) :
      l / (0 - x) = ((x - f) / x) * (l / (f - x)) := by
    field_simp [hx.ne', sub_ne_zero.mpr hfx.ne]
    ring
  have h₁ := mul_le_mul_of_nonneg_right (α ha (hab.trans hbc).le)
    (div_nonneg_iff.mpr (Or.inr ⟨hl₁.le, sub_nonpos.mpr hfa.le⟩))
  have h₂ := mul_le_mul_of_nonneg_right (α hb hbc.le)
    (div_nonneg_iff.mpr (Or.inr ⟨hl₂.le, sub_nonpos.mpr hfb.le⟩))
  rw [scale ha hfa, scale hb hfb, scale hc hfc]
  apply lt_of_le_of_lt (add_le_add (add_le_add h₁ h₂) le_rfl)
  rw [← mul_add, ← mul_add]
  exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hfc) hc) h

/-- With the three positive reference poles and the normalized leading
terms, a strict head secant at a positive point before the first pole
implies the full strict head secant at the physical origin. -/
theorem direct_three_pole_price_at_zero {c₁ c₂ c₃ f v : ℝ} {N : ℝ[X]}
    (hf : 0 < f) (hfc : f < c₁) (h₁v : c₁ < v) (hv₂ : v < c₂) (h₂₃ : c₂ < c₃)
    (hm : N.Monic) (hd : N.natDegree = 4)
    (hn₁ : 0 < N.eval c₁) (hn₂ : 0 < N.eval c₂)
    (h : let D := sourceTriple c₁ c₂ c₃
      v - f > -(N.eval v / D.eval v) + N.eval f / D.eval f) :
    let D := sourceTriple c₁ c₂ c₃
    v > -(N.eval v / D.eval v) + N.eval 0 / D.eval 0 := by
  let D := sourceTriple c₁ c₂ c₃
  let p : Fin 3 → ℝ := ![c₁, c₂, c₃]
  have h₁₂ := h₁v.trans hv₂
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact h₁₂
    · exact h₁₂.trans h₂₃
    · exact h₂₃
  have hD : D ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_lc]
    norm_num)
  have hN : N.natDegree ≤ Fintype.card (Fin 3) + 1 := by rw [hd]; decide
  have hNc : N.coeff (Fintype.card (Fin 3) + 1) = 1 := by
    change N.coeff 4 = 1
    rw [← hd, hm.coeff_natDegree]
  let l₁ := residue D N p 0 / (v - c₁)
  let l₂ := residue D N p 1 / (v - c₂)
  let l₃ := residue D N p 2 / (v - c₃)
  have hD₁ : D.derivative.eval c₁ = -(c₂ - c₁) * (c₃ - c₁) := by
    simp [D, sourceTriple, derivative_mul, derivative_sub]
  have hD₂ : D.derivative.eval c₂ = -(c₁ - c₂) * (c₃ - c₂) := by
    simp [D, sourceTriple, derivative_mul, derivative_sub, mul_comm]
  have hl₁ : l₁ < 0 := by
    change (N.eval c₁ / D.derivative.eval c₁) / (v - c₁) < 0
    rw [hD₁]
    exact div_neg_of_neg_of_pos
      (div_neg_of_pos_of_neg hn₁ (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h₁₂))
        (sub_pos.mpr (h₁₂.trans h₂₃)))) (sub_pos.mpr h₁v)
  have hl₂ : l₂ < 0 := by
    change (N.eval c₂ / D.derivative.eval c₂) / (v - c₂) < 0
    rw [hD₂]
    exact div_neg_of_pos_of_neg
      (div_pos hn₂ (mul_pos (neg_pos.mpr (sub_neg.mpr h₁₂)) (sub_pos.mpr h₂₃)))
      (sub_neg.mpr hv₂)
  have hs {x : ℝ} (hx : x < c₁) :
      (N.eval v / D.eval v - N.eval x / D.eval x) / (v - x) =
        -1 - (l₁ / (x - c₁) + l₂ / (x - c₂) + l₃ / (x - c₃)) := by
    have hDx : D.eval x ≠ 0 := by
      rw [show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx.ne')
        (sub_ne_zero.mpr (hx.trans h₁₂).ne'))
        (sub_ne_zero.mpr (hx.trans (h₁₂.trans h₂₃)).ne')
    have hDv : D.eval v ≠ 0 := by
      rw [show D = sourceTriple c₁ c₂ c₃ by rfl, sourceTriple_eval]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁v.ne) (sub_ne_zero.mpr hv₂.ne'))
        (sub_ne_zero.mpr (hv₂.trans h₂₃).ne')
    have hxp (i : Fin 3) : x ≠ p i := by
      fin_cases i
      · exact hx.ne
      · exact (hx.trans h₁₂).ne
      · exact (hx.trans (h₁₂.trans h₂₃)).ne
    have hvp (i : Fin 3) : v ≠ p i := by
      fin_cases i
      · exact h₁v.ne'
      · exact hv₂.ne
      · exact (hv₂.trans h₂₃).ne
    have he := secant_eval_div_eq_slope_sub_residues hp.injective hD
      (sourceTriple_factors c₁ c₂ c₃) hN hDx hDv (hx.trans h₁v).ne hxp hvp
    rw [hNc, show D.leadingCoeff = -1 from sourceTriple_lc _ _ _, div_neg, div_one,
      Fin.sum_univ_three] at he
    simpa only [l₁, l₂, l₃, div_mul_eq_div_div_swap,
      show p 0 = c₁ from rfl, show p 1 = c₂ from rfl, show p 2 = c₃ from rfl] using he
  have hneg : l₁ / (f - c₁) + l₂ / (f - c₂) + l₃ / (f - c₃) < 0 := by
    have hF : -1 < (N.eval v / D.eval v - N.eval f / D.eval f) / (v - f) := by
      apply (lt_div_iff₀ (sub_pos.mpr (hfc.trans h₁v))).mpr
      change v - f > -(N.eval v / D.eval v) + N.eval f / D.eval f at h
      linarith only [h]
    rw [hs hfc] at hF
    linarith only [hF]
  have hz := pole_sum_zero_negative hf hfc h₁₂ h₂₃ hl₁ hl₂ hneg
  have hz' : -1 < (N.eval v / D.eval v - N.eval 0 / D.eval 0) / (v - 0) := by
    rw [hs (hf.trans hfc)]
    linarith only [hz]
  have hfin := (lt_div_iff₀ (sub_pos.mpr (hf.trans (hfc.trans h₁v)))).mp hz'
  change v > -(N.eval v / D.eval v) + N.eval 0 / D.eval 0
  linarith only [hfin]

end SPR.N7
