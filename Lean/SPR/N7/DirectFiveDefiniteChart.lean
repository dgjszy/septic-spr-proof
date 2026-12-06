import SPR.N7.DirectFiveNormalizedCharge

/-!
# Normalized definite terminal charts

The chart keeps the physical origin, the interlaced contacts and
poles, the ordinary width, and the last two signed head charges.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial

/-- A normalized definite terminal chart carrying the necessary
spectral identity and the last two head charges. -/
structure DefiniteChart where
  o : ℝ
  c₁ : ℝ
  u : ℝ
  v : ℝ
  c₂ : ℝ
  a : ℝ
  b : ℝ
  c₃ : ℝ
  w : ℝ
  W : ℝ[X]
  origin_neg : o < 0
  origin_first : o < c₁
  first_u : c₁ < u
  u_v : u < v
  v_second : v < c₂
  second_a : c₂ < a
  a_b : a < b
  b_third : b < c₃
  third_w : c₃ < w
  width_positive : ∀ t > o, 0 < W.eval t
  width_quadratic_nonneg : 0 ≤ W.coeff 2
  width_origin_derivative : 0 ≤ W.derivative.eval o
  spectrum :
    sourceTriple u v w ^ 2 - sourceTriple c₁ c₂ c₃ * W =
      ((X - C a) * (X - C b)) ^ 2 * (X ^ 2 + C 4)
  late_charge :
    ReducedChart.normalizedHeadCharge (sourceTriple c₁ c₂ c₃) ((X - C a) * (X - C b)) v o c₂ <
      -ReducedChart.normalizedHeadCharge (sourceTriple c₁ c₂ c₃) ((X - C a) * (X - C b)) v o c₃

/-- A definite common-zero residual of the original chart gives
all data of the affine normalized chart. -/
theorem ReducedChart.definite_chart {F : DirectFiveGeometry} {w₀ : ℝ}
    (E : F.ReducedChart w₀) {z ε : ℝ} (hε : 0 < ε)
    (hH : E.H = (X - C z) ^ 2 + C (ε ^ 2)) :
    Nonempty DefiniteChart := by
  obtain ⟨hz, htail⟩ := E.definite_center_and_tail hε hH
  let s := ε / 2
  let r := normalizedCoordinate z s
  let W := normalizedWidth E.width z s
  have hs : 0 < s := by unfold s; positivity
  have hr : StrictMono r := by
    intro x y hxy
    exact div_lt_div_of_pos_right (sub_lt_sub_right hxy z) hs
  have h₁₂ := E.first_gap.2.trans (F.upper_order.trans E.second_gap.1)
  have h₂₃ := E.second_gap.2.trans (F.lower_order.trans E.last_gap.1)
  have hc₁ := F.head_pos.trans E.first_gap.1
  have hc₂ := hc₁.trans h₁₂
  have hc₃ := hc₂.trans h₂₃
  have h₂D : E.reference.derivative.eval E.c₂ ≠ 0 := by
    have h₁ := sub_ne_zero.mpr h₁₂.ne
    have h₃ := sub_ne_zero.mpr h₂₃.ne.symm
    rw [reference, sourceTriple_derivative_eval]
    simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
    exact neg_ne_zero.mpr (mul_ne_zero h₁ h₃)
  have h₃D : E.reference.derivative.eval E.c₃ ≠ 0 := by
    have h₁ := sub_ne_zero.mpr (h₁₂.trans h₂₃).ne
    have h₂ := sub_ne_zero.mpr h₂₃.ne
    rw [reference, sourceTriple_derivative_eval]
    simp only [sub_self, mul_zero, add_zero]
    exact neg_ne_zero.mpr (mul_ne_zero h₁ h₂)
  have hVd : E.width.natDegree ≤ 2 :=
    (natDegree_C_mul_le (F.jets.gain w₀ 0) F.width).trans E.width_degree
  have hVi (i : ℕ) : 0 ≤ E.width.coeff i := by
    simp only [width, coeff_C_mul]
    exact mul_nonneg E.gain_pos.le (F.width_coeff_nonneg i)
  refine ⟨⟨r 0, r E.c₁, r F.u, r F.v, r E.c₂, r F.a, r F.b, r E.c₃, r w₀, W,
    div_neg_of_neg_of_pos (by simpa using hz) hs, hr hc₁, hr E.first_gap.2, hr F.upper_order,
    hr E.second_gap.1, hr E.second_gap.2, hr F.lower_order, hr E.last_gap.1, hr E.last_gap.2,
    ?_, ?_, ?_, E.definite_spectrum_normalization hε hH, ?_⟩⟩
  · intro t ht
    rw [show W = normalizedWidth E.width z s from rfl, normalizedWidth_eval hVd hs.ne']
    have ht' : 0 < z + s * t := by
      have he : (0 - z) / s < t := ht
      have hc := (div_lt_iff₀ hs).mp he
      linarith only [hc]
    exact div_pos (E.width_pos ht') (pow_pos hs _)
  · have he : W.coeff 2 = E.width.coeff 2 / s := by
      simp only [W, normalizedWidth, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [he]
    exact div_nonneg (hVi 2) hs.le
  · rw [show W = normalizedWidth E.width z s from rfl,
      normalizedWidth_derivative_at_origin E.width hs.ne']
    exact div_nonneg (hVi 1) (sq_nonneg s)
  · rw [E.normalizedHeadCharge_eq hε hH hc₂.ne' E.second_gap.1.ne h₂D,
      E.normalizedHeadCharge_eq hε hH hc₃.ne' (E.second_gap.1.trans h₂₃).ne h₃D]
    exact htail

end SPR.N7.DirectFiveGeometry
