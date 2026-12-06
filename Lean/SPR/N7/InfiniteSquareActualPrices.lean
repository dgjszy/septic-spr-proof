import SPR.N7.SquareExteriorTransport
import SPR.N7.InfiniteSquareAmplitude
import SPR.N7.InfiniteSquareStrictPrices
import SPR.N7.InfiniteSquareWidthBudgets

/-!
# All eight genuine comparisons at the infinite exterior endpoint

The same limiting amplitude fixes the square, both early
heights and all ordinary widths. The first two independent
price ratios remain the ratios of the original finite chart.
-/

namespace SPR.N7

open Polynomial Set

/-- The infinite exterior comparisons prior to the rational cube substitution. -/
structure InfiniteSquareActualPrices where
  t : ℝ
  g : ℝ
  a : ℝ
  B : ℝ
  e : ℝ
  t_pos : 0 < t
  t_lt_one : t < 1
  g_pos : 0 < g
  g_lt_t : g < t
  a_mem : a ∈ Ioo 0 1
  B_gt_t : t < B
  e_pos : 0 < e
  conic : B ^ 2 = t * (1 + 2 * g) / (2 + 2 * g - t) +
    (1 - t * (1 + 2 * g) / (2 + 2 * g - t)) * a ^ 2
  contact_eq : t = (1 - t) * a * (1 + g / e) +
    B * (1 - (1 - t) * (t - g) / e)
  Kzero_pos : 0 < 1 + g / e
  Kfirst_pos : 0 < 1 - (1 - t) * (t - g) / e
  strict_price : (1 - t) * a * Real.sqrt (1 + g / e) +
    B * Real.sqrt (1 - (1 - t) * (t - g) / e) < t
  constant_budget : 0 ≤ (e + g) * ((1 + 2 * g - t) * ((1 - a ^ 2) / (2 + 2 * g - t))) +
    2 * a * e + 2 * a ^ 2 * (e - 1)
  linear_budget : 0 < a ^ 2 + (1 - a ^ 2) / (2 + 2 * g - t) *
    (2 * e - (1 - t) * (1 + 2 * g) - 3 * g ^ 2)

/-- The actual algebraic limit has the eight necessary scalar comparisons. -/
theorem SquarePriceFaceChart.infinite_prices (F : SquarePriceFaceChart) {x : ℝ}
    (hx : x ∈ Ioo F.x 1) (hquad : F.exteriorPrices.quadraticBudget 0 x = 0)
    (h₂ : 0 < F.exteriorPrices.i₂ x)
    (hU₀ : 0 ≤ (F.exteriorPrices.width 0 x).coeff 0)
    (hU₁ : 0 < (F.exteriorPrices.width 0 x).coeff 1)
    (hU₂ : (F.exteriorPrices.width 0 x).coeff 2 = 0)
    (hprice : F.p * x + (1 - x) / F.q < 1) :
    Nonempty InfiniteSquareActualPrices := by
  let A := F.exteriorPrices
  let t := F.t
  let S := A.rootSum 0
  let g := S - 1
  let e := (A.g₂ 0)⁻¹
  let K := A.contact 0
  let H := A.lower x
  let I := A.early x
  let U := A.width 0 x
  let a := t * x / ((1 - t) * A.P)
  let B := t * (1 - x) / A.Q
  have ht : 0 < t := F.t_pos
  have ht₁ : t < 1 := F.t_lt_one
  have hgap := sub_pos.mpr ht₁
  have hp := zero_lt_one.trans A.P_gt_one
  have hg₂ := A.g₂_pos (by norm_num : (0 : ℝ) ≤ 1)
  have he : 0 < e := inv_pos.mpr hg₂
  have hx₀ : 0 < x := F.x_pos.trans hx.1
  have ha : 0 < a := div_pos (mul_pos ht hx₀) (mul_pos hgap hp)
  have hB : 0 < B := div_pos (mul_pos ht (sub_pos.mpr hx.2)) A.Q_pos
  have hg : 0 < g := sub_pos.mpr (A.rootSum_gt_one (by norm_num) (by norm_num))
  have hgt : g < t := by
    have h : A.rootSum 0 < 1 + t := A.rootSum_at_zero
    unfold g S
    linarith only [h]
  have hK₁ : K.eval 1 = 1 := by
    have h : K.eval 1 = (A.exterior 0).eval 1 * 1 := A.contact_vals 0 2
    simpa [SquareExteriorPrices.exterior] using h
  have hP : A.P = 1 + g / e := by
    have hS : S * A.g₂ 0 = -A.g₁ 0 := div_mul_cancel₀ _ hg₂.ne'
    have hv : A.P + A.g₁ 0 + A.g₂ 0 = 1 := by
      simpa [K, SquareExteriorPrices.contact] using hK₁
    change A.P = 1 + (S - 1) / (A.g₂ 0)⁻¹
    rw [div_inv_eq_mul]
    linear_combination hv - hS
  have hK : K = infiniteSquareContact e g := by
    have he0 : 1 / e = A.g₂ 0 := by simp [e]
    have hasum : S * A.g₂ 0 = -A.g₁ 0 := div_mul_cancel₀ _ hg₂.ne'
    have h₀ : A.P = (1 / e) * (g + e) := by
      rw [hP]
      field_simp [he.ne']
      ring
    have h₁ : A.g₁ 0 = -((1 / e) * (1 + g)) := by
      rw [he0]
      unfold g
      linear_combination hasum
    unfold K SquareExteriorPrices.contact infiniteSquareContact
    rw [h₀, h₁, ← he0]
    simp only [map_mul, map_neg]
    ring
  have hKt : A.Q = 1 - (1 - t) * (t - g) / e := by
    have heq : K.eval t = (A.exterior 0).eval t * A.Q := A.contact_vals 0 1
    rw [hK] at heq
    unfold infiniteSquareContact SquareExteriorPrices.exterior at heq
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_pow, eval_one, zero_mul,
      sub_zero, one_mul] at heq
    calc
      _ = (t ^ 2 - (1 + g) * t + (g + e)) / e := by rw [← heq, one_div, div_eq_mul_inv]; ring
      _ = (e - (1 - t) * (t - g)) / e := by ring
      _ = _ := by rw [sub_div, div_self he.ne']
  have hI₀ : I.coeff 0 = a ^ 2 := by
    have heq : I.coeff 0 = A.earlyZero x := by
      norm_num [I, SquareExteriorPrices.early, coeff_C_mul, coeff_X_pow, coeff_X_mul]
    rw [heq]
    change t ^ 2 * x ^ 2 / ((1 - t) ^ 2 * A.P ^ 2) = a ^ 2
    unfold a
    rw [div_pow, mul_pow, mul_pow]
  have hI₂ : I.coeff 2 = A.i₂ x := by
    norm_num [I, SquareExteriorPrices.early, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_mul]
  have hI₁ : I.coeff 1 = (1 + 2 * g - t) * I.coeff 2 := by
    rw [hI₂]
    have h : A.i₁ x = (2 * S - 1 - t) * A.i₂ x := sub_eq_zero.mp hquad
    have hc : I.coeff 1 = A.i₁ x := by
      norm_num [I, SquareExteriorPrices.early, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_mul]
    rw [hc, h]
    unfold g
    ring
  have hIone : I.eval 1 = 1 := by
    have h : I.eval 1 = H.eval 1 / (1 : ℝ) ^ 2 := A.early_matches_lower x 2
    rw [h]
    simp [H, SquareExteriorPrices.lower]
  have hIdegree : I.natDegree ≤ 2 := by unfold I SquareExteriorPrices.early; compute_degree
  have hIt : I.eval t = B ^ 2 := by
    have heq : I.eval t = H.eval t / A.Q ^ 2 := A.early_matches_lower x 1
    rw [heq]
    unfold H B
    rw [A.lower_eval, show A.t = t from rfl]
    field_simp [ht.ne', hgap.ne', A.Q_pos.ne']
    ring
  obtain ⟨ham, _, _, _, hconic, hI₂read⟩ := infiniteSquare_early_conic ht ht₁ hg
    hIdegree (by rw [hI₀]; exact sq_pos_of_pos ha) (by rwa [hI₂]) hI₁ hIone
  rw [hI₀, Real.sqrt_sq ha.le] at ham hI₂read
  rw [hI₀, hIt, Real.sqrt_sq ha.le, Real.sqrt_sq hB.le] at hconic
  have hBgt : t < B := by
    have hbound := A.quadraticBudget_amplitude_bound
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hx.2.le h₂ hquad
    apply (lt_div_iff₀ A.Q_pos).mpr
    exact mul_lt_mul_of_pos_left (by linarith only [hbound]) ht
  have hcontact : t = (1 - t) * a * A.P + B * A.Q := by
    unfold a B
    field_simp [hgap.ne', hp.ne', A.Q_pos.ne']
    ring
  have hsqrtP : Real.sqrt A.P = F.p⁻¹ := by
    change Real.sqrt ((F.p ^ 2)⁻¹) = _
    rw [Real.sqrt_inv, Real.sqrt_sq F.p_pos.le]
  have hsqrtQ : Real.sqrt A.Q = F.q := Real.sqrt_sq F.q_pos.le
  have hprice₁ : (1 - t) * a * Real.sqrt A.P + B * Real.sqrt A.Q =
      t * (F.p * x + (1 - x) / F.q) := by
    rw [hsqrtP, hsqrtQ]
    unfold a B
    rw [show A.P = (F.p ^ 2)⁻¹ from rfl, show A.Q = F.q ^ 2 from rfl]
    field_simp [F.p_pos.ne', F.q_pos.ne', hgap.ne']
  have hH : H = infiniteSquareLower e g a := by
    have hv : t * x / (1 - t) = a * (1 + g / e) := by
      rw [← hP]
      unfold a
      field_simp [hgap.ne', hp.ne']
    dsimp only [H, SquareExteriorPrices.lower, infiniteSquareLower]
    change (C (1 + t * x / (1 - t)) * X - C (t * x / (1 - t))) ^ 2 = _
    rw [hv]
  have hspec : infiniteSquareContact e g ^ 2 * I - infiniteSquareLower e g a =
      singlePoleReference t 1 * U := by
    have h := A.width_spectrum (r := 0) (by norm_num) x
    change (A.exterior 0) ^ 2 * H + singlePoleReference t 1 * U = K ^ 2 * I at h
    rw [hH, hK, show A.exterior 0 = 1 by simp [SquareExteriorPrices.exterior],
      one_pow, one_mul] at h
    exact sub_eq_of_eq_add (by linear_combination -h)
  obtain ⟨hW₀, hW₁⟩ := infiniteSquare_width_signs he hg ht hIdegree (A.width_degree 0 x)
    hI₀ hI₁ hU₀ hU₁ hU₂ hspec
  refine ⟨⟨t, g, a, B, e, ht, ht₁, hg, hgt, ham, hBgt, he, hconic, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [hP, hKt] at hcontact
  · rwa [← hP]
  · rw [← hKt]
    exact A.Q_pos
  · rw [← hP, ← hKt, hprice₁]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hprice ht
  · rwa [hI₁, hI₂read] at hW₀
  · rwa [hI₂read] at hW₁

end SPR.N7
