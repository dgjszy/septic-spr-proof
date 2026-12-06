import SPR.N7.SquarePriceWidthReadout

/-!
# The two ordinary width payments at the infinite exterior endpoint

After the common scaling, the first coefficient and the
highest three coefficients of the same polynomial equation
give the two required physical width signs.
-/

namespace SPR.N7

open Polynomial

/-- The normalized infinite-exterior contact polynomial. -/
noncomputable def infiniteSquareContact (e g : ℝ) : ℝ[X] :=
  C (1 / e) * (X ^ 2 - C (1 + g) * X + C (g + e))

/-- The genuine lower square determined by the early amplitude
at zero and its unit value at the last reference pole. -/
noncomputable def infiniteSquareLower (e g a : ℝ) : ℝ[X] :=
  let v := a * (1 + g / e)
  (C (1 + v) * X - C v) ^ 2

set_option maxHeartbeats 1200000 in
-- The first and the three highest coefficients come from one sextic identity.
/-- The true constant and linear ordinary widths give exactly
the two scalar tests needed for the final three-amplitude chart. -/
theorem infiniteSquare_width_budgets {t e g a : ℝ} {I U : ℝ[X]}
    (he : 0 < e) (hg : 0 < g) (ht : 0 < t)
    (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (ha : I.coeff 0 = a ^ 2) (hI₁ : I.coeff 1 = (1 + 2 * g - t) * I.coeff 2)
    (hU₂ : U.coeff 2 = 0)
    (hspec : infiniteSquareContact e g ^ 2 * I - infiniteSquareLower e g a =
      singlePoleReference t 1 * U) :
    t * U.coeff 0 * e ^ 2 =
      (e + g) * ((e + g) * I.coeff 1 + 2 * a * e + 2 * a ^ 2 * (e - 1)) ∧
      U.coeff 1 * e ^ 2 =
        a ^ 2 + I.coeff 2 * (2 * e - (1 - t) * (1 + 2 * g) - 3 * g ^ 2) := by
  let b := e + g
  let s := 1 + g
  let P : ℝ[X] := X ^ 2 - C s * X + C b
  let H := infiniteSquareLower e g a
  let T := singlePoleReference t 1
  have hg₀ : infiniteSquareContact e g = C (1 / e) * P := by
    unfold infiniteSquareContact P b s
    rw [add_comm g e]
  have hscale : C (e ^ 2) * C (1 / e) ^ 2 = (1 : ℝ[X]) := by
    rw [← map_pow, ← map_mul, ← map_one C]
    congr 1
    field_simp [he.ne']
  have hS : P ^ 2 * I - C (e ^ 2) * H = C (e ^ 2) * (T * U) := by
    have h := congrArg (fun P : ℝ[X] ↦ C (e ^ 2) * P) hspec
    change C (e ^ 2) * (infiniteSquareContact e g ^ 2 * I - H) = C (e ^ 2) * (T * U)
      at h
    rw [hg₀, mul_pow, mul_sub] at h
    have hmul : C (e ^ 2) * (C (1 / e) ^ 2 * P ^ 2 * I) = P ^ 2 * I := by
      calc
        _ = (C (e ^ 2) * C (1 / e) ^ 2) * (P ^ 2 * I) := by ring
        _ = _ := by rw [hscale, one_mul]
    rwa [hmul] at h
  have hP : P ^ 2 * I = C (b ^ 2) * I - C (2 * b * s) * (X * I) +
      C (s ^ 2 + 2 * b) * (X ^ 2 * I) - C (2 * s) * (X ^ 3 * I) + X ^ 4 * I := by
    unfold P
    simp only [map_pow, map_mul, map_add, map_ofNat]
    ring
  have hT : T * U = X ^ 3 * U - C (1 + t) * (X ^ 2 * U) + C t * (X * U) := by
    unfold T singlePoleReference
    rw [map_add, map_one]
    ring
  let v := a * (1 + g / e)
  have hH : H = C (v ^ 2) - C (2 * (1 + v) * v) * X + C ((1 + v) ^ 2) * X ^ 2 := by
    unfold H infiniteSquareLower v
    simp only [map_pow, map_mul, map_add, map_one, map_ofNat]
    ring
  rw [hP, hT, hH] at hS
  have h₁ := congrArg (fun P : ℝ[X] ↦ P.coeff 1) hS
  have h₄ := congrArg (fun P : ℝ[X] ↦ P.coeff 4) hS
  have h₆ := congrArg (fun P : ℝ[X] ↦ P.coeff 6) hS
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul,
    coeff_C, coeff_X, coeff_X_pow] at h₁ h₄ h₆
  norm_num at h₁ h₄ h₆
  have hz (P : ℝ[X]) {d j : ℕ} (h : P.natDegree ≤ d) (hj : d < j) : P.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  simp only [hz I hI (by decide : 2 < 3), hz I hI (by decide : 2 < 4),
    hz I hI (by decide : 2 < 5), hz I hI (by decide : 2 < 6), hz U hU (by decide : 3 < 4),
    hz U hU (by decide : 3 < 5), hU₂, mul_zero, zero_add, sub_zero, add_zero, zero_sub] at h₄ h₆
  rw [ha, hI₁] at h₄
  have heV : v * e = a * b := by
    unfold v b
    field_simp [he.ne'] <;> ring
  have heV' : (1 + v) * e = e + a * b := by linear_combination heV
  have hV₂ : e ^ 2 * (2 * (1 + v) * v) = 2 * (e + a * b) * (a * b) := by
    calc
      _ = 2 * ((1 + v) * e) * (v * e) := by ring
      _ = _ := by rw [heV, heV']
  rw [ha, hV₂] at h₁
  unfold b s at h₁ h₄
  refine ⟨?_, ?_⟩
  · linear_combination -h₁
  · linear_combination -h₄ + t * h₆

/-- The two true ordinary width sign hypotheses give the
nonnegative constant and strictly positive linear price signs. -/
theorem infiniteSquare_width_signs {t e g a : ℝ} {I U : ℝ[X]}
    (he : 0 < e) (hg : 0 < g) (ht : 0 < t)
    (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (ha : I.coeff 0 = a ^ 2) (hI₁ : I.coeff 1 = (1 + 2 * g - t) * I.coeff 2)
    (hU₀ : 0 ≤ U.coeff 0) (hU₁ : 0 < U.coeff 1) (hU₂ : U.coeff 2 = 0)
    (hspec : infiniteSquareContact e g ^ 2 * I - infiniteSquareLower e g a =
      singlePoleReference t 1 * U) :
    0 ≤ (e + g) * I.coeff 1 + 2 * a * e + 2 * a ^ 2 * (e - 1) ∧
    0 < a ^ 2 + I.coeff 2 * (2 * e - (1 - t) * (1 + 2 * g) - 3 * g ^ 2) := by
  obtain ⟨h₀, h₁⟩ := infiniteSquare_width_budgets he hg ht hI hU ha hI₁ hU₂ hspec
  have hw := mul_nonneg (mul_nonneg ht.le hU₀) (sq_nonneg e)
  rw [h₀] at hw
  refine ⟨nonneg_of_mul_nonneg_right hw (add_pos he hg), ?_⟩
  rw [← h₁]
  exact mul_pos hU₁ (sq_pos_of_pos he)

end SPR.N7
