import SPR.N7.CubicWidthHermite
import SPR.N7.DirectHermite
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The gain at the last-root collision

The base ratio from C08 has strictly positive derivative at the first
lower contact. At the collision of the moving root with the second
lower contact, the cubic gain is exactly minus that derivative.
-/

namespace SPR.N7

open Polynomial

private theorem width_log_derivative_le {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hn : ∀ i, 0 ≤ V.coeff i) {x : ℝ} (hx : 0 < x) (hV : 0 < V.eval x) :
    V.derivative.eval x / V.eval x ≤ 3 / x := by
  apply (div_le_div_iff₀ hV hx).mpr
  rw [eval_cubicWidth_derivative hd, eval_width_degree_three hd]
  have h₀ := hn 0
  have h₁ := mul_nonneg (hn 1) hx.le
  have h₂ := mul_nonneg (hn 2) (sq_nonneg x)
  linarith only [h₀, h₁, h₂]

/-- The direct base ratio is strictly increasing at the first lower
contact for ordinary widths of degree at most three. -/
theorem direct_five_base_derivative_pos {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hV : ∀ i, 0 ≤ V.coeff i) {u v a β : ℝ}
    (hu : 0 < u) (huv : u < v) (hva : v < a) (hβ : 0 ≤ β) (hVa : 0 < V.eval a) :
    0 < deriv (fun t : ℝ ↦ (t + β) * (t - u)^2 * (t - v)^2 / (t * V.eval t)) a := by
  let N := (X + C β) * (X - C u)^2 * (X - C v)^2
  let D := X * V
  have hv := hu.trans huv
  have ha := hv.trans hva
  have hau := huv.trans hva
  have hsum := add_pos_of_pos_of_nonneg ha hβ
  have hneN : N.eval a = (a + β) * (a - u)^2 * (a - v)^2 := by simp [N]
  have hneD : D.eval a = a * V.eval a := by simp [D]
  have hNpos : 0 < N.eval a := by
    rw [hneN]
    exact mul_pos (mul_pos hsum (sq_pos_of_pos (sub_pos.mpr hau))) (sq_pos_of_pos (sub_pos.mpr hva))
  have hDpos : 0 < D.eval a := by
    rw [hneD]
    exact mul_pos ha hVa
  have hNratio : N.derivative.eval a / N.eval a =
      1 / (a + β) + 2 / (a - u) + 2 / (a - v) := by
    rw [hneN]
    simp [N, derivative_mul, derivative_pow, derivative_add, derivative_sub]
    field_simp [hsum.ne', sub_ne_zero.mpr hau.ne', sub_ne_zero.mpr hva.ne']
  have hDratio : D.derivative.eval a / D.eval a =
      1 / a + V.derivative.eval a / V.eval a := by
    rw [hneD]
    simp [D, derivative_mul]
    field_simp [ha.ne', hVa.ne']
  have hwidth := width_log_derivative_le hd hV ha hVa
  have hleft : 2 / a < 2 / (a - u) := by
    apply (div_lt_div_iff₀ ha (sub_pos.mpr hau)).mpr
    linarith only [hu]
  have hright : 2 / a < 2 / (a - v) := by
    apply (div_lt_div_iff₀ ha (sub_pos.mpr hva)).mpr
    linarith only [hv]
  have hlog : D.derivative.eval a / D.eval a < N.derivative.eval a / N.eval a := by
    rw [hDratio, hNratio]
    have h := one_div_pos.mpr hsum
    simp only [div_eq_mul_inv] at hwidth hleft hright h ⊢
    linarith only [hwidth, hleft, hright, h]
  have hnum := (div_lt_div_iff₀ hDpos hNpos).mp hlog
  have hfun : (fun t : ℝ ↦ (t + β) * (t - u)^2 * (t - v)^2 / (t * V.eval t)) =
      (fun t ↦ N.eval t / D.eval t) := by
    funext t
    simp [N, D]
  have hquot := ((N.hasDerivAt a).div (D.hasDerivAt a) hDpos.ne').deriv
  change deriv (fun t ↦ N.eval t / D.eval t) a = _ at hquot
  rw [hfun, hquot]
  apply div_pos _ (sq_pos_of_pos hDpos)
  rw [mul_comm (N.eval a)]
  exact sub_pos.mpr hnum

/-- When the last root has reached the second lower contact, the cubic
coefficient of the interpolant equals the base slope at the first contact. -/
theorem direct_five_collision_cubic_coeff {a b : ℝ} (hab : a ≠ b) (J dJ : ℝ) :
    (directHermite a b ((b - a)^2 * J) 0 ((b - a)^2 * dJ - 2 * (b - a) * J) 0).coeff 3 =
      dJ := by
  let S := (X - C b) ^ 2
  let P := S * (C J + C dJ * (X - C a))
  have hsM : S.Monic := (monic_X_sub_C b).pow 2
  have hsd : S.natDegree = 2 := by
    rw [show S = (X - C b)^2 by rfl, natDegree_pow]
    simp
  have ht : (C J + C dJ * (X - C a)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le a))
  have hdeg : P.natDegree ≤ 3 := by
    calc
      P.natDegree ≤ S.natDegree + (C J + C dJ * (X - C a)).natDegree := natDegree_mul_le
      _ ≤ 3 := by
        rw [hsd]
        exact Nat.add_le_add_left ht 2
  have hva : P.eval a = (b - a)^2 * J := by
    simp only [P, S, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, sub_self,
      mul_zero, add_zero]
    ring
  have hda : P.derivative.eval a = (b - a)^2 * dJ - 2 * (b - a) * J := by
    simp [P, S, derivative_mul, derivative_pow, derivative_add, derivative_sub]
    ring
  have hvb : P.eval b = 0 := by simp [P, S]
  have hdb : P.derivative.eval b = 0 := by
    simp [P, S, derivative_mul, derivative_pow, derivative_add, derivative_sub]
  have hP := eq_directHermite hab hdeg
  rw [hva, hvb, hda, hdb] at hP
  rw [← hP]
  have he : P = C J * S + C dJ * (S * (X - C a)) := by
    unfold P
    ring
  rw [he, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (show S.natDegree < 3 by omega), mul_zero, zero_add]
  have hdm : (S * (X - C a)).natDegree = 3 := by
    rw [hsM.natDegree_mul (monic_X_sub_C a), hsd, natDegree_X_sub_C]
  rw [← hdm, (hsM.mul (monic_X_sub_C a)).coeff_natDegree, mul_one]

/-- The gain at the collision `w = b` is strictly negative for the
ordinary-width base ratio in the five-contact transport. -/
theorem direct_five_collision_gain_neg {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hV : ∀ i, 0 ≤ V.coeff i) {u v a b β : ℝ}
    (hu : 0 < u) (huv : u < v) (hva : v < a) (hab : a < b) (hβ : 0 ≤ β)
    (hVa : 0 < V.eval a) :
    let J (t : ℝ) := (t + β) * (t - u)^2 * (t - v)^2 / (t * V.eval t)
    (-(directHermite a b ((b - a)^2 * J a) 0
      ((b - a)^2 * deriv J a - 2 * (b - a) * J a) 0).coeff 3) < 0 := by
  dsimp only
  rw [direct_five_collision_cubic_coeff hab.ne]
  exact neg_neg_of_pos (direct_five_base_derivative_pos hd hV hu huv hva hβ hVa)

end SPR.N7
