import SPR.N7.SinglePoleMotionDirection
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The two interval endpoints of the single-pole motion

At the lower endpoint the negative sample is itself a reference
pole. At the contact endpoint global nonnegativity would make
a derivative vanish where the fixed ordinary width is nonzero.
-/

namespace SPR.N7

open Polynomial

/-- The value of the reduced price at a positive reference pole
is nonnegative when the late residual is nonnegative there. -/
theorem singlePole_price_at_first_nonneg {u l m v : ℝ} {H I U N : ℝ[X]}
    (hul : u < l) (hlm : l < m) (h1 : u < 1) (ha : 0 < (singlePoleContactPair l m).eval 1)
    (hH : 0 ≤ H.eval u)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I)
    (hN : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N) :
    0 ≤ N.eval u := by
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  have hG : 0 < G.eval u := by
    unfold G singlePoleContactPair
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hul) (sub_neg.mpr (hul.trans hlm))
  have hT : T.eval u = 0 := by simp [T, singlePoleReference]
  have h := congrArg (eval u) hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
    show singlePoleReference u v = T from rfl, show singlePoleContactPair l m = G from rfl,
    hT, zero_mul, add_zero] at h
  have hI : 0 ≤ I.eval u := by
    have he := mul_nonneg (sq_nonneg (1 - u)) hH
    rw [h] at he
    exact nonneg_of_mul_nonneg_right he (sq_pos_of_pos hG)
  have he := congrArg (eval u) hN
  simp only [eval_sub, eval_mul, eval_C, eval_one, eval_X,
    show singlePoleReference u v = T from rfl, show singlePoleContactPair l m = G from rfl,
    hT, zero_mul, sub_zero] at he
  have hp := mul_nonneg ha.le (mul_nonneg hG.le hI)
  rw [he] at hp
  exact nonneg_of_mul_nonneg_right hp (sub_pos.mpr h1)

/-- The first reference pole cannot reach an early double contact
while the lower residual remains nonnegative on the real line. -/
theorem singlePole_contact_boundary_impossible {l m v : ℝ} {H I U : ℝ[X]}
    (hl : 0 < l) (hlv : l < v) (hl₁ : l < 1) (hU : 0 < U.eval l)
    (hH : ∀ t, 0 ≤ H.eval t)
    (hS : (1 - X) ^ 2 * H + singlePoleReference l v * U = singlePoleContactPair l m ^ 2 * I) :
    False := by
  have hv := congrArg (eval l) hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C,
    singlePoleReference, singlePoleContactPair, sub_self, mul_zero, zero_mul, add_zero,
    zero_pow (by decide : 2 ≠ 0)] at hv
  have hH₀ : H.eval l = 0 := (mul_eq_zero.mp hv).resolve_left (sq_pos_of_pos (sub_pos.mpr hl₁)).ne'
  have hmin : IsLocalMin (fun t : ℝ ↦ H.eval t) l := by
    have h : IsMinOn (fun t : ℝ ↦ H.eval t) Set.univ l := by
      intro t _
      change H.eval l ≤ H.eval t
      rw [hH₀]
      exact hH t
    exact h.isLocalMin Filter.univ_mem
  have hHd : H.derivative.eval l = 0 := by
    rw [← H.deriv]
    exact hmin.deriv_eq_zero
  have hd := congrArg (fun p : ℝ[X] ↦ p.derivative.eval l) hS
  simp only [singlePoleReference, singlePoleContactPair, derivative_add, derivative_mul,
    derivative_pow, derivative_sub, derivative_X, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C,
    Nat.reduceSub, pow_one, sub_self, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul, hHd, hH₀] at hd
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hl (sub_neg.mpr hlv)) hU).ne hd

end SPR.N7
