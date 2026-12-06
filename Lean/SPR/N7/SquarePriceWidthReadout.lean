import SPR.N7.SquarePriceContactReadout
import Mathlib.Tactic

/-!
# Ordinary width coefficients of the normalized square

The constant and linear payments come from the first two
Taylor coefficients. The cubic and quadratic payments
come from the highest two coefficients of the same identity.
-/

namespace SPR.N7

open Polynomial

private theorem squarePrice_eq_quadratic {P : ℝ[X]} (hd : P.natDegree ≤ 2) :
    P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hx := motionQuadratic_eval hd x
  linear_combination hx

set_option maxHeartbeats 1000000 in
/-- The exact ordinary width readout for the three-pole normalized spectrum. -/
theorem squarePrice_width_readout {t e : ℝ} {G I H U : ℝ[X]}
    (hG : G.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hH : H.natDegree ≤ 2)
    (hU : U.natDegree ≤ 3)
    (hS : (C e - X) ^ 2 * H + singlePoleReference t 1 * U = G ^ 2 * I) :
    let g₀ := G.coeff 0
    let g₁ := G.coeff 1
    let g₂ := G.coeff 2
    let i₀ := I.coeff 0
    let i₁ := I.coeff 1
    let i₂ := I.coeff 2
    let h₀ := H.coeff 0
    let h₁ := H.coeff 1
    let h₂ := H.coeff 2
    t * U.coeff 0 = 2 * g₀ * g₁ * i₀ + g₀ ^ 2 * i₁ - e ^ 2 * h₁ + 2 * e * h₀ ∧
      t * U.coeff 1 = (g₁ ^ 2 + 2 * g₀ * g₂) * i₀ + 2 * g₀ * g₁ * i₁ + g₀ ^ 2 * i₂ -
        e ^ 2 * h₂ + 2 * e * h₁ - h₀ + (1 + t) * U.coeff 0 ∧
      U.coeff 2 = g₂ * (2 * g₁ * i₂ + (i₁ + (1 + t) * i₂) * g₂) ∧
      U.coeff 3 = g₂ ^ 2 * i₂ := by
  let g₀ := G.coeff 0
  let g₁ := G.coeff 1
  let g₂ := G.coeff 2
  let i₀ := I.coeff 0
  let i₁ := I.coeff 1
  let i₂ := I.coeff 2
  let h₀ := H.coeff 0
  let h₁ := H.coeff 1
  let h₂ := H.coeff 2
  have hGC : G = C g₀ + C g₁ * X + C g₂ * X ^ 2 := squarePrice_eq_quadratic hG
  have hT : singlePoleReference t 1 = X ^ 3 - C (1 + t) * X ^ 2 + C t * X := by
    unfold singlePoleReference
    rw [map_add, map_one]
    ring
  have hShift : singlePoleReference t 1 * U =
      X ^ 3 * U - C (1 + t) * (X ^ 2 * U) + C t * (X * U) := by rw [hT]; ring
  have hP : (C e - X) ^ 2 * H =
      C (e ^ 2) * H - C (2 * e) * (X * H) + X ^ 2 * H := by
    rw [map_pow, map_mul, map_ofNat]
    ring
  have hF : G ^ 2 * I =
      (C (g₀ ^ 2) + C (2 * g₀ * g₁) * X + C (g₁ ^ 2 + 2 * g₀ * g₂) * X ^ 2 +
        C (2 * g₁ * g₂) * X ^ 3 + C (g₂ ^ 2) * X ^ 4) * I := by
    conv_lhs => rw [hGC]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hF' : G ^ 2 * I = C (g₀ ^ 2) * I + C (2 * g₀ * g₁) * (X * I) +
      C (g₁ ^ 2 + 2 * g₀ * g₂) * (X ^ 2 * I) + C (2 * g₁ * g₂) * (X ^ 3 * I) +
      C (g₂ ^ 2) * (X ^ 4 * I) := by rw [hF]; ring
  rw [hP, hShift, hF'] at hS
  have he₁ := congrArg (fun P : ℝ[X] ↦ P.coeff 1) hS
  have he₂ := congrArg (fun P : ℝ[X] ↦ P.coeff 2) hS
  have he₅ := congrArg (fun P : ℝ[X] ↦ P.coeff 5) hS
  have he₆ := congrArg (fun P : ℝ[X] ↦ P.coeff 6) hS
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul'] at he₁ he₂ he₅ he₆
  have hzero (P : ℝ[X]) {d j : ℕ} (h : P.natDegree ≤ d) (hj : d < j) : P.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)
  norm_num at he₁ he₂ he₅ he₆
  simp only [hzero H hH (by decide : 2 < 3), hzero H hH (by decide : 2 < 4),
    hzero H hH (by decide : 2 < 5), hzero H hH (by decide : 2 < 6),
    hzero I hI (by decide : 2 < 3), hzero I hI (by decide : 2 < 4),
    hzero I hI (by decide : 2 < 5), hzero I hI (by decide : 2 < 6),
    hzero U hU (by decide : 3 < 4), hzero U hU (by decide : 3 < 5), mul_zero,
    add_zero, sub_zero, zero_add, zero_sub] at he₅ he₆
  change t * U.coeff 0 = _ ∧ t * U.coeff 1 = _ ∧ U.coeff 2 = _ ∧ U.coeff 3 = _
  have hhigh : U.coeff 3 = g₂ ^ 2 * i₂ := he₆
  refine ⟨?_, ?_, ?_, hhigh⟩
  · linear_combination he₁
  · linear_combination he₂
  · rw [hhigh] at he₅
    linear_combination he₅

end SPR.N7
