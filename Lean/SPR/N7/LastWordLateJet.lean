import SPR.N7.LastWordJetLogarithms
import SPR.N7.LastWordLateCrossCharge

/-!
# The true late upper jet and its retained cross term

The late source spectrum is the square of the two true lower factors
times the same positive residual. Substituting its derivative gives
the late charge with the original width's logarithmic derivative.
-/

namespace SPR.N7

open Polynomial

/-- The logarithmic derivative of the product of the fixed two late factors. -/
theorem lastWord_late_factor_log {c d e : ℝ} (hcd : c < d) (hce : c < e) :
    let D : ℝ[X] := (C d - X) * (C e - X)
    D.derivative.eval c / D.eval c = -1 / (d - c) - 1 / (e - c) := by
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_sub,
    eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_neg, eval_one]
  field_simp [(sub_pos.mpr hcd).ne', (sub_pos.mpr hce).ne']
  ring

/-- The two exact late zero jets preserve both distance factors and
the physical logarithmic derivative of the actual odd width. -/
theorem lastWord_late_log_of_actual_jet {c d e u v α β γ : ℝ} {U S : ℝ[X]}
    (hcd : c < d) (hce : c < e) (hu : u < c) (hv : c < v)
    (hβ : 0 < β) (hγ : 0 < γ) (hU : 0 < U.eval c)
    (hS : S = ((C d - X) * (C e - X)) ^ 2 *
        (C γ * ((X - C α) ^ 2 + C (β ^ 2))) - U * lastWordOddQuadratic u v)
    (h0 : S.eval c = 0) (h1 : S.derivative.eval c = 0) :
    lastWordOddWindowSlope u v c / (2 * lastWordOddWindow u v c) =
      -1 / (d - c) - 1 / (e - c) +
        (c - α) / lastWordLateDistanceSq α β c - (U.derivative.eval c / U.eval c) / 2 := by
  let D : ℝ[X] := (C d - X) * (C e - X)
  let H : ℝ[X] := C γ * ((X - C α) ^ 2 + C (β ^ 2))
  let Q := lastWordOddQuadratic u v
  have hD : 0 < D.eval c := by
    simp only [D, eval_mul, eval_sub, eval_C, eval_X]
    exact mul_pos (sub_pos.mpr hcd) (sub_pos.mpr hce)
  have hI : 0 < lastWordLateDistanceSq α β c := by
    unfold lastWordLateDistanceSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ)
  have hHread : H.eval c = γ * lastWordLateDistanceSq α β c := by
    simp only [H, lastWordLateDistanceSq, eval_mul, eval_add, eval_sub,
      eval_pow, eval_C, eval_X]
  have hH : 0 < H.eval c := hHread.symm ▸ mul_pos hγ hI
  have hQ : 0 < Q.eval c := by
    rw [(lastWordOddQuadratic_jet u v c).1]
    exact mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hS' : S = D ^ 2 * H - U * Q := hS
  have hV := congrArg (eval c) hS'
  rw [h0] at hV
  simp only [eval_sub, eval_mul, eval_pow, eq_comm (a := (0 : ℝ)), sub_eq_zero] at hV
  have hD' := congrArg (fun p : ℝ[X] ↦ p.derivative.eval c) hS'
  dsimp only at hD'
  rw [h1] at hD'
  simp only [derivative_sub, derivative_mul, derivative_pow, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hD'
  have hE : 2 * D.eval c * D.derivative.eval c * H.eval c +
      D.eval c ^ 2 * H.derivative.eval c = U.derivative.eval c * Q.eval c +
        U.eval c * Q.derivative.eval c := by
    linear_combination -hD'
  have hH' : H.derivative.eval c = γ * (2 * (c - α)) := by
    simp only [H, derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_C,
      derivative_X, sub_zero, zero_mul, add_zero, zero_add, eval_mul, eval_sub, eval_pow,
      eval_C, eval_X, eval_natCast, eval_one, Nat.reduceSub, pow_one, mul_one]
    ring
  have hr : H.derivative.eval c / (2 * H.eval c) = (c - α) / lastWordLateDistanceSq α β c := by
    rw [hH', hHread]
    field_simp [hγ.ne', hI.ne']
  have h := lastWord_late_jet_log_ratio hD.ne' hH.ne' hU.ne' hQ.ne' hV hE
  change Q.derivative.eval c / (2 * Q.eval c) =
    D.derivative.eval c / D.eval c + H.derivative.eval c / (2 * H.eval c) -
      U.derivative.eval c / (2 * U.eval c) at h
  rw [(lastWordOddQuadratic_jet u v c).1, (lastWordOddQuadratic_jet u v c).2,
    lastWord_late_factor_log hcd hce, hr] at h
  rw [h]
  ring

/-- Multiplying the actual width by the physical frequency adds the
constant one to its normalized logarithmic derivative. -/
theorem lastWord_width_log {V : ℝ[X]} {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hV : 0 < V.eval c) :
    let U : ℝ[X] := C ν * X * V
    U.derivative.eval c / U.eval c = (1 + c * V.derivative.eval c / V.eval c) / c := by
  simp only [derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    eval_add, eval_mul, eval_C, eval_X, eval_one, mul_one]
  field_simp [hν.ne', hc.ne', hV.ne']

end SPR.N7
