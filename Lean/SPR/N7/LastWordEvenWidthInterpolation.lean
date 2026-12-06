import SPR.N7.LastWordEvenDistanceInterpolation

/-!
# The true width quotient at both late lower contacts

The same distance interpolant and the ordinary square difference
give one polynomial identity for the physical even width. The
identity reads its two late values and its first late derivative.
-/

namespace SPR.N7

open Polynomial

/-- The genuine square spectrum differences yield the exact
polynomial identity for the even width quotient. -/
theorem lastWordEven_width_residual_identity {P D B J Q W G : ℝ[X]} {γ ρ : ℝ}
    (hρ : ρ ≠ 0) (hP : P = D * J + B * Q)
    (hSpec : C γ * P ^ 2 - D ^ 2 * G = C ρ * B * W) :
    let r := γ / ρ
    B * (W - C r * P * Q) = D * (C r * P * J - C ρ⁻¹ * D * G) := by
  let r := γ / ρ
  have hScaled := congrArg (fun A : ℝ[X] ↦ C ρ⁻¹ * A) hSpec
  dsimp only at hScaled
  have hrr : C ρ⁻¹ * C γ = C r := by unfold r; rw [← C_mul, mul_comm, div_eq_mul_inv]
  have hρr : C ρ⁻¹ * C ρ = (1 : ℝ[X]) := by rw [← C_mul, inv_mul_cancel₀ hρ, C_1]
  rw [mul_sub, ← mul_assoc (C ρ⁻¹) (C γ),
    ← mul_assoc (C ρ⁻¹) (C ρ * B), ← mul_assoc (C ρ⁻¹) (C ρ),
    hrr, hρr, one_mul] at hScaled
  change B * (W - C r * P * Q) = _
  linear_combination C r * P * hP - hScaled

/-- The exact algebraic quotient slope at one point of the same late interval. -/
noncomputable def lastWordEvenRatioSlope (W P : ℝ[X]) (t : ℝ) : ℝ :=
  W.derivative.eval t / P.eval t - W.eval t * P.derivative.eval t / (P.eval t) ^ 2

/-- Both true late values and the same first-jet formula follow
from the actual affine quotient and the quadratic distance interpolant. -/
theorem lastWordEven_width_late_values {P B J Q W G : ℝ[X]} {r ρ d e : ℝ}
    (hQd : Q.natDegree ≤ 1)
    (hPd : P.eval d ≠ 0) (hPe : P.eval e ≠ 0)
    (hBd : B.eval d ≠ 0) (hBe : B.eval e ≠ 0)
    (hW :
      let D := (X - C d) * (X - C e)
      B * (W - C r * P * Q) = D * (C r * P * J - C ρ⁻¹ * D * G)) :
    W.eval d / P.eval d = r * Q.eval d ∧
      W.eval e / P.eval e = r * Q.eval e ∧
      (W.eval e / P.eval e - W.eval d / P.eval d) =
        (e - d) * (r * Q.coeff 1) ∧
      lastWordEvenRatioSlope W P d =
        r * Q.coeff 1 + (d - e) * (r * J.eval d / B.eval d) := by
  let D : ℝ[X] := (X - C d) * (X - C e)
  let H := C r * P * J - C ρ⁻¹ * D * G
  have hW' : B * (W - C r * P * Q) = D * H := hW
  have hDd : D.eval d = 0 := by simp [D]
  have hDe : D.eval e = 0 := by simp [D]
  have hD' : D.derivative.eval d = d - e := by
    simp [D, derivative_sub, derivative_mul]
  have hVal {t : ℝ} (hBt : B.eval t ≠ 0) (hDt : D.eval t = 0) :
      W.eval t = r * P.eval t * Q.eval t := by
    have he := congrArg (eval t) hW'
    simp only [eval_mul, eval_sub, eval_C, hDt, zero_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hBt)
  have hVd := hVal hBd hDd
  have hVe := hVal hBe hDe
  have hV {t : ℝ} (hPt : P.eval t ≠ 0) (hV' : W.eval t = r * P.eval t * Q.eval t) :
      W.eval t / P.eval t = r * Q.eval t := by
    rw [hV']
    field_simp [hPt]
  have h₁ := hV hPd hVd
  have h₂ := hV hPe hVe
  have hQform := eq_X_add_C_of_natDegree_le_one hQd
  have hQvalue (t : ℝ) : Q.eval t = Q.coeff 1 * t + Q.coeff 0 := by
    conv_lhs => rw [hQform]
    simp
  have hQ' : Q.derivative.eval d = Q.coeff 1 := by
    conv_lhs => rw [hQform]
    simp
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [h₁, h₂, hQvalue e, hQvalue d]
    ring
  have hHd : H.eval d = r * P.eval d * J.eval d := by
    simp only [H, eval_sub, eval_mul, eval_C, hDd, mul_zero, zero_mul, sub_zero]
  have he := congrArg (fun A : ℝ[X] ↦ A.derivative.eval d) hW'
  dsimp only at he
  simp only [derivative_mul, derivative_sub, derivative_C, zero_mul, zero_add, eval_mul,
    eval_sub, eval_C, eval_add, hDd, hD', hQ', hHd] at he
  have hjet :
      B.eval d * (W.derivative.eval d - r * P.derivative.eval d * Q.eval d -
        r * P.eval d * Q.coeff 1) = (d - e) * (r * P.eval d * J.eval d) := by
    rw [hVd, sub_self, mul_zero, zero_add, add_zero] at he
    linear_combination he
  unfold lastWordEvenRatioSlope
  rw [hVd]
  field_simp [hPd, hBd]
  linear_combination hjet

end SPR.N7
