import SPR.N7.SinglePoleWidthInterpolation

/-!
# Width interpolation when the exterior contact moves

At a fixed inverse exterior coordinate, the same three
reference nodes determine both residuals. Cancelling their
actual differences gives one exact cubic width. This
calculation only uses the contact readings and factorizations.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The width from the two exact three-pole residuals, when
each contact difference already has its two given real factors. -/
theorem squareExterior_width_interpolation {p : Fin 3 → ℝ} {G S H I : ℝ[X]}
    {κ q θ : Fin 3 → ℝ} (hp : Function.Injective p) (hH : H.natDegree ≤ 2)
    (hI : I.natDegree ≤ 2) (hκ : ∀ i, κ i ≠ 0)
    (hvalue : ∀ i, I.eval (p i) = H.eval (p i) / (κ i) ^ 2)
    (hfactor : ∀ i, C (1 / κ i) * G - S =
      (X - C (p i)) * C (q i) * (X - C (θ i))) :
    let W := ∑ i, C (H.eval (p i) / (nodeOmit p i).eval (p i)) *
      C (q i) * (X - C (θ i)) * (C (1 / κ i) * G + S)
    G ^ 2 * I - S ^ 2 * H = nodeProduct p * W := by
  classical
  let B (i : Fin 3) := nodeOmit p i
  let u (i : Fin 3) := H.eval (p i) / (B i).eval (p i)
  let A (i : Fin 3) := C (1 / κ i) * G + S
  let V (i : Fin 3) := C (u i) * C (q i) * (X - C (θ i)) * A i
  have hB (i : Fin 3) : (B i).eval (p i) ≠ 0 := nodeOmit_eval_ne_zero hp i
  have hHr : H = ∑ i, C (u i) * B i := threePole_interpolation hp hH
  have hIr : I = ∑ i, C (u i / (κ i) ^ 2) * B i := by
    conv_lhs => rw [threePole_interpolation hp hI]
    apply Finset.sum_congr rfl
    intro i _
    rw [hvalue]
    have he : H.eval (p i) / (κ i) ^ 2 / (B i).eval (p i) = u i / (κ i) ^ 2 := by
      unfold u
      field_simp [hκ i, hB i]
    rw [he]
  have hterm (i : Fin 3) :
      (G ^ 2 * C (u i / (κ i) ^ 2) - S ^ 2 * C (u i)) * B i = nodeProduct p * V i := by
    have hc : C (u i / (κ i) ^ 2) = C (u i) * C (1 / κ i) ^ 2 := by
      rw [← map_pow, ← map_mul, one_div_pow, div_eq_mul_inv, one_div]
    have hstep : G ^ 2 * C (u i / (κ i) ^ 2) - S ^ 2 * C (u i) =
        C (u i) * ((C (1 / κ i) * G - S) * A i) := by
      rw [hc]
      unfold A
      ring
    rw [hstep, hfactor]
    calc
      _ = ((X - C (p i)) * B i) * V i := by unfold V; ring
      _ = _ := by rw [show (X - C (p i)) * B i = nodeProduct p from nodeOmit_factor p i]
  change G ^ 2 * I - S ^ 2 * H = nodeProduct p * ∑ i, V i
  rw [hIr, hHr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_assoc, sub_mul] using hterm i

/-- The ordinary linear coefficient of one signed term has
strictly positive unsigned cost under the actual contact signs. -/
theorem squareExterior_linear_basis_pos {q θ : ℝ} {P : ℝ[X]}
    (hq : 0 < q) (hθ : 0 < θ)
    (h₀ : 0 < P.coeff 0) (h₁ : P.coeff 1 < 0) :
    0 < (C q * (X - C θ) * P).coeff 1 := by
  rw [mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  exact mul_pos hq (sub_pos.mpr ((mul_neg_of_pos_of_neg hθ h₁).trans h₀))

end SPR.N7
