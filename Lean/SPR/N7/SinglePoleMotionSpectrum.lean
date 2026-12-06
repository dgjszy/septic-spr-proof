import SPR.N7.SinglePoleWidthMoments
import SPR.N7.SinglePoleMotionParameters

/-!
# The exact affine motion of the two residual spectra

The equation at the surviving contact fixes the slope of the
reference polynomial. The polynomial for the first variation
has its highest term canceled and has a double zero at one.
The quotient is the corresponding affine change of the late
quadratic residual.
-/

namespace SPR.N7

open Polynomial

/-- The parameters fixed by a normalized spectrum during the motion. -/
def SinglePoleBaseline.motionParameters (E : SinglePoleBaseline) : SinglePoleMotionParameters where
  l := E.l
  m := E.m
  l_pos := E.u_pos.trans E.u_l
  l_m := E.l_m
  m_one := E.m_v.trans E.v_one
  w₀ := E.U.coeff 0
  w₁ := E.U.coeff 1
  w₂ := E.U.coeff 2
  w₃ := E.U.coeff 3
  w₀_nonneg := E.U_coeff_nonneg 0
  w₁_nonneg := E.U_coeff_nonneg 1
  w₂_nonneg := E.U_coeff_nonneg 2
  w₃_nonneg := E.U_coeff_nonneg 3
  sum_width := by
    have h := E.U_at_one
    rw [eval_eq_sum_range' (show E.U.natDegree < 4 by have := E.U_degree; omega)] at h
    simpa [Finset.sum_range_succ] using h

private theorem motion_derivative_eval_one {W : ℝ[X]} (hw : W.natDegree ≤ 3) :
    W.derivative.eval 1 = W.coeff 1 + 2 * W.coeff 2 + 3 * W.coeff 3 := by
  conv_lhs => rw [W.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp [Finset.sum_range_succ, derivative_add]
  ring

/-- The original spectrum is on the affine line specified by the
exact value and derivative at the surviving contact. -/
theorem SinglePoleBaseline.motion_balance (E : SinglePoleBaseline) :
    E.motionParameters.balance E.u E.v = 0 := by
  let P := E.motionParameters
  let L := 1 - E.l
  let M := 1 - E.m
  let U := 1 - E.u
  let V := 1 - E.v
  let μ := E.U.coeff 1 + 2 * E.U.coeff 2 + 3 * E.U.coeff 3
  let a := L * M
  have hL : 0 < L := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < M := sub_pos.mpr (E.m_v.trans E.v_one)
  have ha : 0 < a := mul_pos hL hM
  have hv := congrArg (eval (1 : ℝ)) E.spectrum
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C,
    sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_mul, mul_one, E.U_at_one] at hv
  change U * V = a ^ 2 * E.I.eval 1 at hv
  have hI : E.I.eval 1 = U * V / a ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ ha.ne')).mpr
    rw [mul_comm, hv]
  have hd := congrArg (fun p : ℝ[X] ↦ p.derivative.eval (1 : ℝ)) E.spectrum
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_one, derivative_X, derivative_C, eval_add, eval_sub, eval_mul, eval_pow,
    eval_zero, eval_one, eval_X, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, zero_add, add_zero, one_mul,
    mul_one, E.U_at_one, pow_one, Nat.cast_ofNat, Nat.reduceSub] at hd
  rw [motion_derivative_eval_one E.U_degree,
    motion_derivative_eval_one (E.I_degree.trans (by decide : 2 ≤ 3))] at hd
  obtain ⟨h₂, h₁⟩ := E.residual_high_coefficients
  rw [h₂, h₁, coeff_eq_zero_of_natDegree_lt (E.I_degree.trans_lt (by decide)), hI] at hd
  change P.balance E.u E.v = 0
  unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.D
    SinglePoleMotionParameters.B SinglePoleMotionParameters.C
  change (2 * (1 / L + 1 / M) - 1 - μ) * U * V +
    (1 - a ^ 2 * E.U.coeff 3) * (E.u + E.v) +
    a ^ 2 * (E.U.coeff 2 + (2 * (E.l + E.m) + 2) * E.U.coeff 3) - 2 = 0
  simp only [sub_zero, one_mul, mul_one] at hd
  change U * V + (V + U) + U * V * μ =
    2 * a * (M + L) * (U * V / a ^ 2) + a ^ 2 *
      (E.U.coeff 2 + (2 * (E.l + E.m) - E.u - E.v) * E.U.coeff 3 +
        2 * E.U.coeff 3 + 3 * 0) at hd
  have hcancel : 2 * a * (M + L) * (U * V / a ^ 2) =
      2 * (1 / L + 1 / M) * U * V := by
    unfold a
    field_simp [hL.ne', hM.ne']
  rw [hcancel] at hd
  unfold U V at hd ⊢
  nlinarith only [hd]

namespace SinglePoleMotionParameters

variable (P : SinglePoleMotionParameters)

/-- The slope of the product as a function of the sum of the poles. -/
noncomputable def productSlope : ℝ := 1 - P.C / P.D

/-- The fixed first variation of the cubic reference. -/
noncomputable def referenceDirection : ℝ[X] := X * (Polynomial.C P.productSlope - X)

/-- The fixed first variation of the early residual. -/
noncomputable def earlyDirection : ℝ[X] :=
  Polynomial.C (-(1 - P.productSlope) / P.A ^ 2) + Polynomial.C P.w₃ * (1 - X)

/-- The contact gaps are positive and the affine line has positive
coefficient of the product of the reference poles. -/
theorem scales_pos : 0 < P.A ∧ 0 < P.D := by
  have h := P.late_denominator_pos (le_refl P.m)
  have hA : 0 < P.A := mul_pos (sub_pos.mpr (P.l_m.trans P.m_one)) (sub_pos.mpr P.m_one)
  suffices hD : 0 < P.D by exact ⟨hA, hD⟩
  have hA₁ : P.A < 1 := by
    unfold A
    have hM := sub_pos.mpr P.m_one
    calc
      _ < 1 * (1 - P.m) := mul_lt_mul_of_pos_right (sub_lt_self _ P.l_pos) hM
      _ < 1 := by rw [one_mul]; exact sub_lt_self _ (P.l_pos.trans P.l_m)
  have hc : 0 < P.C := by
    unfold C
    have hw := show P.w₃ ≤ 1 by
      linarith only [P.sum_width, P.w₀_nonneg, P.w₁_nonneg, P.w₂_nonneg]
    have ht := mul_le_mul_of_nonneg_left hw (sq_nonneg P.A)
    have hsq := (sq_lt_sq₀ hA.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hA₁
    nlinarith only [ht, hsq]
  exact pos_of_mul_pos_left (by linarith only [h, hc] : 0 < P.D * (1 - P.m))
    (sub_pos.mpr P.m_one).le

/-- The product changes affinely with the sum of any two pairs on
the same balance line. -/
theorem product_change {u v u₀ v₀ : ℝ} (h : P.balance u v = 0)
    (h₀ : P.balance u₀ v₀ = 0) :
    u * v - u₀ * v₀ = P.productSlope * (u + v - (u₀ + v₀)) := by
  have hD := P.scales_pos.2
  unfold productSlope
  field_simp [hD.ne']
  unfold balance at h h₀
  linear_combination h - h₀

/-- The same width yields a strict increase of the sum as the first
reference pole increases on the allowed interval. -/
theorem poleSum_strictMono {u w : ℝ} (huw : u < w) (hw : w ≤ P.l) :
    u + P.late u < w + P.late w := by
  have hu := huw.le.trans hw
  let v := P.late u
  let z := P.late w
  let k := P.productSlope
  have h := P.product_change (P.balance_late hw) (P.balance_late hu)
  change w * z - u * v = k * (w + z - (u + v)) at h
  have hshift : (k - u) * (w + z - (u + v)) = (z - u) * (w - u) := by
    linear_combination -h
  have hD := P.scales_pos.2
  have hk : u < k := by
    have h₀ := P.late_denominator_pos (hu.trans P.l_m.le)
    unfold k productSlope
    apply lt_sub_iff_add_lt.mpr
    have he := (div_lt_iff₀ hD).mpr (show P.C < (1 - u) * P.D by
      nlinarith only [h₀])
    linarith only [he]
  have hz : u < z := (hu.trans_lt P.l_m).trans (P.late_mem hw).1
  have hpos := mul_pos (sub_pos.mpr hz) (sub_pos.mpr huw)
  rw [← hshift] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sub_nonneg.mpr hk.le))

end SinglePoleMotionParameters

end SPR.N7
