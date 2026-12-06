import SPR.N7.SinglePoleMotionSpectrum
import SPR.N7.EndpointCertificate.MidpointSigns

/-!
# Exact data on the pure-cubic midpoint face

The value-and-derivative balance gives the remaining contact
gap on the pure-cubic face. The two distinct early price roots
force its quadratic discriminant and midpoint slope signs.
-/

namespace SPR.N7

open Polynomial

/-- The actual late reference gap on the unit cubic-width midpoint. -/
theorem SinglePoleBaseline.pure_midpoint_gap (E : SinglePoleBaseline)
    (hu : E.u = 1 / 2) (hU : E.U = X ^ 3) :
    let L := 1 - E.l
    let M := 1 - E.m
    let a := L * M
    let S := E.l + E.m
    let b := 2 * (L + M) - 6 * a + 2 * a ^ 3
    let d := a * (1 - (1 + 4 * S) * a ^ 2)
    0 < b ∧ b * (1 - E.v) = d := by
  let P := E.motionParameters
  let L := 1 - E.l
  let M := 1 - E.m
  let a := L * M
  let S := E.l + E.m
  let b := 2 * (L + M) - 6 * a + 2 * a ^ 3
  let d := a * (1 - (1 + 4 * S) * a ^ 2)
  have hL : 0 < L := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < M := sub_pos.mpr (E.m_v.trans E.v_one)
  have hL₂ : L < 1 / 2 := by
    have he := E.u_l
    unfold L
    rw [hu] at he
    linarith only [he]
  have hM₂ : M < 1 / 2 := by
    have he := E.u_l.trans E.l_m
    unfold M
    rw [hu] at he
    linarith only [he]
  have ha : 0 < a := mul_pos hL hM
  have hleft := mul_lt_mul_of_pos_left hM₂ hL
  have hright := mul_lt_mul_of_pos_right hL₂ hM
  have hb : 0 < b := by
    unfold b
    change L * M < L * (1 / 2) at hleft
    change L * M < (1 / 2) * M at hright
    change 0 < 2 * (L + M) - 6 * (L * M) + 2 * a ^ 3
    nlinarith only [hleft, hright, ha, pow_pos ha 3]
  have hw₁ : P.w₁ = 0 := by
    change E.U.coeff 1 = 0
    norm_num [hU, coeff_X_pow]
  have hw₂ : P.w₂ = 0 := by
    change E.U.coeff 2 = 0
    norm_num [hU, coeff_X_pow]
  have hw₃ : P.w₃ = 1 := by
    change E.U.coeff 3 = 1
    norm_num [hU, coeff_X_pow]
  have he : b * (1 - E.v) - d = 2 * a * P.balance E.u E.v := by
    unfold SinglePoleMotionParameters.balance SinglePoleMotionParameters.D
      SinglePoleMotionParameters.B SinglePoleMotionParameters.C
    rw [hw₁, hw₂, hw₃, hu]
    change b * (1 - E.v) - d =
      2 * a * ((2 * (1 / L + 1 / M) - 1 - (0 + 2 * 0 + 3 * 1)) *
        (1 - 1 / 2) * (1 - E.v) + (1 - a ^ 2 * 1) * (1 / 2 + E.v) +
        a ^ 2 * (0 + (2 * S + 2) * 1) - 2)
    unfold b d a
    field_simp [hL.ne', hM.ne']
    ring
  refine ⟨hb, ?_⟩
  rw [E.motion_balance, mul_zero] at he
  exact sub_eq_zero.mp he

/-- A quadratic with a strict early negative reading and positive
endpoint masses has positive discriminant and positive slope
at the midpoint. -/
theorem singlePole_midpoint_price_signs {N : ℝ[X]} {x : ℝ}
    (hN : N.natDegree ≤ 2) (hx : 0 < x) (hx₂ : x < 1 / 2)
    (h₀ : 0 < N.eval 0) (h₂ : 0 < N.eval (1 / 2)) (hn : N.eval x < 0) :
    0 < N.coeff 1 ^ 2 - 4 * N.coeff 0 * N.coeff 2 ∧ 0 < N.coeff 1 + N.coeff 2 := by
  obtain ⟨f, g, q, hf, hg, hq, hfact⟩ := singlePole_price_two_roots hN hx hx₂ h₀ h₂ hn
  have h₀' : N.coeff 0 = q * f * g := by
    rw [hfact, coeff_C_mul]
    simp
    ring
  have h₁' : N.coeff 1 = -(q * (f + g)) := by
    have he : (X - C f) * (X - C g) = X ^ 2 - C (f + g) * X + C (f * g) := by
      rw [map_add, map_mul]
      ring
    rw [hfact, coeff_C_mul, he]
    simp [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow] <;> ring
  have h₂' : N.coeff 2 = q := by
    have h := (monic_X_sub_C f).mul (monic_X_sub_C g)
    have hd : ((X - C f) * (X - C g)).natDegree = 2 := by
      rw [(monic_X_sub_C f).natDegree_mul (monic_X_sub_C g)]
      simp
    rw [hfact, coeff_C_mul, ← hd, coeff_natDegree, h.leadingCoeff, mul_one]
  rw [h₀', h₁', h₂']
  refine ⟨?_, ?_⟩
  · have h := mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos (sub_pos.mpr (hf.2.trans hg.1)))
    nlinarith only [h]
  · have h := mul_pos hq (show 0 < 1 - (f + g) by linarith only [hf.2, hg.2, hx₂])
    linarith only [h]

end SPR.N7
