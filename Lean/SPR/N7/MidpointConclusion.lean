import SPR.N7.EndpointCertificate.MidpointSignCover
import SPR.N7.SinglePoleStrictResidual
import SPR.N7.MidpointScaledSigns
import SPR.N7.SinglePoleWidthFaceReduction

/-!
# Turning a verified closed-square certificate into midpoint exclusion

The width is the actual normalized pure cubic from the midpoint
transport. Strict definiteness and the same finite test point
give all three strict signs excluded by the fixed closed-square
certificate.
-/

namespace SPR.N7

open Polynomial SPR.N7.EndpointCertificate

/-- The checked fixed sign certificate excludes the pure cubic
midpoint with a positive definite lower residual. -/
theorem SinglePoleMotionExit.pure_midpoint_impossible (E : SinglePoleMotionExit)
    (hu : E.u = 1 / 2) (hU : E.U = X ^ 3) (h₂ : 0 < E.H.coeff 2)
    (hdisc : E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0) : False := by
  have hhp (t : ℝ) := motionQuadratic_pos E.H_degree h₂ hdisc t
  let B := E.toBaseline (hhp 0) (hhp E.u)
  have hp := B.pure_midpoint_signs hu hU hdisc E.N_degree E.x_pos E.x_u
    (E.price_pos_at_reference (Or.inl rfl) (hhp 0))
    (E.price_pos_at_reference (Or.inr (Or.inl rfl)) (hhp E.u)) E.negative E.price
  let L := 1 - E.l
  let M := 1 - E.m
  have hM : 0 < M := sub_pos.mpr (E.m_v.trans E.v_one)
  have hML : M < L := sub_lt_sub_left E.l_m 1
  have hL : L < 1 / 2 := by unfold L; linarith only [E.u_l, hu]
  have hLm : L < 1 := sub_lt_self _ (E.x_pos.trans (E.x_u.trans E.u_l))
  have hMm : M < 1 := hML.trans hLm
  have hL₀ := hM.trans hML
  change 0 < (midpointScaledReadings L M).1 ∧
    0 < (midpointScaledReadings L M).2.1 ∧ 0 < (midpointScaledReadings L M).2.2 at hp
  rw [midpointSigns_factor] at hp
  exact midpointSigns_impossible hM hML hL
    ⟨pos_of_mul_pos_right hp.1 (by positivity),
      pos_of_mul_pos_right hp.2.1 (by positivity),
      pos_of_mul_pos_right hp.2.2 (by positivity)⟩

/-- The strict half-distance chart forces a real square on an ordinary width face. -/
theorem SinglePoleBaseline.real_square_width_face (E : SinglePoleBaseline)
    (hu : E.u < 1 / 2) :
    ∃ (Q : SinglePoleMotionExit) (x : ℝ), x ∈ Set.Ioo 0 1 ∧
      (∀ j, 0 ≤ (Q.squareWidth x).coeff j) ∧ 0 < (Q.squareWidth x).coeff 3 ∧
      ((Q.squareWidth x).coeff 0 = 0 ∨ (Q.squareWidth x).coeff 2 = 0) ∧
      singlePolePricePass Q.u Q.l Q.m Q.v (Q.squareLower x) := by
  rcases E.pure_midpoint_or_width_face hu with ⟨Q, ht, hU, h₂, hdisc⟩ | hface
  · exact (Q.pure_midpoint_impossible ht hU h₂ hdisc).elim
  · exact hface

end SPR.N7
