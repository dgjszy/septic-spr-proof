import SPR.N7.SinglePoleSquareMassCoordinates
import SPR.N7.SinglePoleStrictResidual

/-!
# The fixed reference poles on the real-square branch

The same three poles, double contacts and surviving contact
are used throughout the square motion. Their contact factors
and their conjugate points stay strictly positive.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The reference poles of a single-pole chart in increasing order. -/
def SinglePoleMotionExit.poles (E : SinglePoleMotionExit) : Fin 3 → ℝ :=
  ![0, E.u, E.v]

/-- The three poles are distinct, including the original zero. -/
theorem SinglePoleMotionExit.poles_strictMono (E : SinglePoleMotionExit) : StrictMono E.poles := by
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [SinglePoleMotionExit.poles] at hij ⊢
  · exact hu
  · exact hu.trans huv
  · exact huv

/-- The root product at the three reference poles is the same
monic cubic used in the exact spectrum. -/
theorem SinglePoleMotionExit.poles_product (E : SinglePoleMotionExit) :
    nodeProduct E.poles = singlePoleReference E.u E.v := by
  rw [nodeProduct, Fin.prod_univ_three]
  simp [singlePoleReference, SinglePoleMotionExit.poles]

/-- Every reference pole remains strictly below the surviving
contact at one. -/
theorem SinglePoleMotionExit.pole_lt_one (E : SinglePoleMotionExit) (i : Fin 3) :
    E.poles i < 1 := by
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  fin_cases i
  · exact hu.trans (huv.trans E.v_one)
  · exact huv.trans E.v_one
  · exact E.v_one

/-- The positive contact product at each reference pole has its
three original strict signs. -/
theorem SinglePoleMotionExit.pole_contact_pos (E : SinglePoleMotionExit) (i : Fin 3) :
    0 < (singlePoleContactPair E.l E.m).eval (E.poles i) := by
  have hl := E.x_pos.trans (E.x_u.trans E.u_l)
  have hm := hl.trans E.l_m
  simp only [singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C]
  fin_cases i
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m))
  · exact mul_pos (sub_pos.mpr (E.l_m.trans E.m_v)) (sub_pos.mpr E.m_v)

/-- The actual ratio order forces all three conjugate nodes
strictly to the right of zero. -/
theorem SinglePoleMotionExit.pole_conjugate_pos (E : SinglePoleMotionExit) (i : Fin 3) :
    0 < singlePoleConjugate E.l E.m (E.poles i) := by
  let a := (1 - E.l) * (1 - E.m)
  have ha : 0 < a := mul_pos (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))
    (sub_pos.mpr (E.m_v.trans E.v_one))
  have hv := E.x_pos.trans (E.x_u.trans (E.u_l.trans (E.l_m.trans E.m_v)))
  have he := singlePole_contact_ratio_difference (l := E.l) (m := E.m) E.v_one.ne
    (zero_ne_one : (0 : ℝ) ≠ 1)
  simp only [sub_zero, div_one] at he
  have hτ : 0 < singlePoleConjugate E.l E.m E.v := by
    have h := sub_pos.mpr E.late_ratio_lt_zero
    rw [he] at h
    exact pos_of_mul_pos_right h hv.le
  have hp : E.poles i ≤ E.v := by
    fin_cases i
    · exact hv.le
    · exact (E.u_l.trans (E.l_m.trans E.m_v)).le
    · exact le_rfl
  have hf : a / (1 - E.poles i) ≤ a / (1 - E.v) :=
    div_le_div_of_nonneg_left ha.le (sub_pos.mpr E.v_one) (sub_le_sub_left hp 1)
  exact hτ.trans_le (sub_le_sub_left hf 1)

end SPR.N7
