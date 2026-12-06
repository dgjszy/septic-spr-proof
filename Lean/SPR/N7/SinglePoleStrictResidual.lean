import SPR.N7.SinglePoleExitClassification

/-!
# The strictly positive residual at the midpoint

The coefficient discriminant makes the lower residual strictly
positive. This supplies the two positive early amplitudes and
the two corresponding evaluations of the exact price polynomial.
-/

namespace SPR.N7

open Polynomial

/-- A quadratic with positive leading term and negative ordinary
discriminant is strictly positive at every real argument. -/
theorem motionQuadratic_pos {H : ℝ[X]} (hH : H.natDegree ≤ 2)
    (h₂ : 0 < H.coeff 2) (hdisc : H.coeff 1 ^ 2 < 4 * H.coeff 2 * H.coeff 0)
    (t : ℝ) : 0 < H.eval t := by
  rw [motionQuadratic_eval hH]
  apply pos_of_mul_pos_right (a := 4 * H.coeff 2) _ (by positivity)
  nlinarith only [sq_nonneg (2 * H.coeff 2 * t + H.coeff 1), hdisc]

/-- A strict nonzero lower value at a reference pole gives the
same strictly positive value of the quadratic price up to its
positive contact factor. -/
theorem SinglePoleMotionExit.price_pos_at_reference (E : SinglePoleMotionExit)
    {t : ℝ} (ht : t = 0 ∨ t = E.u ∨ t = E.v) (hH : 0 < E.H.eval t) :
    0 < E.N.eval t := by
  let G := singlePoleContactPair E.l E.m
  let T := singlePoleReference E.u E.v
  let a := G.eval 1
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hl := hu.trans E.u_l
  have hm := hl.trans E.l_m
  have hv := hm.trans E.m_v
  have hT : T.eval t = 0 := by
    rcases ht with rfl | rfl | rfl <;> simp [T, singlePoleReference]
  have ht₁ : t < 1 := by
    rcases ht with rfl | rfl | rfl
    · exact hv.trans E.v_one
    · exact huv.trans E.v_one
    · exact E.v_one
  have hG (s : ℝ) : G.eval s = (s - E.l) * (s - E.m) := by
    simp only [G, singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X]
  have hg : 0 < G.eval t := by
    rw [hG]
    rcases ht with rfl | rfl | rfl
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m))
    · exact mul_pos (sub_pos.mpr (E.l_m.trans E.m_v)) (sub_pos.mpr E.m_v)
  have ha : 0 < a := by
    change 0 < G.eval 1
    rw [hG]
    exact mul_pos (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))
      (sub_pos.mpr (E.m_v.trans E.v_one))
  have hS := congrArg (eval t) E.spectrum
  change ((1 - X) ^ 2 * E.H + T * E.U).eval t = (G ^ 2 * E.I).eval t at hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, hT, zero_mul,
    add_zero] at hS
  have hi : 0 < E.I.eval t := by
    have h := mul_pos (sq_pos_of_pos (sub_pos.mpr ht₁)) hH
    rw [hS] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hp := congrArg (eval t) E.price
  change (C a * (G * E.I) - T * singlePoleAffine (a * E.I.coeff 2)).eval t =
    ((1 - X) * E.N).eval t at hp
  simp only [eval_sub, eval_mul, eval_C, eval_one, eval_X, hT, zero_mul, sub_zero] at hp
  have h := mul_pos ha (mul_pos hg hi)
  rw [hp] at h
  exact pos_of_mul_pos_right h (sub_nonneg.mpr ht₁.le)

/-- Forget the terminal endpoint while retaining its normalized
width and exact strict benchmark. -/
noncomputable def SinglePoleMotionExit.toBaseline (E : SinglePoleMotionExit)
    (h₀ : 0 < E.H.eval 0) (hᵤ : 0 < E.H.eval E.u) : SinglePoleBaseline where
  u := E.u
  l := E.l
  m := E.m
  v := E.v
  u_pos := E.x_pos.trans E.x_u
  u_l := E.u_l
  l_m := E.l_m
  m_v := E.m_v
  v_one := E.v_one
  H := E.H
  I := E.I
  U := E.U
  H_degree := E.H_degree
  I_degree := E.I_degree
  U_degree := E.U_degree
  H_nonneg := E.H_nonneg
  I_nonneg := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with h | h
    · subst t
      rw [← coeff_zero_eq_eval_zero]
      exact E.early_positive.1 0
    · exact (E.early_positive.2 t h).le
  U_coeff_nonneg := E.U_nonneg
  U_top_pos := E.U_top_pos
  U_at_one := E.U_at_one
  spectrum := by
    simpa only [singlePoleContactPair, singlePoleReference, mul_assoc] using E.spectrum
  price_zero_pos := by
    have hl := E.x_pos.trans (E.x_u.trans E.u_l)
    have hm := hl.trans E.l_m
    exact mul_pos (div_pos (by norm_num) (mul_pos_of_neg_of_neg
      (sub_neg.mpr hl) (sub_neg.mpr hm))) h₀
  price_first_pos := by
    exact mul_pos (div_pos (sub_pos.mpr
      (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one))))
      (mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m)))) hᵤ
  strict_price := E.strict_price

end SPR.N7
