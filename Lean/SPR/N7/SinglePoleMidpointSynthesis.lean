import SPR.N7.SinglePoleMidpointStart
import SPR.N7.SinglePoleMidpointDecline
import SPR.N7.SinglePoleMidpointEndpointReadings
import SPR.N7.SinglePoleMidpointWidthFeasible

/-!
# The midpoint reduces to a pure cubic or the real-square branch

Minimize the contact ratio on the same compact coefficient
family. Move the ordinary width toward the two endpoint powers.
At a definite terminal point the width has reached those powers,
and the same minimality forces its constant coefficient to vanish.
-/

namespace SPR.N7

open Polynomial Finset Set

/-- The exact compact late coefficients are the coefficients of
any degree-at-most-two polynomial with the same evaluations. -/
theorem MidpointMotionContext.late_coeffs_of_eval (P : MidpointMotionContext)
    {H : ℝ[X]} (hH : H.natDegree ≤ 2) {z : ℝ} {w : Fin 4 → ℝ}
    (hEval : ∀ t, P.lateRead z w t = H.eval t) :
    P.lateCoefficients z w = (H.coeff 0, H.coeff 1, H.coeff 2) := by
  let c := P.lateCoefficients z w
  have he (t : ℝ) : c.1 + c.2.1 * t + c.2.2 * t ^ 2 =
      H.coeff 2 * t ^ 2 + H.coeff 1 * t + H.coeff 0 := by
    rw [← motionQuadratic_eval hH]
    exact hEval t
  have h₀ := he 0
  have h₁ := he 1
  have hneg := he (-1)
  norm_num at h₀ h₁ hneg
  exact Prod.ext h₀ (Prod.ext (by linarith only [h₀, h₁, hneg]) (by linarith only [h₀, h₁, hneg]))

/-- A strict midpoint spectrum yields either the pure cubic
width with a definite residual or an actual early real square. -/
theorem MidpointFiber.pure_or_square (F : MidpointFiber) (hne : F.feasible.Nonempty) :
    (∃ E : SinglePoleMotionExit, E.u = 1 / 2 ∧ E.U = X ^ 3 ∧
      0 < E.H.coeff 2 ∧ E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0) ∨
    (∃ (E : SinglePoleMotionExit) (r : ℝ), r ∈ Ioo 0 E.u ∧
      0 < E.H.coeff 2 ∧ ∀ t, E.H.eval t = E.H.coeff 2 * (t - r) ^ 2) := by
  obtain ⟨⟨z, w⟩, hw, hmin⟩ := F.toMidpointMotionContext.exists_minimum hne
  have hz : z ∈ Icc F.xmin F.xmax := hw.1.1.1.1.1
  have hwS : w ∈ stdSimplex ℝ (Fin 4) := hw.1.1.1.1.2
  have hc : F.compatibility z w = 0 := hw.1.1.1.2
  have hwT : F.testRead z w ≤ F.charge * F.lateRead z w F.v := hw.1.2
  have hwU : F.top * F.lateRead z w F.v ≤ w 3 := hw.2
  obtain ⟨E, heX, heU, heV, heW, hg, _, _, _, _⟩ := F.to_exit z w hw
  have hl : 1 / 2 < E.l := heU ▸ E.u_l
  have h₃ : 0 < w 3 := by
    have h : E.U.coeff 3 = w 3 := heW.symm ▸ midpointWidthPolynomial_coeff w (3 : Fin 4)
    rw [← h]
    exact E.U_top_pos
  obtain ⟨W, hW, hW₁, hW₂, hWC, s, hs, hW₃, hlv, hprice⟩ :=
    F.toMidpointMotionContext.endpoint_readings hl E.l_m (heV ▸ E.m_v) F.v_one
      F.x_pos F.x_half hg hwS hc h₃
  have hWT : F.testRead z W ≤ F.charge * F.lateRead z W F.v := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    rw [mul_left_comm s F.charge, hlv]
    exact hprice.trans hwT
  have hWU : F.top * F.lateRead z W F.v ≤ W 3 := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    rw [mul_left_comm s F.top, hlv]
    exact hwU.trans hW₃
  obtain ⟨r, _, hr, hsQ⟩ := F.width_path_exit hw hW hWC hWT hWU
  obtain ⟨E', hX, hU, hV, hwidth, hg', _, hN, htop, hEval⟩ :=
    F.to_exit z (midpointWidthBlend w W r) hr
  rcases E'.terminal_cases with ⟨_, h₂, hd⟩ | ⟨r₀, hr₀, h₂, hshape⟩
  · have hr₁ : r = 1 := by
      rcases hsQ with hr | hb
      · exact hr
      · have he := F.toMidpointMotionContext.late_coeffs_of_eval E'.H_degree hEval
        dsimp only at hb
        rw [he] at hb
        exact (hb ⟨h₂, hd⟩).elim
    have hW' : E'.U = midpointWidthPolynomial W := by
      rw [hwidth, hr₁]
      congr 1
      ext j
      simp [midpointWidthBlend]
    have h₀ : E'.U.coeff 0 = 0 := by
      apply le_antisymm _ (E'.U_nonneg 0)
      by_contra! hpos
      obtain ⟨p, hp, hlt⟩ := F.exists_smaller_of_definite E' hz hX hU hV hg' h₂ hd hpos hN htop
      exact hlt.not_ge (hmin p hp)
    have hW₀ : W 0 = 0 := by
      have h : E'.U.coeff 0 = W 0 := hW'.symm ▸ midpointWidthPolynomial_coeff W (0 : Fin 4)
      exact h.symm.trans h₀
    have hW₃' := hW.2
    rw [Fin.sum_univ_four, hW₀, hW₁, hW₂, zero_add, zero_add, zero_add] at hW₃'
    have hPure : E'.U = X ^ 3 := by
      rw [hW']
      simp [midpointWidthPolynomial, hW₀, hW₁, hW₂, hW₃']
    exact Or.inl ⟨E', hU, hPure, h₂, hd⟩
  · exact Or.inr ⟨E', r₀, hr₀, h₂, hshape⟩

end SPR.N7
