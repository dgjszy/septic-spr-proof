import SPR.N7.SinglePoleMidpointAdmissible
import SPR.N7.SinglePoleGeometryWidth

/-!
# Decreasing the contact ratio of a definite midpoint spectrum

An open neighborhood keeps the quadratic positive definite
and the constant width positive. The top width is unchanged,
the late reading decreases, and the same negative price
strictly decreases at the retained test point.
-/

namespace SPR.N7

open Polynomial Set

/-- A definite midpoint with positive constant width at a
feasible ratio cannot be a minimum of the same compact family. -/
theorem MidpointFiber.exists_smaller_of_definite (F : MidpointFiber) (E : SinglePoleMotionExit)
    {z : ℝ} (hz : z ∈ Icc F.xmin F.xmax)
    (hx : E.x = F.x) (hu : E.u = 1 / 2) (hv : E.v = F.v)
    (hg : ∀ t, singlePoleContactFamily F.τ F.v z t = (t - E.l) * (t - E.m))
    (h₂ : 0 < E.H.coeff 2) (hd : E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0)
    (hwidth : 0 < E.U.coeff 0)
    (hn : E.N.eval E.x ≤ F.charge * E.H.eval E.v)
    (htop : F.top * E.H.eval E.v ≤ E.U.coeff 3) :
    ∃ p ∈ F.feasible, p.1 < z := by
  let G := singlePoleContactPair E.l E.m
  let a := G.eval 1
  let b := E.I.coeff 2
  let D := 1 / a - b
  have hL : 0 < 1 - E.l := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < 1 - E.m := sub_pos.mpr (E.m_v.trans E.v_one)
  have ha₀ : a = (1 - E.l) * (1 - E.m) := by
    simp only [a, G, singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C]
  have ha : 0 < a := ha₀ ▸ mul_pos hL hM
  have ha₄ : a < 1 / 4 := by
    rw [ha₀]
    have hL' : 1 - E.l < 1 / 2 := by linarith only [E.u_l, hu]
    have hM' : 1 - E.m < 1 / 2 := by linarith only [E.u_l, hu, E.l_m]
    nlinarith only [mul_lt_mul_of_pos_right hL' hM, hM']
  have hb : b = E.U.coeff 3 :=
    (singlePole_residual_high_coefficients E.H_degree E.I_degree E.U_degree E.spectrum).1
  have hb₀ : 0 ≤ b := hb ▸ E.U_nonneg 3
  have hb₁ : b ≤ 1 := by
    have hs := E.U_at_one
    rw [eval_eq_sum_range' (show E.U.natDegree < 4 by have := E.U_degree; omega)] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add] at hs
    rw [hb]
    linarith only [hs, E.U_nonneg 0, E.U_nonneg 1, E.U_nonneg 2]
  have hbD : b ≤ D := by
    have h₄ := (lt_div_iff₀ ha).mpr (show (4 : ℝ) * a < 1 by linarith only [ha₄])
    unfold D
    linarith only [h₄, hb₁]
  obtain ⟨J, hJ, hs⟩ := singlePole_geometry_shift E.l_m E.m_v E.v_one E.I_degree
    E.U_at_one E.spectrum E.price
  let H (h : ℝ) := E.H + C (2 * h) * J + C (h ^ 2) * E.I
  let U (h : ℝ) := E.U + C (2 * h) * (1 - X) * (C D + C b * X)
  let N (h : ℝ) := E.N + C (a * h) * E.I
  let O := {h : ℝ | 0 < (H h).coeff 2 ∧
    (H h).coeff 1 ^ 2 < 4 * (H h).coeff 2 * (H h).coeff 0 ∧ 0 < (U h).coeff 0}
  have hH (i : ℕ) : Continuous (fun h ↦ (H h).coeff i) := by
    simp only [H, coeff_add, coeff_C_mul]
    fun_prop
  have hU : Continuous (fun h ↦ (U h).coeff 0) := by
    have he (h : ℝ) := (singlePole_geometry_width_coeff (U := E.U) D b h).1
    change ∀ h : ℝ, (U h).coeff 0 = _ at he
    simp only [he]
    fun_prop
  have hO : IsOpen O := (isOpen_lt continuous_const (hH 2)).inter
    ((isOpen_lt ((hH 1).pow 2) ((continuous_const.mul (hH 2)).mul (hH 0))).inter
      (isOpen_lt continuous_const hU))
  have hO₀ : (0 : ℝ) ∈ O := by
    change 0 < (H 0).coeff 2 ∧ (H 0).coeff 1 ^ 2 < 4 * (H 0).coeff 2 * (H 0).coeff 0 ∧
      0 < (U 0).coeff 0
    simpa only [H, U, mul_zero, zero_pow (by decide : 2 ≠ 0), map_zero, zero_mul, add_zero]
      using And.intro h₂ (And.intro hd hwidth)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 hO₀
  have hzu : F.xmin < z := by
    apply lt_of_le_of_ne hz.1
    intro he
    have hf := hg E.u
    rw [← he, F.lower_endpoint, hu] at hf
    have hfe : singlePoleContactFamily F.τ F.v
        ((F.v - 1 / 2) * (1 / 2 - F.τ) / (1 - 1 / 2)) (1 / 2) = 0 := by
      unfold singlePoleContactFamily
      field_simp
      ring
    rw [hfe] at hf
    exact (mul_pos_of_neg_of_neg (by linarith only [E.u_l, hu])
      (by linarith only [E.u_l, hu, E.l_m])).ne' hf.symm
  let δ := min (ε / 2) ((z - F.xmin) / 2)
  let h := -δ
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hh : h < 0 := neg_neg_of_pos hδ
  have hZ : z + h ∈ Icc F.xmin F.xmax := by
    refine ⟨?_, (add_lt_of_neg_right z hh).le.trans hz.2⟩
    have hδz : δ ≤ (z - F.xmin) / 2 := min_le_right _ _
    change F.xmin ≤ z - δ
    linarith only [hzu, hδz]
  have hhO : h ∈ O := hball (show h ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, show h = -δ from rfl, abs_neg, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (by linarith only [hε]))
  obtain ⟨hH₂, hHD, hU₀⟩ := hhO
  obtain ⟨t, htu, htv, htn⟩ := F.contact_interior
  obtain ⟨hl, hlt, htm, hmv, hg'⟩ :=
    singlePoleContactFamily_roots F.τ_half htu htv F.v_one
      (F.lower_endpoint ▸ hZ.1) hZ.2 htn
  let roots := singlePoleContactFamilyRoots F.τ F.v (z + h)
  change (1 / 2 : ℝ) ≤ roots.1 at hl
  change roots.1 < t at hlt
  change t < roots.2 at htm
  change roots.2 < F.v at hmv
  let G' := singlePoleContactPair roots.1 roots.2
  have hG' : G' = G + C h * (1 - X) := by
    apply Polynomial.funext
    intro s
    simp only [G', G, singlePoleContactPair, eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_one]
    rw [← hg' s, ← hg s]
    unfold singlePoleContactFamily
    ring
  have ha' : G'.eval 1 = a := by
    rw [hG']
    simp only [a, eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_X, sub_self, mul_zero, add_zero]
  obtain ⟨hS, hU₁, hP⟩ := hs h
  change (1 - X) ^ 2 * H h + singlePoleReference E.u E.v * U h =
    (G + C h * (1 - X)) ^ 2 * E.I at hS
  change C a * ((G + C h * (1 - X)) * E.I) -
    singlePoleReference E.u E.v * singlePoleAffine (a * b) = (1 - X) * N h at hP
  rw [← hG'] at hS hP
  have hn' : (N h).eval E.x < E.N.eval E.x := by
    unfold N
    simp only [eval_add, eval_mul, eval_C]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hh)
      (E.early_positive.2 E.x E.x_pos))
  have hHv : (H h).eval E.v < E.H.eval E.v := by
    have hg₀ := hg E.v
    have hg₁ := hg' E.v
    change singlePoleContactFamily F.τ F.v (z + h) E.v =
      (E.v - roots.1) * (E.v - roots.2) at hg₁
    rw [← hv] at hg₀ hg₁
    simp only [singlePoleContactFamily, sub_self, zero_mul, zero_add] at hg₀ hg₁
    have go : G.eval E.v = (1 - E.v) * z := by
      simpa only [G, singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C] using hg₀.symm
    have gn : G'.eval E.v = (1 - E.v) * (z + h) := by
      simpa only [G', singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C] using hg₁.symm
    have late {Q A B : ℝ[X]} {q : ℝ} (hQ : Q.eval E.v = (1 - E.v) * q)
        (hSig : (1 - X) ^ 2 * A + singlePoleReference E.u E.v * B = Q ^ 2 * E.I) :
        A.eval E.v = q ^ 2 * E.I.eval E.v := by
      have he := congrArg (eval E.v) hSig
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, hQ,
        singlePoleReference, sub_self, mul_zero, zero_mul, add_zero, mul_pow] at he
      apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr E.v_one.ne.symm))
      linear_combination he
    rw [late gn hS, late go E.spectrum]
    have hxmin : 0 < F.xmin := by
      rw [F.lower_endpoint]
      exact div_pos (mul_pos (sub_pos.mpr (htu.trans htv)) (sub_pos.mpr F.τ_half))
        (by norm_num)
    exact mul_lt_mul_of_pos_right
      ((sq_lt_sq₀ (hxmin.trans_le hZ.1).le (hxmin.trans_le hz.1).le).mpr
        (add_lt_of_neg_right _ hh))
      (E.early_positive.2 _ (E.x_pos.trans (E.x_u.trans (E.u_l.trans (E.l_m.trans E.m_v)))))
  have hD (i : ℕ) (hi : 3 ≤ i) : (U h).coeff i = E.U.coeff i :=
    (singlePole_geometry_width_coeff (U := E.U) D b h).2.2.2 i hi
  have hnU : ∀ i, 0 ≤ (U h).coeff i := singlePole_geometry_width_nonneg E.U_nonneg
    hb₀ hbD hh.le ((singlePole_geometry_width_coeff (U := E.U) D b h).1 ▸ hU₀.le)
  have hU₃ : 0 < (U h).coeff 3 := by rw [hD 3 le_rfl]; exact E.U_top_pos
  have hUD : (U h).natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hD j (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (E.U_degree.trans_lt hj)
  have hHDeg : (H h).natDegree ≤ 2 := natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le E.H_degree ((natDegree_C_mul_le _ _).trans hJ))
    ((natDegree_C_mul_le _ _).trans E.I_degree)
  have hNDeg : (N h).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le E.N_degree ((natDegree_C_mul_le _ _).trans E.I_degree)
  have hHn (t : ℝ) := (motionQuadratic_pos hHDeg hH₂ hHD t).le
  have hul : E.u < roots.1 := by
    rw [hu]
    rcases hl.eq_or_lt with he | he
    · refine (singlePole_contact_boundary_impossible (m := roots.2) (I := E.I)
        (show 0 < roots.1 by linarith only [hl])
        (hlt.trans (htm.trans (hv ▸ hmv))) (hlt.trans (htm.trans (hmv.trans F.v_one)))
        (motionWidth_pos hUD hnU hU₃ (show 0 < roots.1 by linarith only [hl])) hHn ?_).elim
      rw [hu, he] at hS
      exact hS
    · exact he
  let Q : SinglePoleMotionExit :=
    ⟨E.x, E.u, roots.1, roots.2, E.v, E.x_pos, E.x_u, E.u_half, hul, hlt.trans htm, hv ▸ hmv,
      E.v_one, H h, E.I, U h, N h, hHDeg, E.I_degree, hUD, hNDeg, hHn, hnU, hU₃, hU₁, hS,
      by
        change C (G'.eval 1) * (G' * E.I) - singlePoleReference E.u E.v *
          singlePoleAffine (G'.eval 1 * b) = (1 - X) * N h
        rw [ha']
        exact hP,
      hn'.trans E.negative, Or.inl hu⟩
  have hq := F.mem_coeffs_of_definite_exit Q hZ hx hu hv hg' hH₂ hHD
    (hn'.le.trans (hn.trans (mul_le_mul_of_nonpos_left hHv.le F.charge_neg.le)))
    (by rw [show Q.U.coeff 3 = (U h).coeff 3 from rfl, hD 3 le_rfl]
        exact (mul_le_mul_of_nonneg_left hHv.le F.top_pos.le).trans htop)
  exact ⟨_, hq, add_lt_of_neg_right z hh⟩

end SPR.N7
