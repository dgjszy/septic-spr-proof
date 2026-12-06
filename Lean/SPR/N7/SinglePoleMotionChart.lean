import SPR.N7.SinglePoleMotionBoundaries
import SPR.N7.SinglePoleMotionTerminal
import SPR.N7.SinglePolePriceNegative

/-!
# Transporting a negative sample to a single-pole boundary

The original ordinary width and both double contacts are fixed.
The early and late spectra vary affinely in the sum of the two
new reference poles. A negative sample reaches the midpoint
or the boundary of the cone of nonnegative real quadratics.
-/

namespace SPR.N7

open Polynomial Set

/-- The exact spectral and price data at the end of the affine motion. -/
structure SinglePoleMotionExit where
  x : ℝ
  u : ℝ
  l : ℝ
  m : ℝ
  v : ℝ
  x_pos : 0 < x
  x_u : x < u
  u_half : u ≤ 1 / 2
  u_l : u < l
  l_m : l < m
  m_v : m < v
  v_one : v < 1
  H : ℝ[X]
  I : ℝ[X]
  U : ℝ[X]
  N : ℝ[X]
  H_degree : H.natDegree ≤ 2
  I_degree : I.natDegree ≤ 2
  U_degree : U.natDegree ≤ 3
  N_degree : N.natDegree ≤ 2
  H_nonneg : ∀ t, 0 ≤ H.eval t
  U_nonneg : ∀ i, 0 ≤ U.coeff i
  U_top_pos : 0 < U.coeff 3
  U_at_one : U.eval 1 = 1
  spectrum : (1 - X) ^ 2 * H + singlePoleReference u v * U = singlePoleContactPair l m ^ 2 * I
  price : let G := singlePoleContactPair l m
    let a := G.eval 1
    C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N
  negative : N.eval x < 0
  terminal : u = 1 / 2 ∨ ¬ (0 < H.coeff 2 ∧ H.coeff 1 ^ 2 < 4 * H.coeff 2 * H.coeff 0)

/-- Read the three ordinary coefficients of a quadratic residual. -/
theorem motionQuadratic_eval {H : ℝ[X]} (hH : H.natDegree ≤ 2) (t : ℝ) :
    H.eval t = H.coeff 2 * t ^ 2 + H.coeff 1 * t + H.coeff 0 := by
  rw [eval_eq_sum_range' (show H.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]
  ring

/-- A nonnegative ordinary width with positive cubic term is
strictly positive at each positive reference point. -/
theorem motionWidth_pos {U : ℝ[X]} (hU : U.natDegree ≤ 3)
    (hn : ∀ i, 0 ≤ U.coeff i) (ht : 0 < U.coeff 3) {x : ℝ} (hx : 0 < x) : 0 < U.eval x := by
  rw [eval_eq_sum_range' (show U.natDegree < 4 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (hn 0) (mul_nonneg (hn 1) hx.le)) (mul_nonneg (hn 2) (sq_nonneg _)))
    (mul_pos ht (pow_pos hx _))

/-- A strict normalized half-distance baseline reaches a nonnegative
quadratic boundary or a strict midpoint reading with the same width. -/
theorem SinglePoleBaseline.motion_exit (E : SinglePoleBaseline) (hu_half : E.u < 1 / 2) :
    Nonempty SinglePoleMotionExit := by
  let P := E.motionParameters
  let l := E.l
  let m := E.m
  let G := singlePoleContactPair l m
  let A := G.eval 1
  let T := singlePoleReference E.u E.v
  let k := P.productSlope
  let T₁ := P.referenceDirection
  let I₁ := P.earlyDirection
  let W := singlePoleAffine (A * E.I.coeff 2)
  have hS : (1 - X) ^ 2 * E.H + T * E.U = G ^ 2 * E.I := by
    unfold T G singlePoleReference singlePoleContactPair
    simpa only [mul_assoc] using E.spectrum
  obtain ⟨N, hNdeg, hN⟩ := singlePole_price_numerator E.I_degree E.U_at_one hS
  have hlate : 0 ≤ singlePoleRatio l m 1 E.v * E.H.eval E.v :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr E.v_one.le)
      (mul_nonneg (sub_nonneg.mpr (E.l_m.trans E.m_v).le) (sub_nonneg.mpr E.m_v.le)))
      (E.H_nonneg E.v)
  obtain ⟨x, hx, hxN⟩ := singlePole_price_negative_sample E.u_pos E.u_l E.l_m E.m_v E.v_one
    hNdeg hS hN E.price_zero_pos E.price_first_pos hlate E.strict_price
  obtain ⟨H₁, hH₁, hdir⟩ := E.late_direction
  have hI₁ : I₁.natDegree ≤ 1 := by
    change (C (-(1 - k) / P.A ^ 2) + C P.w₃ * (1 - X)).natDegree ≤ 1
    compute_degree
  let y := min l (1 / 2)
  let v (u : ℝ) := P.late (min u l)
  let δ (u : ℝ) := u + v u - (E.u + E.v)
  let H (u : ℝ) := E.H + C (δ u) * H₁
  let I (u : ℝ) := E.I + C (δ u) * I₁
  let price (u : ℝ) := A * (G.eval x * (I u).eval x) -
    (singlePoleReference u (v u)).eval x * W.eval x
  have hv (u : ℝ) (hu : u ≤ l) : v u = P.late u := by unfold v; rw [min_eq_left hu]
  have hv₀ : v E.u = E.v := by
    rw [hv _ E.u_l.le]
    unfold SinglePoleMotionParameters.late
    have hbal := E.motion_balance
    have hp := P.late_denominator_pos (E.u_l.trans E.l_m).le
    apply (div_eq_iff hp.ne').mpr
    change P.balance E.u E.v = 0 at hbal
    unfold SinglePoleMotionParameters.balance at hbal ⊢
    linarith only [hbal]
  have hT (u : ℝ) (hu : u ≤ l) :
      singlePoleReference u (v u) = T + C (δ u) * T₁ := by
    have h := P.product_change (P.balance_late hu) E.motion_balance
    rw [← hv _ hu] at h
    change u * v u - E.u * E.v = k * δ u at h
    have hP := congrArg (C : ℝ →+* ℝ[X]) h
    simp only [map_sub, map_mul] at hP
    unfold singlePoleReference T T₁ SinglePoleMotionParameters.referenceDirection
    change X * (X - C u) * (X - C (v u)) =
      X * (X - C E.u) * (X - C E.v) + C (δ u) * (X * (C k - X))
    have hs : C (δ u) = C u + C (v u) - (C E.u + C E.v) := by
      unfold δ
      simp only [map_add, map_sub]
    linear_combination X * hP + X ^ 2 * hs
  have hSpectrum {u : ℝ} (hu : u ≤ l) :
      (1 - X) ^ 2 * H u + singlePoleReference u (v u) * E.U = G ^ 2 * I u := by
    rw [hT u hu]
    unfold H I
    change (1 - X) ^ 2 * H₁ + T₁ * E.U = G ^ 2 * I₁ at hdir
    linear_combination hS + C (δ u) * hdir
  have hId (u : ℝ) : (I u).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le E.I_degree
      ((natDegree_C_mul_le _ _).trans (hI₁.trans (by decide)))
  have hHd (u : ℝ) : (H u).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le E.H_degree ((natDegree_C_mul_le _ _).trans hH₁)
  have hIc (u : ℝ) : (I u).coeff 2 = E.I.coeff 2 := by
    unfold I
    have h₂ : I₁.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (hI₁.trans_lt (by decide))
    simp only [coeff_add, coeff_C_mul, h₂, mul_zero, add_zero]
  have hδ₀ : δ E.u = 0 := by unfold δ; rw [hv₀, sub_self]
  have hδc : Continuous δ := by
    let q (u : ℝ) := min u l
    have hq : Continuous q := continuous_id.min continuous_const
    have hA : Continuous (fun u : ℝ ↦ P.balance (q u) 0) := by
      unfold SinglePoleMotionParameters.balance
      fun_prop
    have hB : Continuous (fun u : ℝ ↦ P.D * (1 - q u) - P.C) := by fun_prop
    have hB' (u : ℝ) : P.D * (1 - q u) - P.C ≠ 0 :=
      (P.late_denominator_pos ((min_le_right _ _).trans E.l_m.le)).ne'
    have hc : Continuous v := hA.div hB hB'
    unfold δ
    fun_prop
  have hHc (i : ℕ) : Continuous (fun u : ℝ ↦ (H u).coeff i) := by
    simp only [H, coeff_add, coeff_C_mul]
    exact continuous_const.add (hδc.mul continuous_const)
  have hpriceEval : (1 - x) * N.eval x = price E.u := by
    have he := congrArg (eval x) hN
    change (C A * (G * E.I) - T * W).eval x = ((1 - X) * N).eval x at he
    simp only [eval_sub, eval_mul, eval_C, eval_one, eval_X] at he
    unfold price I
    rw [hv₀, hδ₀, map_zero, zero_mul, add_zero]
    exact he.symm
  have hx₁ : x < 1 := hx.2.trans (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one)))
  have hpaid : price E.u < 0 := by
    rw [← hpriceEval]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hx₁) hxN
  let s := A * (G.eval x * I₁.eval x) - T₁.eval x * W.eval x
  have hpriceAffine (u : ℝ) (hu : u ∈ Icc x y) :
      price u = price E.u + δ u * s := by
    have hul : u ≤ l := hu.2.trans (min_le_left _ _)
    unfold price I s
    rw [hT u hul, hv₀, hδ₀, map_zero, zero_mul, add_zero]
    simp only [eval_add, eval_mul, eval_C]
    ring
  have hδmono : MonotoneOn δ (Icc x y) := by
    intro u hu w hw huw
    rcases huw.eq_or_lt with rfl | hlt
    · rfl
    have hwl : w ≤ l := hw.2.trans (min_le_left _ _)
    have hul : u ≤ l := huw.trans hwl
    unfold δ
    rw [hv _ hwl, hv _ hul]
    exact sub_le_sub_right (P.poleSum_strictMono hlt hwl).le _
  have hm : MonotoneOn price (Icc x y) ∨ AntitoneOn price (Icc x y) := by
    rcases le_total 0 s with hs | hs
    · left
      intro u hu w hw huw
      rw [hpriceAffine u hu, hpriceAffine w hw]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (hδmono hu hw huw) hs) _
    · right
      intro u hu w hw huw
      rw [hpriceAffine u hu, hpriceAffine w hw]
      exact add_le_add_right (mul_le_mul_of_nonpos_right (hδmono hu hw huw) hs) _
  have hmem : E.u ∈ Icc x y := ⟨hx.2.le, le_min E.u_l.le hu_half.le⟩
  have hQ₀ (t : ℝ) : 0 ≤ (H E.u).coeff 2 * t ^ 2 + (H E.u).coeff 1 * t + (H E.u).coeff 0 := by
    rw [← motionQuadratic_eval (hHd _)]
    unfold H
    rw [hδ₀, map_zero, zero_mul, add_zero]
    exact E.H_nonneg t
  obtain ⟨u, hu, hHn, hpu, hterm⟩ := singlePole_terminal_of_monotone_price
    (hHc 2) (hHc 1) (hHc 0) hm hmem hQ₀ hpaid
  have hul : u ≤ l := hu.2.trans (min_le_left _ _)
  have hhalf : u ≤ 1 / 2 := hu.2.trans (min_le_right _ _)
  have hS' := hSpectrum hul
  have hH' (t : ℝ) : 0 ≤ (H u).eval t := by
    rw [motionQuadratic_eval (hHd u)]
    exact hHn t
  have hvl : m < v u ∧ v u < 1 := by rw [hv _ hul]; exact P.late_mem hul
  have hA : 0 < A := by
    unfold A G singlePoleContactPair
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))
      (sub_pos.mpr (E.m_v.trans E.v_one))
  have hU : 0 < E.U.eval l := motionWidth_pos E.U_degree E.U_coeff_nonneg E.U_top_pos
    (E.u_pos.trans E.u_l)
  have hulu : u < l := by
    rcases hul.eq_or_lt with hl | hlt
    · subst u
      exact (singlePole_contact_boundary_impossible (E.u_pos.trans E.u_l)
        (E.l_m.trans hvl.1) (E.l_m.trans (E.m_v.trans E.v_one)) hU hH' hS').elim
    · exact hlt
  obtain ⟨N', hN'd, hN'⟩ := singlePole_price_numerator (hId u) E.U_at_one hS'
  have hprice' : (1 - x) * N'.eval x = price u := by
    have he := hN'
    change C A * (G * I u) - singlePoleReference u (v u) *
      singlePoleAffine (A * (I u).coeff 2) = (1 - X) * N' at he
    rw [hIc] at he
    have hh := congrArg (eval x) he
    simpa only [price, W, eval_sub, eval_mul, eval_C, eval_one, eval_X] using hh.symm
  have hneg : N'.eval x < 0 := by
    rw [← hprice'] at hpu
    exact neg_of_mul_neg_right hpu (sub_nonneg.mpr hx₁.le)
  have hxu : x < u := by
    rcases hu.1.eq_or_lt with hux | hlt
    · subst u
      exact (hneg.not_ge (singlePole_price_at_first_nonneg hulu E.l_m hx₁ hA (hH' x) hS' hN')).elim
    · exact hlt
  have hterm' : u = 1 / 2 ∨
      ¬ (0 < (H u).coeff 2 ∧ (H u).coeff 1 ^ 2 < 4 * (H u).coeff 2 * (H u).coeff 0) := by
    rcases hterm with he | he | he
    · exact (hxu.ne he.symm).elim
    · left
      have h := min_choice l (1 / 2 : ℝ)
      change u = min l (1 / 2) at he
      rcases h with hh | hh
      · exact (hulu.ne (he.trans hh)).elim
      · exact he.trans hh
    · exact Or.inr he
  exact ⟨⟨x, u, l, m, v u, hx.1, hxu, hhalf, hulu, E.l_m, hvl.1, hvl.2, H u, I u,
    E.U, N', hHd u, hId u, E.U_degree, hN'd, hH', E.U_coeff_nonneg, E.U_top_pos, E.U_at_one,
    hS', hN', hneg, hterm'⟩⟩

end SPR.N7
