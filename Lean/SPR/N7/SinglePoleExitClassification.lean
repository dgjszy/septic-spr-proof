import SPR.N7.SinglePoleQuadraticExit
import SPR.N7.SinglePoleRatioOrder

/-!
# The two actual types of the single-pole terminal chart

The lower residual chord orders the first and last ratios.
The resulting geometry makes the early residual coefficientwise
nonnegative. The second chord then leaves a strict midpoint
quadratic or a real double root in the first positive gap.
-/

namespace SPR.N7

open Polynomial

/-- At a strict transported reading the large contact ratio is
already strictly below the zero-contact ratio. -/
theorem SinglePoleMotionExit.late_ratio_lt_zero (E : SinglePoleMotionExit) :
    singlePoleContactRatio E.l E.m E.v < singlePoleContactRatio E.l E.m 0 := by
  let R := singlePoleRatio E.l E.m 1
  let K := singlePoleContactRatio E.l E.m
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hl := hu.trans E.u_l
  have hm := hl.trans E.l_m
  have hv := hm.trans E.m_v
  have hr₀ : 0 < R 0 := div_pos (by norm_num)
    (mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm))
  have hr₁ : 0 < R E.u := div_pos (sub_pos.mpr (huv.trans E.v_one))
    (mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m)))
  have hr₂ : 0 < R E.v := div_pos (sub_pos.mpr E.v_one)
    (mul_pos (sub_pos.mpr (E.l_m.trans E.m_v)) (sub_pos.mpr E.m_v))
  have hfirst : R 0 < R E.u := by
    have hf (t : ℝ) : R t = ((1 - t) / (E.l - t)) * (1 / (E.m - t)) := by
      unfold R singlePoleRatio
      rw [div_mul_div_comm]
      congr 1 <;> ring
    have h₁ : 1 / E.l < (1 - E.u) / (E.l - E.u) := by
      apply (div_lt_div_iff₀ hl (sub_pos.mpr E.u_l)).mpr
      nlinarith only [mul_pos hu (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))]
    have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr (E.u_l.trans E.l_m))
      (sub_lt_self E.m hu)
    rw [hf 0, hf E.u]
    simp only [sub_zero]
    exact (mul_lt_mul_of_pos_right h₁ (one_div_pos.mpr hm)).trans
      (mul_lt_mul_of_pos_left h₂ (div_pos (sub_pos.mpr (huv.trans E.v_one)) (sub_pos.mpr E.u_l)))
  have hlarge : R 0 < R E.v := by
    by_contra! h
    have hP := E.strict_price
    change (E.v - E.u) * Real.sqrt (R 0 * E.H.eval 0) +
      E.v * Real.sqrt (R E.u * E.H.eval E.u) < E.u * Real.sqrt (R E.v * E.H.eval E.v) at hP
    rw [Real.sqrt_mul hr₀.le, Real.sqrt_mul hr₁.le, Real.sqrt_mul hr₂.le] at hP
    have hc := singlePole_eval_quadratic_chord E.H_degree (fun t _ ↦ E.H_nonneg t) hu huv
    have hp := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg (R E.v))
    have h0 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h)
      (mul_nonneg (sub_nonneg.mpr huv.le) (Real.sqrt_nonneg (E.H.eval 0)))
    have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h.trans hfirst.le))
      (mul_nonneg hv.le (Real.sqrt_nonneg (E.H.eval E.u)))
    nlinarith only [hP, hp, h0, h1]
  have hrec (t : ℝ) : K t = 1 / R t := by
    unfold K R singlePoleContactRatio singlePoleRatio
    rw [one_div, inv_div]
  change K E.v < K 0
  rw [hrec E.v, hrec 0]
  exact one_div_lt_one_div_of_lt hr₀ hlarge

/-- The early residual has nonnegative ordinary coefficients and
is positive at every positive argument of the terminal chart. -/
theorem SinglePoleMotionExit.early_positive (E : SinglePoleMotionExit) :
    (∀ i, 0 ≤ E.I.coeff i) ∧ (∀ t : ℝ, 0 < t → 0 < E.I.eval t) := by
  let u := E.u
  let l := E.l
  let m := E.m
  let v := E.v
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hl : 0 < l := hu.trans E.u_l
  have hm : 0 < m := hl.trans E.l_m
  have hv : 0 < v := hm.trans E.m_v
  have hL : 0 < 1 - l := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM : 0 < 1 - m := sub_pos.mpr (E.m_v.trans E.v_one)
  have hβ := sub_pos.mpr (huv.trans E.v_one)
  have hd := sub_pos.mpr E.v_one
  have hgeom : v < l + m - l * m := by
    have he : singlePoleContactRatio l m v - singlePoleContactRatio l m 0 =
        v * (v - (l + m - l * m)) / (1 - v) := by
      unfold singlePoleContactRatio
      norm_num
      field_simp [show 1 - v ≠ 0 from hd.ne']
      ring
    have h := sub_neg.mpr E.late_ratio_lt_zero
    change singlePoleContactRatio l m v - singlePoleContactRatio l m 0 < 0 at h
    rw [he] at h
    have hh := (div_lt_iff₀ (show 0 < 1 - v from hd)).mp h
    rw [zero_mul] at hh
    exact sub_neg.mp (neg_of_mul_neg_right hh hv.le)
  obtain ⟨h₂, h₁⟩ :=
    singlePole_residual_high_coefficients E.H_degree E.I_degree E.U_degree E.spectrum
  have hIc₂ : 0 ≤ E.I.coeff 2 := by rw [h₂]; exact E.U_nonneg 3
  have hmid : 0 ≤ 2 * (l + m) - u - v := by
    have hh : u < l := E.u_l
    nlinarith only [hgeom, hh, hm, mul_pos hl hm]
  have hIc₁ : 0 ≤ E.I.coeff 1 := by
    rw [h₁]
    exact add_nonneg (E.U_nonneg 2) (mul_nonneg hmid (E.U_nonneg 3))
  have h₀ := congrArg (eval (0 : ℝ)) E.spectrum
  simp only [singlePoleReference, singlePoleContactPair, eval_add, eval_mul, eval_pow, eval_sub,
    eval_X, eval_one, eval_C, sub_zero, zero_mul, add_zero, one_pow, one_mul] at h₀
  have hIc₀ : 0 ≤ E.I.coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    have h := E.H_nonneg 0
    rw [h₀] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos
      (mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)))
  have hval := congrArg (eval (1 : ℝ)) E.spectrum
  simp only [singlePoleReference, singlePoleContactPair, eval_add, eval_mul, eval_pow, eval_sub,
    eval_X, eval_one, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_mul,
    E.U_at_one, mul_one] at hval
  have hI₁ : 0 < E.I.eval 1 := by
    have h := mul_pos hβ hd
    rw [hval] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  have hcoeff (i : ℕ) : 0 ≤ E.I.coeff i := by
    match i with
    | 0 => exact hIc₀
    | 1 => exact hIc₁
    | 2 => exact hIc₂
    | i + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (show E.I.natDegree < i + 3 by
        have := E.I_degree
        omega)]
  refine ⟨hcoeff, ?_⟩
  intro t ht
  have hQ (t : ℝ) : E.I.eval t = E.I.coeff 2 * t ^ 2 + E.I.coeff 1 * t + E.I.coeff 0 :=
    motionQuadratic_eval E.I_degree t
  rw [hQ]
  rcases lt_or_eq_of_le hIc₂ with h₂' | h₂'
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos h₂' (sq_pos_of_pos ht)) (mul_nonneg hIc₁ ht.le)) hIc₀
  rcases lt_or_eq_of_le hIc₁ with h₁' | h₁'
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hIc₂ (sq_nonneg t)) (mul_pos h₁' ht)) hIc₀
  have h₀' : 0 < E.I.coeff 0 := by
    rw [hQ, ← h₂', ← h₁'] at hI₁
    simpa using hI₁
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hIc₂ (sq_nonneg t)) (mul_nonneg hIc₁ ht.le)) h₀'

/-- The strict terminal spectrum is either genuinely positive
definite at the midpoint or a real square with its root in the
first positive reference interval. -/
theorem SinglePoleMotionExit.terminal_cases (E : SinglePoleMotionExit) :
    (E.u = 1 / 2 ∧ 0 < E.H.coeff 2 ∧ E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0) ∨
      ∃ r ∈ Set.Ioo 0 E.u, 0 < E.H.coeff 2 ∧ ∀ t, E.H.eval t = E.H.coeff 2 * (t - r) ^ 2 := by
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hI (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E.I.eval t := by
    rcases eq_or_lt_of_le ht with rfl | h
    · rw [← coeff_zero_eq_eval_zero]
      exact E.early_positive.1 0
    · exact (E.early_positive.2 t h).le
  have hS : (1 - X) ^ 2 * E.H + X * ((X - C E.u) * (X - C E.v)) * E.U =
      ((X - C E.l) * (X - C E.m)) ^ 2 * E.I := by
    simpa only [singlePoleReference, singlePoleContactPair, mul_assoc] using E.spectrum
  obtain ⟨_, _, _, hg⟩ := singlePole_contact_ratio_growth hu E.u_l E.l_m E.m_v E.v_one
    E.H_degree E.I_degree E.H_nonneg hI hS E.strict_price
  have hQ := motionQuadratic_eval E.H_degree
  obtain ⟨ha, h⟩ := singlePole_quadratic_exit_cases hu huv
    (fun t ↦ hQ t ▸ E.H_nonneg t)
    (by simpa only [hQ] using hg)
  rcases h with hp | ⟨r, hr, hform⟩
  · have hh : E.u = 1 / 2 := E.terminal.resolve_right (not_not_intro ⟨ha, hp⟩)
    exact Or.inl ⟨hh, ha, hp⟩
  right
  have hr₀ : E.H.eval r = 0 := by rw [hQ, hform, sub_self]; simp
  have hru : r < E.u := by
    by_contra! hru
    have hU := motionWidth_pos E.U_degree E.U_nonneg E.U_top_pos hr.1
    have ht := congrArg (eval r) E.spectrum
    simp only [singlePoleReference, singlePoleContactPair, eval_add, eval_mul, eval_pow,
      eval_sub, eval_C, eval_X, hr₀, mul_zero, zero_add] at ht
    have ht₁ : r * (r - E.u) * (r - E.v) * E.U.eval r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hr.1.le (sub_nonneg.mpr hru)) (sub_nonpos.mpr hr.2.le)) hU.le
    rcases hru.eq_or_lt with he | he
    · have hrG : 0 < (r - E.l) * (r - E.m) := by
        rw [← he]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m))
      rw [ht] at ht₁
      exact (mul_pos (sq_pos_of_pos hrG) (E.early_positive.2 r hr.1)).not_ge ht₁
    · have ht₂ : r * (r - E.u) * (r - E.v) * E.U.eval r < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
          (mul_pos hr.1 (sub_pos.mpr he)) (sub_neg.mpr hr.2)) hU
      rw [ht] at ht₂
      exact ht₂.not_ge (mul_nonneg (sq_nonneg _) (E.early_positive.2 r hr.1).le)
  exact ⟨r, ⟨hr.1, hru⟩, ha, fun t ↦ (hQ t).trans (hform t)⟩

end SPR.N7
