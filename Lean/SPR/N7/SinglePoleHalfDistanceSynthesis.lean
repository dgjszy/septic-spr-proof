import SPR.N7.SinglePoleEnvelope
import SPR.N7.SinglePoleRatioOrder
import SPR.N7.SinglePoleHalfDistance
import SPR.N7.SinglePoleWidthMoments

/-!
# The half-distance barrier for the joint price

The two price lines and the common residual give two strict
geometric alternatives. At or past the midpoint, one contradicts
the tail geometry and the other contradicts the exact width moments.
-/

namespace SPR.N7

open Polynomial

/-- The three masses and the joint normalized tail inequality force
the first reference pole to lie strictly below the midpoint. -/
theorem SinglePoleBaseline.half_distance (E : SinglePoleBaseline)
    {f s : ℝ} (hf : 0 < f) (hfu : f < E.u) (hs : 1 < s)
    (htail : 1 < (1 - f / E.u) * (E.m / E.u - 1) * (s / E.u - 1))
    (hprice :
      let A₀ := singlePolePriceMass E.l E.m E.H 0 (E.u * E.v)
      let A₁ := singlePolePriceMass E.l E.m E.H E.u (E.u * (E.v - E.u))
      let A₂ := singlePolePriceMass E.l E.m E.H E.v (E.v * (E.v - E.u))
      let x := (E.u / f - 1) * (1 - E.u / s)
      let y := (E.v / f - 1) * (1 - E.v / s)
      A₀ + A₁ / x < A₂ / y) : E.u < 1 / 2 := by
  let u := E.u
  let l := E.l
  let m := E.m
  let v := E.v
  let a := 1 / (1 - l)
  let b := 1 / (1 - m)
  let k := 1 / (1 - u)
  let γ := 1 / (1 - v)
  let τ := singlePoleConjugate l m v
  let A₀ := singlePolePriceMass l m E.H 0 (u * v)
  let A₁ := singlePolePriceMass l m E.H u (u * (v - u))
  let A₂ := singlePolePriceMass l m E.H v (v * (v - u))
  have hu : 0 < u := E.u_pos
  have hl := hu.trans E.u_l
  have hum := E.u_l.trans E.l_m
  have hm := hu.trans hum
  have huv := hum.trans E.m_v
  have hv := hu.trans huv
  have hL := sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one))
  have hM := sub_pos.mpr (E.m_v.trans E.v_one)
  have hU := sub_pos.mpr (huv.trans E.v_one)
  have hV := sub_pos.mpr E.v_one
  have hG₀ : 0 < ((0 - l) * (0 - m)) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
  have hG₁ : 0 < ((u - l) * (u - m)) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr hum)
  have hH₀ : 0 < E.H.eval 0 :=
    pos_of_mul_pos_right E.price_zero_pos (show 0 ≤ singlePoleRatio l m 1 0 from
      div_nonneg (by norm_num) hG₀.le)
  have hA₀ : 0 < A₀ := div_pos (mul_pos (by norm_num) hH₀)
    (mul_pos hG₀ (mul_pos hu hv))
  have hA₁ : 0 ≤ A₁ := div_nonneg (mul_nonneg (sq_nonneg _) (E.H_nonneg u))
    (mul_nonneg hG₁.le (mul_nonneg hu.le (sub_nonneg.mpr huv.le)))
  obtain ⟨x, hx, he, ht⟩ := singlePole_joint_price_lines hf hfu hum E.m_v E.v_one hs
    hA₀ hA₁ htail hprice
  have henv := E.price_envelope hx
  obtain ⟨hK, hK₀, hK₁⟩ := E.contact_ratio_order
  obtain ⟨_, hτ₁, hτ⟩ := singlePole_threshold_of_envelope hu hum E.m_v E.v_one
    hK hK₀ hK₁ hx (he.trans_le henv) (ht.trans_le henv)
  rcases hτ with ht | ht
  · by_contra! hu₂
    have hk : 2 ≤ k := by
      apply (le_div_iff₀ hU).mpr
      linarith only [hu₂]
    have ha : k < a :=
      one_div_lt_one_div_of_lt hL (sub_lt_sub_left E.u_l 1)
    have hb : k < b :=
      one_div_lt_one_div_of_lt hM (sub_lt_sub_left hum 1)
    have hγ : 0 < γ := one_div_pos.mpr hV
    have hsum : E.U.coeff 0 + E.U.coeff 1 + E.U.coeff 2 + E.U.coeff 3 = 1 := by
      have h := E.U_at_one
      rw [eval_eq_sum_range' (show E.U.natDegree < 4 from E.U_degree.trans_lt (by decide))] at h
      simpa [Finset.sum_range_succ] using h
    have hg := singlePole_moment_forces_gamma hk ha hb hγ
      (E.U_coeff_nonneg 0) (E.U_coeff_nonneg 1) (E.U_coeff_nonneg 2) (E.U_coeff_nonneg 3)
      hsum E.width_moment_equation
    have hform : l * m - τ = (1 - l) * (1 - m) * (γ - (a + b - 1)) := by
      unfold τ singlePoleConjugate γ a b
      change 0 < 1 - l at hL
      change 0 < 1 - m at hM
      change 0 < 1 - v at hV
      field_simp [hL.ne', hM.ne', hV.ne']
      ring
    have hpay : 0 < l * m - τ := by
      rw [hform]
      exact mul_pos (mul_pos hL hM) (sub_pos.mpr hg)
    exact (sub_pos.mp hpay).not_gt ht
  · exact singlePole_half_distance_of_alternative hu hum (E.m_v.trans E.v_one) hτ₁ ht

end SPR.N7
