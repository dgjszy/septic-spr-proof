import SPR.N7.SinglePoleBaseline
import SPR.N7.SinglePoleThreshold
import SPR.N7.SinglePoleWeightedSquare

/-!
# The chord envelope of the actual single-pole residual

The residue prices share one quadratic and two distinct positive
early weights. Its quadratic chord and the weighted square give
an affine upper bound on the exact three-price comparison.
-/

namespace SPR.N7

open Polynomial

/-- A normalized residual price divided by the indicated absolute
reference derivative. -/
noncomputable def singlePolePriceMass (l m : ℝ) (H : ℝ[X]) (t D : ℝ) : ℝ :=
  (1 - t) ^ 2 * H.eval t / (((t - l) * (t - m)) * D)

/-- The three masses of the same lower residual satisfy its affine
chord envelope, including when either late or first-pole value is zero. -/
theorem SinglePoleBaseline.price_envelope (E : SinglePoleBaseline) {x : ℝ} (hx : 0 < x) :
    let A₀ := singlePolePriceMass E.l E.m E.H 0 (E.u * E.v)
    let A₁ := singlePolePriceMass E.l E.m E.H E.u (E.u * (E.v - E.u))
    let A₂ := singlePolePriceMass E.l E.m E.H E.v (E.v * (E.v - E.u))
    A₂ / (A₀ + A₁ / x) ≤ singlePoleEnvelope E.u E.l E.m E.v x := by
  let u := E.u
  let l := E.l
  let m := E.m
  let v := E.v
  let H := E.H
  let G (t : ℝ) := (t - l) * (t - m)
  let b := v / u - 1
  let n := v / u
  let k := G 0 * u * v
  let p := G u * u * (v - u) * x / (1 - u) ^ 2
  let r := (1 - v) ^ 2 / (G v * v * (v - u))
  let S := H.eval 0 / k + H.eval u / p
  have hu : 0 < u := E.u_pos
  have hul : u < l := E.u_l
  have hlm : l < m := E.l_m
  have hmv : m < v := E.m_v
  have hv : v < 1 := E.v_one
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have huv := hul.trans (hlm.trans hmv)
  have hv₀ := hu.trans huv
  have hβ := sub_pos.mpr (huv.trans hv)
  have hd := sub_pos.mpr hv
  have hgap := sub_pos.mpr huv
  have hG₀ : 0 < G 0 :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr hm)
  have hG₁ : 0 < G u :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hul) (sub_neg.mpr (hul.trans hlm))
  have hG₂ : 0 < G v :=
    mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv)
  have hk : 0 < k := mul_pos (mul_pos hG₀ hu) hv₀
  have hp : 0 < p := div_pos (mul_pos (mul_pos (mul_pos hG₁ hu) hgap) hx) (sq_pos_of_pos hβ)
  have hr : 0 < r := div_pos (sq_pos_of_pos hd) (mul_pos (mul_pos hG₂ hv₀) hgap)
  have h₀ : 0 < H.eval 0 := by
    have hR : 0 < singlePoleRatio l m 1 0 := by
      unfold singlePoleRatio
      exact div_pos (by norm_num) hG₀
    exact pos_of_mul_pos_right E.price_zero_pos hR.le
  have hS : 0 < S := add_pos_of_pos_of_nonneg (div_pos h₀ hk)
    (div_nonneg (E.H_nonneg u) hp.le)
  have hquad (t : ℝ) : H.eval t = H.coeff 2 * t ^ 2 + H.coeff 1 * t + H.coeff 0 := by
    rw [eval_eq_sum_range' (show H.natDegree < 3 from E.H_degree.trans_lt (by decide))]
    simp [Finset.sum_range_succ]
    ring
  have hchord : Real.sqrt (H.eval v) ≤ b * Real.sqrt (H.eval 0) + n * Real.sqrt (H.eval u) := by
    have h (t : ℝ) (_ : 0 ≤ t) := (hquad t) ▸ E.H_nonneg t
    have hc := sqrt_quadratic_halfAxis_chord h hu huv
    have h0 : H.eval 0 = H.coeff 0 := by rw [hquad]; ring
    rw [← hquad, ← hquad, ← h0] at hc
    have hc' := (le_div_iff₀ hu).mpr (by simpa only [mul_comm u] using hc)
    calc
      _ ≤ ((v - u) * Real.sqrt (H.eval 0) + v * Real.sqrt (H.eval u)) / u := hc'
      _ = _ := by unfold b n; field_simp [hu.ne']
  have hchord_sq : H.eval v ≤ (b * Real.sqrt (H.eval 0) + n * Real.sqrt (H.eval u)) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hchord)).mpr hchord
    rwa [Real.sq_sqrt (E.H_nonneg v)] at h
  have hbound : H.eval v ≤ S * (b ^ 2 * k + n ^ 2 * p) :=
    hchord_sq.trans (singlePole_weighted_square h₀.le (E.H_nonneg u) hk hp)
  have hA₀ : singlePolePriceMass l m H 0 (u * v) = H.eval 0 / k := by
    unfold k singlePolePriceMass G
    norm_num
    ring
  have hA₁ : singlePolePriceMass l m H u (u * (v - u)) / x = H.eval u / p := by
    unfold p singlePolePriceMass
    change (1 - u) ^ 2 * H.eval u / (G u * (u * (v - u))) / x = _
    field_simp [hβ.ne', hG₁.ne', hu.ne', hgap.ne', hx.ne']
  have hA₂ : singlePolePriceMass l m H v (v * (v - u)) = H.eval v * r := by
    unfold r singlePolePriceMass
    change (1 - v) ^ 2 * H.eval v / (G v * (v * (v - u))) = _
    field_simp [hG₂.ne', hv₀.ne', hgap.ne']
  have henv : (b ^ 2 * k + n ^ 2 * p) * r = singlePoleEnvelope u l m v x := by
    unfold singlePoleEnvelope singlePoleContactRatio
    change _ = (b * (1 - v) * (G 0 / (1 - 0)) +
      n * ((1 - v) / (1 - u)) * (G u / (1 - u)) * x) / (G v / (1 - v))
    unfold b n k p r
    simp only [sub_zero, div_one]
    field_simp [hu.ne', hβ.ne', hd.ne', hG₂.ne', hv₀.ne', hgap.ne']
  change singlePolePriceMass l m H v (v * (v - u)) /
    (singlePolePriceMass l m H 0 (u * v) +
      singlePolePriceMass l m H u (u * (v - u)) / x) ≤ _
  rw [hA₀, hA₁, hA₂, ← henv]
  change H.eval v * r / S ≤ _
  apply (div_le_iff₀ hS).mpr
  calc
    H.eval v * r ≤ (S * (b ^ 2 * k + n ^ 2 * p)) * r :=
      mul_le_mul_of_nonneg_right hbound hr.le
    _ = _ := by ring

end SPR.N7
