import SPR.N7.SquarePriceNormalizedReadings
import SPR.N7.SquarePriceContactReadout

/-!
# The normalized contact values in the two genuine prices

The contact ratio at the late pole is normalized to one.
The other two scaled contact values therefore depend on the
same two square-root prices as the exact early residual.
-/

namespace SPR.N7

open Polynomial

/-- At a finite node before the surviving contact, its contact
product is the node gap times its exact contact ratio. -/
theorem singlePoleContactPair_eval_ratio {l m t : ℝ} (ht : t < 1) :
    (singlePoleContactPair l m).eval t = (1 - t) * singlePoleContactRatio l m t := by
  simp only [singlePoleContactPair, singlePoleContactRatio, eval_mul, eval_sub, eval_C, eval_X]
  field_simp [(sub_pos.mpr ht).ne']

/-- The rescaled contact polynomial takes the three values
determining its coefficients in the rational price chart. -/
theorem SinglePoleMotionExit.squarePrice_normalized_contacts (E : SinglePoleMotionExit) :
    let K := singlePoleContactRatio E.l E.m
    let t := E.u / E.v
    let e := 1 / E.v
    let p := Real.sqrt (K E.v / K 0)
    let q := Real.sqrt (K E.u / K E.v)
    let G := growthRescale E.v (1 / (E.v * K E.v)) (singlePoleContactPair E.l E.m)
    G.natDegree ≤ 2 ∧ G.eval 0 = e * (p ^ 2)⁻¹ ∧
      G.eval t = (e - t) * q ^ 2 ∧ G.eval 1 = e - 1 := by
  let K := singlePoleContactRatio E.l E.m
  let t := E.u / E.v
  let e := 1 / E.v
  let p := Real.sqrt (K E.v / K 0)
  let q := Real.sqrt (K E.u / K E.v)
  let F := singlePoleContactPair E.l E.m
  let G := growthRescale E.v (1 / (E.v * K E.v)) F
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hv := hu.trans huv
  have hK₀ : 0 < K 0 := E.pole_ratios_pos 0
  have hK₁ : 0 < K E.u := E.pole_ratios_pos 1
  have hKv : 0 < K E.v := E.pole_ratios_pos 2
  have hp₂ : p ^ 2 = K E.v / K 0 := Real.sq_sqrt (div_nonneg hKv.le hK₀.le)
  have hq₂ : q ^ 2 = K E.u / K E.v := Real.sq_sqrt (div_nonneg hK₁.le hKv.le)
  have hvt : E.v * t = E.u := by unfold t; exact mul_div_cancel₀ _ hv.ne'
  have hF : F.natDegree ≤ 2 := by unfold F singlePoleContactPair; compute_degree
  refine ⟨(growthRescale_degree_le _ _ _).trans hF, ?_, ?_, ?_⟩
  · change G.eval 0 = e * (p ^ 2)⁻¹
    unfold G
    rw [growthRescale_eval, mul_zero, show F.eval 0 = (1 - 0) * K 0 from
      singlePoleContactPair_eval_ratio (by norm_num), hp₂, inv_div]
    unfold e
    field_simp [hv.ne', hKv.ne'] <;> ring
  · change G.eval t = (e - t) * q ^ 2
    unfold G
    rw [growthRescale_eval, hvt, show F.eval E.u = (1 - E.u) * K E.u from
      singlePoleContactPair_eval_ratio (huv.trans E.v_one), hq₂]
    unfold e t
    field_simp [hv.ne', hKv.ne'] <;> ring
  · change G.eval 1 = e - 1
    unfold G
    rw [growthRescale_eval, mul_one, show F.eval E.v = (1 - E.v) * K E.v from
      singlePoleContactPair_eval_ratio E.v_one]
    unfold e
    field_simp [hv.ne', hKv.ne']

/-- The exact raw price is the affine strict price of the
normalized two ratios. -/
theorem SinglePoleMotionExit.squarePrice_normalized_price (E : SinglePoleMotionExit) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1)
    (hprice : singlePolePricePass E.u E.l E.m E.v (E.squareLower x)) :
    let K := singlePoleContactRatio E.l E.m
    let p := Real.sqrt (K E.v / K 0)
    let q := Real.sqrt (K E.u / K E.v)
    p * x + (1 - x) / q < 1 := by
  let K := singlePoleContactRatio E.l E.m
  let p := Real.sqrt (K E.v / K 0)
  let q := Real.sqrt (K E.u / K E.v)
  have h := (E.square_price_iff hx hx₁).mp hprice
  have hi : Real.sqrt (K E.v / K E.u) = q⁻¹ := by
    unfold q
    rw [← inv_div, Real.sqrt_inv]
  change x * p + (1 - x) * Real.sqrt (K E.v / K E.u) < 1 at h
  rw [hi, ← div_eq_mul_inv, mul_comm x p] at h
  exact h

end SPR.N7
