import SPR.N7.SquarePriceWindow
import SPR.N7.SquarePriceNormalizedContacts

/-!
# The actual real-square chart satisfies the rational price window

The original contact ratios order both normalized prices.
The ordinary width gives the signs of the genuine early
coefficients. Together with the actual three evaluations,
these facts yield the open rational amplitude window.
-/

namespace SPR.N7

open Polynomial

/-- A strict real square with nonnegative ordinary width
lies in the exact open three-price amplitude window. -/
theorem SinglePoleMotionExit.squarePrice_actual_window (E : SinglePoleMotionExit) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1)
    (hW : ∀ j, 0 ≤ (E.squareWidth x).coeff j)
    (hW₃ : 0 < (E.squareWidth x).coeff 3)
    (hprice : singlePolePricePass E.u E.l E.m E.v (E.squareLower x)) :
    let K := singlePoleContactRatio E.l E.m
    let t := E.u / E.v
    let e := 1 / E.v
    let p := Real.sqrt (K E.v / K 0)
    let q := Real.sqrt (K E.u / K E.v)
    let I := growthRescale E.v (K E.v ^ 2) (E.squareEarly x)
    0 < t ∧ t < 1 ∧ 1 < e ∧ 2 * t ≤ e ∧
      0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
      0 < I.coeff 0 ∧ 0 ≤ I.coeff 1 ∧ 0 < I.coeff 2 ∧
      p < 1 / (1 + q) ∧ (1 - q) / (1 - p * q) < x ∧ x < 1 - q ^ 2 := by
  let K := singlePoleContactRatio E.l E.m
  let t := E.u / E.v
  let e := 1 / E.v
  let p := Real.sqrt (K E.v / K 0)
  let q := Real.sqrt (K E.u / K E.v)
  let I₀ := E.squareEarly x
  let I := growthRescale E.v (K E.v ^ 2) I₀
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hv := hu.trans huv
  have ht : 0 < t := div_pos hu hv
  have ht₁ : t < 1 := (div_lt_one hv).mpr huv
  have he : 1 < e := (lt_div_iff₀ hv).mpr (by linarith only [E.v_one])
  have hte : 2 * t ≤ e := by
    unfold t e
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [E.u_half]) hv.le
  have hEIn (z : ℝ) (hz : 0 ≤ z) : 0 ≤ E.I.eval z := by
    rcases eq_or_lt_of_le hz with rfl | h
    · rw [← coeff_zero_eq_eval_zero]
      exact E.early_positive.1 0
    · exact (E.early_positive.2 _ h).le
  have hS : (1 - X) ^ 2 * E.H + X * ((X - C E.u) * (X - C E.v)) * E.U =
      ((X - C E.l) * (X - C E.m)) ^ 2 * E.I := by
    simpa only [singlePoleContactPair, singlePoleReference, mul_assoc] using E.spectrum
  obtain ⟨hKv, hKv₀, hKu, _⟩ := singlePole_contact_ratio_growth hu E.u_l E.l_m E.m_v E.v_one
    E.H_degree E.I_degree E.H_nonneg hEIn hS E.strict_price
  have hK₀ : 0 < K 0 := E.pole_ratios_pos 0
  have hK₁ : 0 < K E.u := E.pole_ratios_pos 1
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos hKv hK₀)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hK₁ hKv)
  have hp₁ : p < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hKv.le hK₀.le) ((div_lt_one hK₀).mpr hKv₀)
  have hq₁ : q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hK₁.le hKv.le) ((div_lt_one hKv).mpr hKu)
  obtain ⟨hh, hi, hwidth, hshape⟩ := E.square_spectrum x
  obtain ⟨hi₂, hi₁⟩ := singlePole_residual_high_coefficients hh hi hwidth hshape
  change I₀.coeff 2 = (E.squareWidth x).coeff 3 at hi₂
  change I₀.coeff 1 = _ at hi₁
  have hgap : (1 - E.l) * (1 - E.m) < 1 - E.v := by
    have hc := E.pole_conjugate_pos (2 : Fin 3)
    change 0 < 1 - (1 - E.l) * (1 - E.m) / (1 - E.v) at hc
    exact (div_lt_one (sub_pos.mpr E.v_one)).mp (sub_pos.mp hc)
  have hl := hu.trans E.u_l
  have hm := hl.trans E.l_m
  have hmid : 0 ≤ 2 * (E.l + E.m) - E.u - E.v := by
    nlinarith only [hgap, E.u_l, hm, mul_pos hl hm]
  have hI₁ : 0 ≤ I.coeff 1 := by
    apply ((squarePrice_scale_coefficients hv (sq_pos_of_pos hKv) I₀ 1).1).mpr
    rw [hi₁]
    exact add_nonneg (hW 2) (mul_nonneg hmid (hW 3))
  have hI₂ : 0 < I.coeff 2 := by
    apply ((squarePrice_scale_coefficients hv (sq_pos_of_pos hKv) I₀ 2).2.1).mpr
    rwa [hi₂]
  obtain ⟨h0, htV, h1⟩ := E.squarePrice_normalized_readings hx hx₁
  have hI₀ : 0 < I.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, h0]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hx)) (pow_pos hp _))
      (sq_pos_of_pos (sub_pos.mpr ht₁))
  have hId : I.natDegree ≤ 2 := (growthRescale_degree_le _ _ _).trans hi
  have hsum : I.coeff 0 + I.coeff 1 + I.coeff 2 = 1 := by
    have ht₀ := motionQuadratic_eval hId 1
    rw [h1] at ht₀
    norm_num at ht₀
    linarith only [ht₀]
  have htval : I.coeff 0 + I.coeff 1 * t + I.coeff 2 * t ^ 2 = t ^ 2 * (1 - x) ^ 2 / q ^ 4 := by
    have ht₀ := motionQuadratic_eval hId t
    rw [htV] at ht₀
    linarith only [ht₀]
  have hnp := E.squarePrice_normalized_price hx hx₁ hprice
  exact ⟨ht, ht₁, he, hte, hp, hp₁, hq, hq₁, hI₀, hI₁, hI₂,
    squarePrice_amplitude_window ht ht₁ hp hp₁ hq hq₁ hx hx₁ hI₀ hI₁ hsum htval hnp⟩

end SPR.N7
