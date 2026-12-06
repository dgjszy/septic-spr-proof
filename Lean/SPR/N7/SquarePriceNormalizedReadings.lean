import SPR.N7.SinglePoleSquarePricePath
import SPR.N7.SquarePriceScale

/-!
# The three early residual values after scaling the last pole

The normalized pole ratios give the rational powers of the
two prices. The same amplitude coordinate is preserved.
The normalized early and lower residuals have value one at
the last pole.
-/

namespace SPR.N7

open Polynomial

/-- The three positive pole ratios in the true finite chart. -/
theorem SinglePoleMotionExit.pole_ratios_pos (E : SinglePoleMotionExit) (i : Fin 3) :
    0 < singlePoleContactRatio E.l E.m (E.poles i) := by
  have hp := E.pole_contact_pos i
  simp only [singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C] at hp
  exact div_pos hp (sub_pos.mpr (E.pole_lt_one i))

/-- The early residual value at a genuine pole is exactly the
lower value divided by the squared contact ratio. -/
theorem SinglePoleMotionExit.squareEarly_div_ratio (E : SinglePoleMotionExit) (x : ℝ)
    (i : Fin 3) :
    let t := E.poles i
    (E.squareEarly x).eval t = (E.squareLower x).eval t /
      (singlePoleContactRatio E.l E.m t) ^ 2 := by
  let t := E.poles i
  let K := singlePoleContactRatio E.l E.m t
  have hd : 0 < 1 - t := sub_pos.mpr (E.pole_lt_one i)
  have hp : 0 < K := E.pole_ratios_pos i
  have hg :
      (singlePoleContactPair E.l E.m).eval t = (1 - t) * K := by
    unfold K singlePoleContactRatio
    simp only [singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X]
    field_simp [hd.ne']
  have he := E.squareEarly_reading x i
  change (1 - t) ^ 2 * (E.squareLower x).eval t =
    (singlePoleContactPair E.l E.m).eval t ^ 2 * (E.squareEarly x).eval t at he
  rw [hg, mul_pow] at he
  apply (eq_div_iff (pow_ne_zero 2 hp.ne')).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
  linear_combination -he

/-- With the late pole scaled to one, the early residual has
the exact rational values in the two positive prices. -/
theorem SinglePoleMotionExit.squarePrice_normalized_readings (E : SinglePoleMotionExit) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) :
    let K := singlePoleContactRatio E.l E.m
    let t := E.u / E.v
    let p := Real.sqrt (K E.v / K 0)
    let q := Real.sqrt (K E.u / K E.v)
    let I := growthRescale E.v (K E.v ^ 2) (E.squareEarly x)
    I.eval 0 = t ^ 2 * x ^ 2 * p ^ 4 / (1 - t) ^ 2 ∧
      I.eval t = t ^ 2 * (1 - x) ^ 2 / q ^ 4 ∧ I.eval 1 = 1 := by
  let K := singlePoleContactRatio E.l E.m
  let t := E.u / E.v
  let p := Real.sqrt (K E.v / K 0)
  let q := Real.sqrt (K E.u / K E.v)
  let I := growthRescale E.v (K E.v ^ 2) (E.squareEarly x)
  let H := E.squareLower x
  let r := singlePoleSquareRoot E.u E.v x
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  have hv := hu.trans huv
  have hK₀ : 0 < K 0 := E.pole_ratios_pos 0
  have hK₁ : 0 < K E.u := E.pole_ratios_pos 1
  have hKv : 0 < K E.v := E.pole_ratios_pos 2
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos hKv hK₀)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hK₁ hKv)
  have hp₂ : p ^ 2 = K E.v / K 0 := Real.sq_sqrt (div_nonneg hKv.le hK₀.le)
  have hq₂ : q ^ 2 = K E.u / K E.v := Real.sq_sqrt (div_nonneg hK₁.le hKv.le)
  obtain ⟨hr, hru, ham₀, ham₁⟩ := singlePoleSquareRoot_amplitudes hu huv hx hx₁
  have hH₀ : H.eval 0 = (E.u * x / (E.v - E.u)) ^ 2 := by
    rw [E.squareLower_eval, zero_sub, neg_div, neg_sq]
    exact congrArg (fun y : ℝ ↦ y ^ 2) ham₀
  have hH₁ : H.eval E.u = (E.u * (1 - x) / E.v) ^ 2 := by
    rw [E.squareLower_eval, ham₁]
  have hHv : H.eval E.v = 1 := by
    rw [E.squareLower_eval, div_self (sub_pos.mpr (hru.trans huv)).ne', one_pow]
  have hI₀ : (E.squareEarly x).eval 0 = H.eval 0 / K 0 ^ 2 := E.squareEarly_div_ratio x 0
  have hI₁ : (E.squareEarly x).eval E.u = H.eval E.u / K E.u ^ 2 := E.squareEarly_div_ratio x 1
  have hIv : (E.squareEarly x).eval E.v = H.eval E.v / K E.v ^ 2 := E.squareEarly_div_ratio x 2
  have ht₁ : t < 1 := (div_lt_one hv).mpr huv
  have hvt : E.v * t = E.u := by unfold t; exact mul_div_cancel₀ _ hv.ne'
  have ham : E.u * x / (E.v - E.u) = t * x / (1 - t) := by
    unfold t
    field_simp [hv.ne', (sub_pos.mpr huv).ne']
  change I.eval 0 = t ^ 2 * x ^ 2 * p ^ 4 / (1 - t) ^ 2 ∧
    I.eval t = t ^ 2 * (1 - x) ^ 2 / q ^ 4 ∧ I.eval 1 = 1
  refine ⟨?_, ?_, ?_⟩
  · unfold I
    rw [growthRescale_eval, mul_zero, hI₀, hH₀, ham, show p ^ 4 = (p ^ 2) ^ 2 by ring, hp₂]
    field_simp [hK₀.ne', (sub_pos.mpr ht₁).ne'] <;> ring
  · unfold I
    rw [growthRescale_eval, hvt, hI₁, hH₁, show q ^ 4 = (q ^ 2) ^ 2 by ring, hq₂]
    unfold t
    field_simp [hK₁.ne', hKv.ne', hv.ne'] <;> ring
  · unfold I
    rw [growthRescale_eval, mul_one, hIv, hHv]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 hKv.ne')

end SPR.N7
