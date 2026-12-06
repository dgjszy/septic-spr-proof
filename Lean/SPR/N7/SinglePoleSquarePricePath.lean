import SPR.N7.SinglePoleSquareStart

/-!
# The original strict comparison along the real-square path

The mixed price is invariant under a common positive scaling.
For the normalized square it is the affine amplitude reading
whose coefficient decreases by the actual ratio order.
-/

namespace SPR.N7

open Polynomial

/-- The three-pole mixed comparison for the same reference nodes. -/
def singlePolePricePass (u l m v : ℝ) (H : ℝ[X]) : Prop :=
  let R := singlePoleRatio l m 1
  (v - u) * Real.sqrt (R 0 * H.eval 0) + v * Real.sqrt (R u * H.eval u) <
    u * Real.sqrt (R v * H.eval v)

/-- A common positive scale of the residual preserves the
strict comparison, with an explicit positive multiplier. -/
theorem singlePolePricePass_scale {u l m v k : ℝ} {H : ℝ[X]} (hk : 0 < k) :
    singlePolePricePass u l m v (C k * H) ↔ singlePolePricePass u l m v H := by
  let R := singlePoleRatio l m 1
  have hr (t : ℝ) : R t * (C k * H).eval t = k * (R t * H.eval t) := by
    rw [eval_mul, eval_C]
    ring
  unfold singlePolePricePass
  change (v - u) * Real.sqrt (R 0 * (C k * H).eval 0) +
    v * Real.sqrt (R u * (C k * H).eval u) < u * Real.sqrt (R v * (C k * H).eval v) ↔ _
  rw [hr, hr, hr, Real.sqrt_mul hk.le, Real.sqrt_mul hk.le, Real.sqrt_mul hk.le]
  have h := Real.sqrt_pos.mpr hk
  constructor
  · intro hh
    apply (mul_lt_mul_iff_of_pos_left h).mp
    nlinarith only [hh]
  · intro hh
    have hmul := mul_lt_mul_of_pos_left hh h
    nlinarith only [hmul]

/-- The normalized square has exactly the affine price at every
admissible amplitude parameter. -/
theorem SinglePoleMotionExit.square_price_iff (E : SinglePoleMotionExit) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) :
    let K := singlePoleContactRatio E.l E.m
    singlePolePricePass E.u E.l E.m E.v (E.squareLower x) ↔
      x * Real.sqrt (K E.v / K 0) + (1 - x) * Real.sqrt (K E.v / K E.u) < 1 := by
  let K := singlePoleContactRatio E.l E.m
  let R := singlePoleRatio E.l E.m 1
  let r := singlePoleSquareRoot E.u E.v x
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  obtain ⟨hr, hru, _, _⟩ := singlePoleSquareRoot_amplitudes hu huv hx hx₁
  have hrec (t : ℝ) : R t = (K t)⁻¹ := by
    unfold R K singlePoleRatio singlePoleContactRatio
    rw [inv_div]
  have hg (i : Fin 3) :
      (singlePoleContactPair E.l E.m).eval (E.poles i) / (1 - E.poles i) = K (E.poles i) := by
    simp only [K, singlePoleContactRatio, singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X]
  have hk (i : Fin 3) : 0 < K (E.poles i) :=
    (hg i) ▸ div_pos (E.pole_contact_pos i) (sub_pos.mpr (E.pole_lt_one i))
  have hread (t : ℝ) :
      R t * (E.squareLower x).eval t = ((t - r) / (E.v - r)) ^ 2 / K t := by
    rw [hrec, E.squareLower_eval]
    simp only [div_eq_mul_inv]
    ring
  have hz : ((0 - r) / (E.v - r)) ^ 2 = (r / (E.v - r)) ^ 2 := by
    rw [zero_sub, neg_div, neg_sq]
  have hv : ((E.v - r) / (E.v - r)) ^ 2 = 1 := by
    rw [div_self (sub_pos.mpr (hru.trans huv)).ne', one_pow]
  unfold singlePolePricePass
  change (E.v - E.u) * Real.sqrt (R 0 * (E.squareLower x).eval 0) +
    E.v * Real.sqrt (R E.u * (E.squareLower x).eval E.u) <
      E.u * Real.sqrt (R E.v * (E.squareLower x).eval E.v) ↔ _
  rw [hread, hread, hread, hz, hv]
  exact singlePole_square_price_iff hu huv hx hx₁ (hk 0) (hk 1) (hk 2)

end SPR.N7
