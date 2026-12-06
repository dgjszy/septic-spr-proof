import Mathlib.Tactic

/-!
# Two strict lines from the same transformed first and last roots

The late root lies past the surviving contact. The same first
and last roots pay the tail inequality. These are the two
affine lower bounds on the middle reference price.
-/

namespace SPR.N7

/-- The line obtained by using the finite lower endpoint of the
late-source root interval. -/
noncomputable def singlePoleEarlyLine (u v x : ℝ) : ℝ :=
  (v / u - 1) * (1 - v) + (v / u) * ((1 - v) / (1 - u)) * x

/-- The line obtained from the ordinary even-width tail price. -/
noncomputable def singlePoleTailLine (u m v x : ℝ) : ℝ :=
  (v / u - 1) + (v / u) * (1 - (v - u) * (m - u) / u ^ 2) * x

/-- The same first and late roots force both strict price lines
at one common positive parameter. -/
theorem singlePole_joint_price_lines {f u m v s A₀ A₁ A₂ : ℝ}
    (hf : 0 < f) (hfu : f < u) (hum : u < m) (hmv : m < v)
    (hv : v < 1) (hs : 1 < s) (hA₀ : 0 < A₀) (hA₁ : 0 ≤ A₁)
    (htail : 1 < (1 - f / u) * (m / u - 1) * (s / u - 1))
    (hprice : let x := (u / f - 1) * (1 - u / s)
      let y := (v / f - 1) * (1 - v / s)
      A₀ + A₁ / x < A₂ / y) :
    ∃ x : ℝ, 0 < x ∧
      singlePoleEarlyLine u v x < A₂ / (A₀ + A₁ / x) ∧
      singlePoleTailLine u m v x < A₂ / (A₀ + A₁ / x) := by
  let x := (u / f - 1) * (1 - u / s)
  let y := (v / f - 1) * (1 - v / s)
  let k := 1 / (f * s)
  let b := v / u - 1
  let n := v / u
  have hu := hf.trans hfu
  have huv := hum.trans hmv
  have hv₀ := hu.trans huv
  have hu₁ := huv.trans hv
  have hvs := hv.trans hs
  have hus := huv.trans hvs
  have hs₀ := zero_lt_one.trans hs
  have hx : 0 < x := mul_pos (sub_pos.mpr ((one_lt_div₀ hf).mpr hfu))
    (sub_pos.mpr ((div_lt_one hs₀).mpr hus))
  have hy : 0 < y := mul_pos (sub_pos.mpr ((one_lt_div₀ hf).mpr (hfu.trans huv)))
    (sub_pos.mpr ((div_lt_one hs₀).mpr hvs))
  have hyform : y = b + n * x - k * v * (v - u) := by
    unfold y b n x k
    field_simp [hf.ne', hu.ne', hs₀.ne']
    ring
  have hkform : k = 1 / (u * s) + x / (u * (s - u)) := by
    unfold k x
    field_simp [hf.ne', hu.ne', hs₀.ne', sub_ne_zero.mpr hus.ne.symm]
    ring
  have htail_form : (1 - f / u) * (m / u - 1) * (s / u - 1) =
      f * s * (m - u) * x / u ^ 3 := by
    unfold x
    field_simp [hu.ne', hf.ne', hs₀.ne']
  rw [htail_form] at htail
  have hkTail : k < (m - u) * x / u ^ 3 := by
    have h := (lt_div_iff₀ (pow_pos hu 3)).mp htail
    apply (div_lt_div_iff₀ (mul_pos hf hs₀) (pow_pos hu 3)).mpr
    nlinarith only [h]
  have hk₀ : 1 / (u * s) < 1 / u := by
    apply one_div_lt_one_div_of_lt hu
    linarith only [mul_pos hu (sub_pos.mpr hs)]
  have hk₁ : x / (u * (s - u)) < x / (u * (1 - u)) := by
    apply (div_lt_div_iff_of_pos_left hx (mul_pos hu (sub_pos.mpr hus))
      (mul_pos hu (sub_pos.mpr hu₁))).mpr
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hs u) hu
  have hkEarly : k < 1 / u + x / (u * (1 - u)) := by
    rw [hkform]
    exact add_lt_add hk₀ hk₁
  have hg := mul_pos hv₀ (sub_pos.mpr huv)
  have hearly : singlePoleEarlyLine u v x < y := by
    calc
      _ = b + n * x - (1 / u + x / (u * (1 - u))) * (v * (v - u)) := by
        unfold singlePoleEarlyLine b n
        field_simp [hu.ne', sub_ne_zero.mpr hu₁.ne.symm]
        ring
      _ < b + n * x - k * (v * (v - u)) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_right hkEarly hg) _
      _ = y := by rw [hyform]; ring
  have hlate : singlePoleTailLine u m v x < y := by
    calc
      _ = b + n * x - ((m - u) * x / u ^ 3) * (v * (v - u)) := by
        unfold singlePoleTailLine b n
        field_simp [hu.ne']
        ring
      _ < b + n * x - k * (v * (v - u)) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_right hkTail hg) _
      _ = y := by rw [hyform]; ring
  have hA : 0 < A₀ + A₁ / x := add_pos_of_pos_of_nonneg hA₀ (div_nonneg hA₁ hx.le)
  have hp : y < A₂ / (A₀ + A₁ / x) := by
    apply (lt_div_iff₀ hA).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ hy).mp hprice
  exact ⟨x, hx, hearly.trans hp, hlate.trans hp⟩

end SPR.N7
