import SPR.N7.SinglePoleJointPrice

/-!
# The two geometric thresholds for the same strict price

The upper chord envelope is affine. The early line confines the
parameter to an open interval. The difference from the tail line
must then be positive at one endpoint of its closure.
-/

namespace SPR.N7

/-- The ratio of the two early contacts to the surviving contact. -/
noncomputable def singlePoleContactRatio (l m t : ℝ) : ℝ :=
  ((t - l) * (t - m)) / (1 - t)

/-- The second point with the same ratio as the last reference pole. -/
noncomputable def singlePoleConjugate (l m v : ℝ) : ℝ :=
  1 - (1 - l) * (1 - m) / (1 - v)

/-- The affine upper price coming from the entire nonnegative residual. -/
noncomputable def singlePoleEnvelope (u l m v x : ℝ) : ℝ :=
  let K := singlePoleContactRatio l m
  ((v / u - 1) * (1 - v) * K 0 +
    (v / u) * ((1 - v) / (1 - u)) * K u * x) / K v

/-- The exact ratio difference identifies the conjugate point. -/
theorem singlePole_contact_ratio_difference {l m v t : ℝ} (hv : v ≠ 1) (ht : t ≠ 1) :
    singlePoleContactRatio l m t - singlePoleContactRatio l m v =
      (v - t) * (singlePoleConjugate l m v - t) / (1 - t) := by
  unfold singlePoleContactRatio singlePoleConjugate
  field_simp [sub_ne_zero.mpr hv.symm, sub_ne_zero.mpr ht.symm]
  ring

/-- The strict mixed price forces the conjugate into the first gap
and strictly past at least one of the two geometric thresholds. -/
theorem singlePole_threshold_of_envelope {u l m v x : ℝ}
    (hu : 0 < u) (hum : u < m) (hmv : m < v) (hv : v < 1)
    (hK : 0 < singlePoleContactRatio l m v)
    (hK₀ : singlePoleContactRatio l m v < singlePoleContactRatio l m 0)
    (hK₁ : singlePoleContactRatio l m u < singlePoleContactRatio l m v)
    (hx : 0 < x)
    (hE : singlePoleEarlyLine u v x < singlePoleEnvelope u l m v x)
    (hT : singlePoleTailLine u m v x < singlePoleEnvelope u l m v x) :
    let τ := singlePoleConjugate l m v
    0 < τ ∧ τ < u ∧
      (l * m < τ ∨ (1 - τ) * u ^ 3 < (1 - u) ^ 2 * τ * (m - u)) := by
  let K := singlePoleContactRatio l m
  let τ := singlePoleConjugate l m v
  let β := 1 - u
  let d := 1 - v
  let q := K v
  let b := v / u - 1
  let n := v / u
  let xc := β ^ 2 * τ / (u - τ)
  let z := 1 - (v - u) * (m - u) / u ^ 2
  have huv := hum.trans hmv
  have hv₀ := hu.trans huv
  have hβ : 0 < β := sub_pos.mpr (huv.trans hv)
  have hd : 0 < d := sub_pos.mpr hv
  have hpos : 0 < q := hK
  have hΔ₀ : K 0 - q = v * τ := by
    simpa only [sub_zero, zero_ne_one, one_ne_zero, div_one] using
      singlePole_contact_ratio_difference (l := l) (m := m) hv.ne (zero_ne_one : (0 : ℝ) ≠ 1)
  have hΔ₁ : K u - q = (v - u) * (τ - u) / β :=
    singlePole_contact_ratio_difference hv.ne (huv.trans hv).ne
  have hτ₀ : 0 < τ := by
    have he := sub_pos.mpr hK₀
    change 0 < K 0 - q at he
    rw [hΔ₀] at he
    exact pos_of_mul_pos_right he hv₀.le
  have hτ₁ : τ < u := by
    have he := sub_neg.mpr hK₁
    change K u - q < 0 at he
    rw [hΔ₁] at he
    have hh := (div_lt_iff₀ hβ).mp he
    rw [zero_mul] at hh
    exact sub_neg.mp (neg_of_mul_neg_right hh (sub_nonneg.mpr huv.le))
  have hqform : q = l * m - v * τ := by
    have h₀ : K 0 = l * m := by unfold K singlePoleContactRatio; simp
    rw [h₀] at hΔ₀
    linarith only [hΔ₀]
  have hxu : x < xc := by
    have hdiff : singlePoleEnvelope u l m v x - singlePoleEarlyLine u v x =
        ((β ^ 2 * τ - (u - τ) * x) / (u * β ^ 2 * q)) * (v * d * (v - u)) := by
      have hk₀ : K 0 = q + v * τ := by linarith only [hΔ₀]
      have hk₁ : K u = q + (v - u) * (τ - u) / β := by linarith only [hΔ₁]
      unfold singlePoleEnvelope singlePoleEarlyLine
      change (b * d * K 0 + n * (d / β) * K u * x) / q -
        (b * d + n * (d / β) * x) = _
      rw [hk₀, hk₁]
      unfold b n
      field_simp [hu.ne', hβ.ne', hpos.ne']
      ring
    have h := sub_pos.mpr hE
    rw [hdiff] at h
    have hp := pos_of_mul_pos_left h
      (mul_nonneg (mul_nonneg hv₀.le hd.le) (sub_nonneg.mpr huv.le))
    have hp' := (lt_div_iff₀ (mul_pos (mul_pos hu (sq_pos_of_pos hβ)) hpos)).mp hp
    rw [zero_mul] at hp' 
    apply (lt_div_iff₀ (sub_pos.mpr hτ₁)).mpr
    nlinarith only [hp']
  have hxc : 0 < xc := hx.trans hxu
  let Δ (t : ℝ) := singlePoleEnvelope u l m v t - singlePoleTailLine u m v t
  have hΔ : 0 < Δ x := sub_pos.mpr hT
  have hends : 0 < Δ 0 ∨ 0 < Δ xc := by
    by_contra! h
    have hlin : xc * Δ x = (xc - x) * Δ 0 + x * Δ xc := by
      unfold Δ singlePoleEnvelope singlePoleTailLine
      ring
    exact (mul_pos hxc hΔ).not_ge (by
      rw [hlin]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxu.le) h.1)
        (mul_nonpos_of_nonneg_of_nonpos hx.le h.2))
  refine ⟨hτ₀, hτ₁, ?_⟩
  rcases hends with h | h
  · left
    have hb : 0 < b := sub_pos.mpr ((one_lt_div₀ hu).mpr huv)
    have hform : Δ 0 = b * v * (τ - l * m) / q := by
      have h₀ : K 0 = l * m := by unfold K singlePoleContactRatio; simp
      unfold Δ singlePoleEnvelope singlePoleTailLine
      change (b * d * K 0 + n * (d / β) * K u * 0) / q -
        (b + n * z * 0) = _
      rw [h₀, hqform]
      unfold d
      field_simp [show l * m - v * τ ≠ 0 by rw [← hqform]; exact hpos.ne']
      ring
    rw [hform] at h
    have hp := (lt_div_iff₀ hpos).mp h
    rw [zero_mul] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp (mul_nonneg hb.le hv₀.le))
  · right
    have hcross : singlePoleEnvelope u l m v xc = singlePoleEarlyLine u v xc := by
      have hk₀ : K 0 = q + v * τ := by linarith only [hΔ₀]
      have hk₁ : K u = q + (v - u) * (τ - u) / β := by linarith only [hΔ₁]
      unfold singlePoleEnvelope singlePoleEarlyLine
      change (b * d * K 0 + n * (d / β) * K u * xc) / q = b * d + n * (d / β) * xc
      rw [hk₀, hk₁]
      unfold xc b n
      field_simp [hu.ne', hβ.ne', hpos.ne', sub_ne_zero.mpr hτ₁.ne']
      ring
    have hform : Δ xc = v * (v - u) *
        (β ^ 2 * τ * (m - u) - (1 - τ) * u ^ 3) / (u ^ 3 * (u - τ)) := by
      unfold Δ
      rw [hcross]
      unfold singlePoleEarlyLine singlePoleTailLine xc β
      field_simp [hu.ne', hβ.ne', sub_ne_zero.mpr hτ₁.ne']
      ring
    rw [hform] at h
    have hp := (lt_div_iff₀ (mul_pos (pow_pos hu _) (sub_pos.mpr hτ₁))).mp h
    rw [zero_mul] at hp
    exact sub_pos.mp (pos_of_mul_pos_right hp (mul_nonneg hv₀.le (sub_nonneg.mpr huv.le)))

end SPR.N7
