import SPR.N7.EndQuadraticChord

/-!
# The two quadratic chord bounds and the four-height price

Write the three square-root ratio values at the reference poles as
`r₀, r₁, r₂`. The two residual chords have the same three amplitudes,
with weights `1` and `rᵢ²`. The strict price with weights `rᵢ` orders
the ratios and shows strict growth of the late scaled amplitude.
-/

namespace SPR.N7

/-- The two chords and the strict mixed price place the last ratio
strictly between the first two and force strict scaled amplitude growth. -/
theorem fourHeight_price_order {u v r₀ r₁ r₂ A X Y : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₂ : 0 < r₂)
    (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hH : u * Y ≤ (v - u) * A + v * X)
    (hI : u * (r₂ ^ 2 * Y) ≤ (v - u) * (r₀ ^ 2 * A) + v * (r₁ ^ 2 * X))
    (hprice : (v - u) * (r₀ * A) + v * (r₁ * X) < u * (r₂ * Y)) :
    r₀ < r₂ ∧ r₂ < r₁ ∧ v * X < u * Y := by
  have hv := hu.trans huv
  have hA' : 0 ≤ (v - u) * A := mul_nonneg (sub_nonneg.mpr huv.le) hA
  have hX' : 0 ≤ v * X := mul_nonneg hv.le hX
  have h₀₂ : r₀ < r₂ := by
    by_contra! h
    have hweighted := mul_le_mul_of_nonneg_right hH hr₂.le
    have hhead := mul_le_mul_of_nonneg_left h hA'
    have hmid := mul_le_mul_of_nonneg_left (h.trans hr₀₁.le) hX'
    nlinarith only [hweighted, hhead, hmid, hprice]
  have h₂₁ : r₂ < r₁ := by
    by_contra! h
    have hweighted := mul_lt_mul_of_pos_right hprice hr₂
    have hhead := mul_le_mul_of_nonneg_left h₀₂.le (mul_nonneg hA' hr₀.le)
    have hmid := mul_le_mul_of_nonneg_left h (mul_nonneg hX' (hr₀.trans hr₀₁).le)
    nlinarith only [hweighted, hhead, hmid, hI]
  refine ⟨h₀₂, h₂₁, ?_⟩
  have hhead := mul_nonneg hA' hr₀.le
  have hmid := mul_le_mul_of_nonneg_left h₂₁.le hX'
  apply lt_of_mul_lt_mul_right _ hr₂.le
  nlinarith only [hhead, hmid, hprice]

end SPR.N7

/-!
# The ratio of the two single-end contact quadratics

On the early interval both linear quotients increase. At the late
reference pole the two quadratics still have the same strict sign.
-/

namespace SPR.N7

/-- The difference of the contact pairs appears through this common
ratio at the three reference poles. -/
noncomputable def fourHeightRatio (l m c d t : ℝ) : ℝ :=
  ((t - c) * (t - d)) / ((t - l) * (t - m))

private theorem earlyLinearRatio_eq {l c t : ℝ} (ht : t < l) :
    (t - c) / (t - l) = 1 + (c - l) / (l - t) := by
  field_simp [sub_ne_zero.mpr ht.ne, sub_ne_zero.mpr ht.ne.symm]
  ring

private theorem earlyLinearRatio_gt_one {l c t : ℝ} (ht : t < l) (hlc : l < c) :
    1 < (t - c) / (t - l) := by
  rw [earlyLinearRatio_eq ht]
  exact lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hlc) (sub_pos.mpr ht))

private theorem earlyLinearRatio_strictMono {l c x y : ℝ} (hxy : x < y) (hy : y < l)
    (hlc : l < c) :
    (x - c) / (x - l) < (y - c) / (y - l) := by
  have hx := hxy.trans hy
  rw [earlyLinearRatio_eq hx, earlyLinearRatio_eq hy, add_lt_add_iff_left]
  exact (div_lt_div_iff_of_pos_left (sub_pos.mpr hlc) (sub_pos.mpr hx)
    (sub_pos.mpr hy)).mpr (sub_lt_sub_left hxy l)

/-- The reference poles 0, u, and v all have positive ratio,
with the first ratio greater than one and below the second. -/
theorem fourHeight_ratio_at_poles {u l m v c d : ℝ}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hvc : v < c) (hcd : c < d) :
    1 < fourHeightRatio l m c d 0 ∧
      fourHeightRatio l m c d 0 < fourHeightRatio l m c d u ∧ 0 < fourHeightRatio l m c d v := by
  have h0l := hu.trans hul
  have h0m := h0l.trans hlm
  have hum := hul.trans hlm
  have hlc := hlm.trans (hmv.trans hvc)
  have hmd := hmv.trans (hvc.trans hcd)
  have hfirst := earlyLinearRatio_gt_one h0l hlc
  have hsecond := earlyLinearRatio_gt_one h0m hmd
  have h₁ := earlyLinearRatio_strictMono hu hul hlc
  have h₂ := earlyLinearRatio_strictMono hu hum hmd
  have hform (t : ℝ) : fourHeightRatio l m c d t =
      (t - c) / (t - l) * ((t - d) / (t - m)) := by
    rw [div_mul_div_comm]
    rfl
  rw [hform 0, hform u]
  refine ⟨?_, ?_, ?_⟩
  · have h := (mul_lt_mul_of_pos_left hsecond (by norm_num : (0 : ℝ) < 1)).trans
      (mul_lt_mul_of_pos_right hfirst (zero_lt_one.trans hsecond))
    simpa only [one_mul] using h
  · exact (mul_lt_mul_of_pos_right h₁ (zero_lt_one.trans hsecond)).trans
      (mul_lt_mul_of_pos_left h₂ (zero_lt_one.trans (hfirst.trans h₁)))
  · exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hvc) (sub_neg.mpr (hvc.trans hcd)))
      (mul_pos (sub_pos.mpr (hlm.trans hmv)) (sub_pos.mpr hmv))

end SPR.N7

/-!
# The shape of the shared four-height residual

The two actual spectral chords force the lower residual to have
positive quadratic coefficient, negative linear coefficient and
nonnegative values on the entire real line.
-/

namespace SPR.N7

/-- The shared four-height benchmark controls the lower residual on
both sides of the physical origin, including all degenerate inputs. -/
theorem fourHeight_residual_shape {a b c A B C u l m v d₁ d₂ : ℝ}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v)
    (hvd : v < d₁) (hd : d₁ < d₂)
    (hH : ∀ t ≥ 0, 0 ≤ a * t ^ 2 + b * t + c)
    (hI : ∀ t ≥ 0, 0 ≤ A * t ^ 2 + B * t + C)
    (hEq : ∀ t ∈ ({0, u, v} : Set ℝ), A * t ^ 2 + B * t + C =
      fourHeightRatio l m d₁ d₂ t ^ 2 * (a * t ^ 2 + b * t + c))
    (hprice : let R := fourHeightRatio l m d₁ d₂
      let H := fun t : ℝ ↦ a * t ^ 2 + b * t + c
      (v - u) * Real.sqrt (R 0 * H 0) + v * Real.sqrt (R u * H u) <
        u * Real.sqrt (R v * H v)) :
    0 < a ∧ b < 0 ∧ (∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) ∧
      1 < fourHeightRatio l m d₁ d₂ 0 ∧
      fourHeightRatio l m d₁ d₂ 0 < fourHeightRatio l m d₁ d₂ v ∧
      fourHeightRatio l m d₁ d₂ v < fourHeightRatio l m d₁ d₂ u := by
  let R := fourHeightRatio l m d₁ d₂
  let H := fun t : ℝ ↦ a * t ^ 2 + b * t + c
  let I := fun t : ℝ ↦ A * t ^ 2 + B * t + C
  let r := Real.sqrt ∘ R
  let amp := Real.sqrt ∘ H
  have huv := hul.trans (hlm.trans hmv)
  have hv := hu.trans huv
  obtain ⟨hR0, hR01, hR2⟩ := fourHeight_ratio_at_poles hu hul hlm hmv hvd hd
  change 1 < R 0 at hR0
  change R 0 < R u at hR01
  change 0 < R v at hR2
  have hR0' := zero_lt_one.trans hR0
  have hR1 := hR0'.trans hR01
  have hIroot {t : ℝ} (ht : t ∈ ({0, u, v} : Set ℝ)) (hRt : 0 ≤ R t) :
      Real.sqrt (I t) = r t ^ 2 * amp t := by
    change Real.sqrt (A * t ^ 2 + B * t + C) = Real.sqrt (R t) ^ 2 * Real.sqrt (H t)
    rw [hEq t ht, Real.sq_sqrt hRt, Real.sqrt_mul (sq_nonneg (R t)), Real.sqrt_sq hRt]
  have hIprice : u * (r v ^ 2 * amp v) ≤ (v - u) * (r 0 ^ 2 * amp 0) + v * (r u ^ 2 * amp u) := by
    have he := sqrt_quadratic_halfAxis_chord hI hu huv
    have hI0 : I 0 = C := by simp [I]
    change u * Real.sqrt (I v) ≤ (v - u) * Real.sqrt C + v * Real.sqrt (I u) at he
    rw [← hI0, hIroot (by simp) hR0'.le, hIroot (by simp) hR1.le, hIroot (by simp) hR2.le] at he
    exact he
  have hHprice : u * amp v ≤ (v - u) * amp 0 + v * amp u := by
    simpa [amp, H] using sqrt_quadratic_halfAxis_chord hH hu huv
  change (v - u) * Real.sqrt (R 0 * H 0) + v * Real.sqrt (R u * H u) <
    u * Real.sqrt (R v * H v) at hprice
  rw [Real.sqrt_mul hR0'.le, Real.sqrt_mul hR1.le, Real.sqrt_mul hR2.le] at hprice
  obtain ⟨h₁, h₂, hgrowth⟩ := fourHeight_price_order hu huv (Real.sqrt_pos.mpr hR0')
    (Real.sqrt_lt_sqrt hR0'.le hR01) (Real.sqrt_pos.mpr hR2) (Real.sqrt_nonneg (H 0))
    (Real.sqrt_nonneg (H u)) hHprice hIprice hprice
  have hc : 0 ≤ c := by simpa using hH 0 le_rfl
  have hb : b < 0 := by
    by_contra! hbn
    exact hgrowth.not_ge (sqrt_quadratic_scaled_le hbn hc hu huv (hH u hu.le) (hH v hv.le))
  have ha : 0 < a := by
    by_contra! han
    let t := (c + 1) / (-b)
    have ht : 0 < t := div_pos (by linarith only [hc]) (neg_pos.mpr hb)
    have he : b * t = -(c + 1) := by unfold t; field_simp [hb.ne]
    have h := hH t ht.le
    rw [he] at h
    linarith only [h, mul_nonpos_of_nonpos_of_nonneg han (sq_nonneg t)]
  refine ⟨ha, hb, ?_, hR0, ?_, ?_⟩
  · intro t
    by_cases ht : 0 ≤ t
    · exact hH t ht
    · exact add_nonneg (add_nonneg (mul_nonneg ha.le (sq_nonneg t))
        (mul_nonneg_of_nonpos_of_nonpos hb.le (le_of_not_ge ht))) hc
  · exact (Real.sqrt_lt_sqrt_iff hR0'.le).mp h₁
  · exact (Real.sqrt_lt_sqrt_iff hR2.le).mp h₂

end SPR.N7
