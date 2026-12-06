import SPR.N7.DirectResidualSmallOrigin

/-!
# The three residual root product at a large physical origin

The positive coefficient and last two reference poles first bound
the physical origin. If the residual quadratic tilts negatively,
the first actual square contact then contradicts the product of
its six exact Cayley factors.
-/

namespace SPR.N7

/-- The increasing coordinate of a square contact on the positive sheet. -/
noncomputable def directCayley (p q : ℝ) : ℝ := (q - p) / (1 + p * q)

/-- Increasing the pole strictly reduces its Cayley factor. -/
theorem directCayley_strictAnti {p p' q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p < p') :
    directCayley p' q < directCayley p q := by
  unfold directCayley
  have hd : 0 < 1 + p * q := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp hq)
  have hd' : 0 < 1 + p' * q := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (hp.trans h.le) hq)
  apply (div_lt_div_iff₀ hd' hd).mpr
  nlinarith only [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q))]

/-- The two polynomial factors at the fixed comparison poles
have strictly smaller total amplitude than one on the early window. -/
theorem directCayley_fixed_window {q : ℝ} (hq : 1 < q) (hq₄ : q < 4) :
    q ^ 2 * directCayley (1 / 2) q * (-directCayley 4 q) < 1 := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hd : 0 < (1 + (1 / 2 : ℝ) * q) * (1 + 4 * q) := by positivity
  have hconic : 0 < (q - q⁻¹) ^ 2 - (9 / 2) * (q - q⁻¹) + 6 := by
    nlinarith only [sq_nonneg (q - q⁻¹ - 9 / 4)]
  have hc : 0 < q ^ 2 * ((q - q⁻¹) ^ 2 - (9 / 2) * (q - q⁻¹) + 6) :=
    mul_pos (sq_pos_of_pos hq₀) hconic
  field_simp [hq₀.ne'] at hc
  unfold directCayley
  have he : q ^ 2 * ((q - 1 / 2) / (1 + (1 / 2) * q)) *
      (-((q - 4) / (1 + 4 * q))) =
      (q ^ 2 * (q - 1 / 2) * (4 - q)) / ((1 + (1 / 2) * q) * (1 + 4 * q)) := by
    field_simp [show 0 < 1 + (1 / 2 : ℝ) * q by positivity,
      show 0 < 1 + 4 * q by positivity]
    ring
  rw [he]
  apply (div_lt_one hd).mpr
  nlinarith only [hc]

/-- The assumed large product and the true last-pole comparison
give a uniform upper bound on the physical origin and middle pole. -/
theorem directResidual_large_origin_bounds {h r δ u v w : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (h₀ : 31 / 60 < h) (hu : h < u)
    (hv : 0 < v) (hvw : v < w) (hrδ : h ^ 3 ≤ r * δ)
    (htheta : r * δ * u * v * w < 1)
    (hlate : (1 / h - h) * (v * w - 1) > 2 * (v + w)) :
    h < 11 / 20 ∧ v < 4 := by
  let z := Real.sqrt (v * w)
  have hw : 0 < w := hv.trans hvw
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos hv hw)
  have hz₂ : z ^ 2 = v * w := Real.sq_sqrt (mul_nonneg hv.le hw.le)
  have hsum : 2 * z ≤ v + w := by
    have he : (v + w) ^ 2 - (2 * z) ^ 2 = (v - w) ^ 2 := by
      rw [mul_pow, hz₂]
      ring
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [he, sq_nonneg (v - w)]
  have ha : h ^ 4 * (v * w) < 1 := calc
    _ = h ^ 3 * h * (v * w) := by ring
    _ ≤ (r * δ) * h * (v * w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrδ hh.le)
        (mul_nonneg hv.le hw.le)
    _ < r * δ * u * v * w := by
      have hrδpos := (pow_pos hh 3).trans_le hrδ
      nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu hrδpos) (mul_pos hv hw)]
    _ < 1 := htheta
  have hzz : h ^ 2 * z < 1 := by
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, hz₂, one_pow, ← pow_mul]
    norm_num
    exact ha
  have hlate' : (1 / h - h) * (z ^ 2 - 1) > 4 * z := by
    rw [hz₂]
    linarith only [hlate, hsum]
  have hfact : 0 < ((1 - h) * z - (1 + h)) * ((1 + h) * z + (1 - h)) := by
    have he : h * ((1 / h - h) * (z ^ 2 - 1)) = (1 - h ^ 2) * (z ^ 2 - 1) := by
      field_simp [hh.ne']
    have hh' := mul_lt_mul_of_pos_left hlate' hh
    rw [he] at hh'
    nlinarith only [hh']
  have hstrong : 0 < (1 - h) * z - (1 + h) := pos_of_mul_pos_left hfact
    (add_nonneg (mul_nonneg (by positivity) hz.le) (sub_nonneg.mpr hh₁.le))
  have hcubic : h ^ 3 + h ^ 2 + h < 1 := by
    have hh₂ := mul_pos (sq_pos_of_pos hh) hstrong
    have hupper := mul_lt_mul_of_pos_left hzz (sub_pos.mpr hh₁)
    nlinarith only [hh₂, hupper]
  have hmid : v < z := by
    apply (sq_lt_sq₀ hv.le hz.le).mp
    rw [hz₂, pow_two]
    exact mul_lt_mul_of_pos_left hvw hv
  have hvbound : v < 4 := by
    by_contra! hcontra
    have hvz := (mul_lt_mul_of_pos_left hmid (sq_pos_of_pos hh)).trans hzz
    have hhalf : 1 / 2 < h := by linarith only [h₀]
    have hsq : 1 / 4 < h ^ 2 := by
      have h := (sq_lt_sq₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hh.le).mpr hhalf
      norm_num at h
      exact h
    have hproduct := mul_le_mul_of_nonneg_left hcontra (sq_nonneg h)
    nlinarith only [hvz, hsq, hproduct]
  refine ⟨?_, hvbound⟩
  by_contra! hcontra
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (11 / 20 : ℝ)) hcontra 2
  have h₃ := pow_le_pow_left₀ (by norm_num : 0 ≤ (11 / 20 : ℝ)) hcontra 3
  norm_num at h₂ h₃
  linarith only [hcubic, hcontra, h₂, h₃]

/-- A nonnegative quadratic tilt would make the exact missing-width
test negative in the only remaining large-origin range. -/
theorem directResidual_large_tilt_negative {h r δ σ : ℝ}
    (hh : 31 / 60 < h) (hh₁ : h < 11 / 20) (hr : 0 < r) (hrh : r < h)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hprod : h ^ 3 ≤ r * δ)
    (hs : (1 - δ) * σ = δ * ((1 / r - r) - 3 * (1 / h - h)))
    (hwidth : 0 ≤ (1 + δ) ^ 2 - σ ^ 2 -
      δ * ((1 / r - r) ^ 2 - 3 * (1 / h - h) * (1 / r - r) + 3 * (1 / h - h) ^ 2)) :
    σ < 0 := by
  by_contra! hn
  let X := 1 / r - r
  let A := 1 / h - h
  have hh₀ : 0 < h := lt_trans (by norm_num) hh
  have hA : 20 / 11 - 11 / 20 < A := by
    have hi := one_div_lt_one_div_of_lt hh₀ hh₁
    norm_num at hi
    simp only [A, one_div]
    linarith only [hi, hh₁]
  have hAX : 3 * A ≤ X := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hδ
    rw [← hs]
    exact mul_nonneg (sub_nonneg.mpr hδ₁.le) hn
  have hr₄ : r < 1 / 4 := by
    by_contra! hg
    have he := one_div_le_one_div_of_le (by norm_num : 0 < (1 / 4 : ℝ)) hg
    norm_num at he
    simp only [X, one_div] at hAX
    linarith only [hA, hAX, hg, he]
  have hc := directResidualTest_nonneg hδ hδ₁ hs hwidth
  let D := h ^ 3 / r
  have hD : 0 < D := div_pos (pow_pos hh₀ 3) hr
  have hDδ : D ≤ δ := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hprod)
  have hD₁ : D < 1 := hDδ.trans_lt hδ₁
  have hT := (directResidualTest_strictAntiOn X A).antitoneOn
    ⟨hD, hD₁⟩ ⟨hδ, hδ₁⟩ hDδ
  have hnonneg : 0 ≤ directResidualTest X A D := hc.trans hT
  have hterm : 0 ≤ D * (X - 3 * A) ^ 2 / (1 - D) ^ 2 :=
    div_nonneg (mul_nonneg hD.le (sq_nonneg _)) (sq_nonneg _)
  have hprod' : 0 ≤ X * (X - 3 * A) :=
    mul_nonneg (by linarith only [hAX, hA]) (sub_nonneg.mpr hAX)
  have hleft : 3 * A ^ 2 ≤ (1 + D) ^ 2 / D := by
    unfold directResidualTest at hnonneg
    nlinarith only [hnonneg, hterm, hprod']
  have hone : (1 + D) ^ 2 / D = 2 + D + 1 / D := by
    field_simp [hD.ne']
    ring
  have hbound : 1 / D < (1 / 4 : ℝ) * (60 / 31) ^ 3 := by
    have hpow := pow_lt_pow_left₀ (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 31 / 60) hh)
      (by positivity : 0 ≤ 1 / h) (by decide : 3 ≠ 0)
    have he : 1 / D = r * (1 / h) ^ 3 := by
      unfold D
      field_simp [hh₀.ne', hr.ne']
    rw [he]
    have hpow' : (1 / h) ^ 3 < (60 / 31 : ℝ) ^ 3 := by simpa using hpow
    exact (mul_lt_mul_of_pos_right hr₄ (by positivity : 0 < (1 / h) ^ 3)).trans
      (mul_lt_mul_of_pos_left hpow' (by norm_num))
  have hA₂ := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 20 / 11 - 11 / 20)
    (by linarith only [hA])).mpr hA
  rw [hone] at hleft
  norm_num at hbound hA₂
  simp only [one_div] at hleft hbound
  linarith only [hleft, hbound, hA₂, hD₁]

/-- A negative residual tilt cannot give the required early contact
when the first pole exceeds one half and the middle pole is below four. -/
theorem directResidual_signed_factors_bound {q r δ σ u v w : ℝ}
    (hq : 1 < q) (hr : 0 < r) (hru : r < u) (hu : 1 / 2 < u)
    (huq : u < q) (hqv : q < v) (hv : v < 4) (hvw : v < w)
    (hδ : 0 < δ) (hσ : σ < 0)
    (hquad : 0 < q ^ 2 + σ * q + δ) :
    directCayley u q * (-directCayley v q) * (-directCayley w q) *
      directCayley r q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) < 1 := by
  have hq₀ := zero_lt_one.trans hq
  have hu₀ : 0 < u := lt_trans (by norm_num) hu
  have hv₀ := hq₀.trans hqv
  have hw₀ := hv₀.trans hvw
  have posFactor {p : ℝ} (hp : 0 ≤ p) (hpq : p < q) : 0 < directCayley p q :=
    div_pos (sub_pos.mpr hpq)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp hq₀.le))
  have negFactor {p : ℝ} (hp : 0 ≤ p) (hqp : q < p) : 0 < -directCayley p q :=
    neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hqp)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp hq₀.le)))
  have hU := posFactor hu₀.le huq
  have hV := negFactor hv₀.le hqv
  have hW := negFactor hw₀.le (hqv.trans hvw)
  have hR := posFactor hr.le (hru.trans huq)
  have hden : 0 < 1 - σ * q + δ * q ^ 2 := by
    have hn := mul_neg_of_neg_of_pos hσ hq₀
    linarith only [hn, mul_nonneg hδ.le (sq_nonneg q)]
  have hQ : 0 < (q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2) := div_pos hquad hden
  have hQ₂ : (q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2) < q ^ 2 := by
    apply (div_lt_iff₀ hden).mpr
    have hq₄ := pow_lt_pow_left₀ hq zero_le_one (by decide : 4 ≠ 0)
    norm_num at hq₄
    have hpos := add_pos
      (mul_neg_of_pos_of_neg (add_pos (pow_pos hq₀ 3) hq₀) hσ |> neg_pos.mpr)
      (mul_pos hδ (sub_pos.mpr hq₄))
    nlinarith only [hpos]
  have hR₀ : directCayley r q < q := by
    unfold directCayley
    apply (div_lt_iff₀ (show 0 < 1 + r * q by positivity)).mpr
    nlinarith only [mul_pos hr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q))]
  have hW₀ : -directCayley w q < q⁻¹ := by
    unfold directCayley
    rw [← neg_div, div_lt_iff₀ (show 0 < 1 + w * q by positivity)]
    apply (mul_lt_mul_iff_right₀ hq₀).mp
    have he : q * (q⁻¹ * (1 + w * q)) = 1 + w * q := by
      field_simp [hq₀.ne']
    rw [he]
    nlinarith only [sq_pos_of_pos hq₀]
  have hWR : -directCayley w q * directCayley r q < 1 := by
    have h := mul_lt_mul hW₀ hR₀.le hR (inv_nonneg.mpr hq₀.le)
    rwa [inv_mul_cancel₀ hq₀.ne'] at h
  have hU₀ := directCayley_strictAnti (by norm_num : 0 ≤ (1 / 2 : ℝ)) hq₀.le hu
  have hV₀ := neg_lt_neg (directCayley_strictAnti hv₀.le hq₀.le hv)
  have hUV := mul_lt_mul hU₀ hV₀.le hV (hU.trans hU₀).le
  calc
    _ = (directCayley u q * (-directCayley v q) *
        ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2))) *
        (-directCayley w q * directCayley r q) := by ring
    _ ≤ (directCayley (1 / 2) q * (-directCayley 4 q) * q ^ 2) * 1 := by
      apply mul_le_mul _ hWR.le (mul_nonneg hW.le hR.le)
        (mul_nonneg (hUV.le.trans' (mul_nonneg hU.le hV.le)) (sq_nonneg _))
      exact mul_le_mul hUV.le hQ₂.le hQ.le (hUV.le.trans' (mul_nonneg hU.le hV.le))
    _ < 1 := by
      rw [mul_one]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        directCayley_fixed_window hq (hqv.trans hv)

/-- The strict root-product bound on the complete positive residual
branch with the actual early contact and last-pole fee. -/
theorem directResidual_product {h r δ σ u v w q : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hr : 0 < r) (hrh : r < h)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hu : h < u)
    (huq : u < q) (hq : 1 < q) (hqv : q < v) (hvw : v < w)
    (hs : (1 - δ) * σ = δ * ((1 / r - r) - 3 * (1 / h - h)))
    (hwidth : 0 ≤ (1 + δ) ^ 2 - σ ^ 2 -
      δ * ((1 / r - r) ^ 2 - 3 * (1 / h - h) * (1 / r - r) + 3 * (1 / h - h) ^ 2))
    (htheta : r * δ * u * v * w < 1)
    (hlate : (1 / h - h) * (v * w - 1) > 2 * (v + w))
    (hquad : 0 < q ^ 2 + σ * q + δ)
    (hcontact : directCayley u q * (-directCayley v q) * (-directCayley w q) *
      directCayley r q * ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) = 1) :
    r * δ < h ^ 3 := by
  by_cases hsmall : h ^ 2 ≤ 2 - Real.sqrt 3
  · exact directResidual_small_product hh hh₁ hr hrh hδ hδ₁ hsmall hs hwidth
  by_contra! hprod
  have h₃ : Real.sqrt 3 < 2 - (31 / 60 : ℝ) ^ 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h₀ : 31 / 60 < h := by
    apply (sq_lt_sq₀ (by norm_num) hh.le).mp
    linarith only [h₃, lt_of_not_ge hsmall]
  have ⟨h₁, hV⟩ := directResidual_large_origin_bounds hh hh₁ h₀ hu
    (zero_lt_one.trans (hq.trans hqv)) hvw hprod htheta hlate
  have hσ := directResidual_large_tilt_negative h₀ h₁ hr hrh hδ hδ₁ hprod hs hwidth
  have hbound := directResidual_signed_factors_bound hq hr (hrh.trans hu)
    (lt_trans (by norm_num : (1 / 2 : ℝ) < 31 / 60) (h₀.trans hu)) huq hqv hV hvw hδ hσ hquad
  rw [hcontact] at hbound
  exact (lt_irrefl _ hbound)

end SPR.N7
