import SPR.N7.EndpointCertificate.ZeroEndRatio

/-!
# The genuine small terminal window satisfies the closed price bounds

The two late offsets bound the same final reference parameter.
The first actual height keeps the ordinary width restriction.
Together they place the original terminal comparison in the verified
closed domain, including any vanishing ordinary width coordinate.
-/

namespace SPR.N7

/-- The first actual height gives the exact scaled ordinary constraint. -/
theorem originLast_firstHeight_width_readout {h c k w M : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hw : 0 < w)
    (hM : 2 * M = w / h - (1 - 2 * c) * (1 / k + c * k) / c - h / (c * w))
    (hfirst : 2 * c * k < M) :
    let t := k ^ 2
    let W := k * w
    h * (1 - 2 * c) * (1 + c * t) + 4 * h * c ^ 2 * t + h ^ 2 * t / W < c * W := by
  have hm : 0 < 2 * c * h * k := by positivity
  have hScaled := mul_lt_mul_of_pos_right hfirst hm
  dsimp only
  have he : 2 * M * c * h * k =
      c * (k * w) - h * (1 - 2 * c) * (1 + c * k ^ 2) - h ^ 2 * k ^ 2 / (k * w) := by
    rw [hM]
    field_simp [hh.ne', hc.ne', hk.ne', hw.ne']
  linarith only [he, hScaled]

/-- A positive cutoff on the common width and height cannot coexist
with a first pole proportion at most one fourth. -/
theorem originLast_c_gt_quarter {c h t W : ℝ}
    (hc : 0 ≤ c) (hh : h = 1 - c) (ht : 0 < t) (hW₀ : 0 < W)
    (hW : W < 1 + (5 / 2) * t)
    (hsmall : t < c / (2 * h ^ 2) ∨ t < 4 / (25 * h))
    (hheight : h * (1 - 2 * c) * (1 + c * t) + 4 * h * c ^ 2 * t +
      h ^ 2 * t / W < c * W) :
    1 / 4 < c := by
  by_contra! hc₁
  have hh₃ : (3 / 4 : ℝ) ≤ h := by linarith only [hh, hc₁]
  have hh₀ : 0 < h := lt_of_lt_of_le (by norm_num) hh₃
  have ht₂ : t < 2 / 9 := by
    rcases hsmall with ht' | ht'
    · refine ht'.trans_le ((div_le_iff₀ (by positivity : 0 < 2 * h ^ 2)).mpr ?_)
      have hs := (sq_le_sq₀ (by norm_num : 0 ≤ (3 / 4 : ℝ)) hh₀.le).mpr hh₃
      linarith only [hc₁, hs]
    · refine ht'.trans_le ((div_le_iff₀ (by positivity : 0 < 25 * h)).mpr ?_)
      linarith only [hh₃]
  have hW' : W < 14 / 9 := by linarith only [hW, ht₂]
  have hfrac : (9 / 14 : ℝ) * (h ^ 2 * t) ≤ h ^ 2 * t / W := by
    have hi : (9 / 14 : ℝ) ≤ W⁻¹ := by
      have hu := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 14 / 9) hW₀).mpr hW'.le
      norm_num at hu ⊢
      exact hu
    calc
      _ = (h ^ 2 * t) * (9 / 14) := mul_comm _ _
      _ ≤ (h ^ 2 * t) * W⁻¹ := mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg h) ht.le)
      _ = _ := (div_eq_mul_inv _ _).symm
  have hWc := mul_le_mul_of_nonneg_left hW.le hc
  have hbase : c < h * (1 - 2 * c) := by
    have hp := mul_le_mul hh₃ (show (1 / 2 : ℝ) ≤ 1 - 2 * c by linarith only [hc₁])
      (by norm_num) hh₀.le
    linarith only [hc₁, hp]
  have hcoef : 0 <
      h * c * (1 + 2 * c) + (9 / 14) * h ^ 2 - (5 / 2) * c := by
    let u := 1 / 4 - c
    have hu : 0 ≤ u := sub_nonneg.mpr hc₁
    have he : h * c * (1 + 2 * c) + (9 / 14) * h ^ 2 - (5 / 2) * c =
        (1 / 4 + (131 / 4) * u + 2 * u ^ 2 + 28 * u ^ 3) / 14 := by
      unfold u
      rw [hh]
      ring
    rw [he]
    positivity
  have hmargin := mul_pos hcoef ht
  linarith only [hbase, hmargin, hfrac, hWc, hheight]

/-- The actual two remaining normalized bounds and the first height
place the parameters in the exact closed terminal price domain. -/
theorem originLast_region_of_height {c k W ℓ : ℝ}
    (hc : c ∈ Set.Icc 0 (3 / 4)) (hk : 0 < k) (hℓ : 0 ≤ ℓ) (hℓ₂ : ℓ ^ 2 ≤ 1 / 2)
    (hBelowR : 3 * (1 - c) * k ^ 2 ≤ 1) (hBelowV : (1 + c) * k ^ 2 ≤ 1)
    (hSmall : k ^ 2 < c / (2 * (1 - c) ^ 2) ∨ k ^ 2 < 4 / (25 * (1 - c)))
    (hW₀ : 0 < W) (hW : W < 1 + (5 / 2) * k ^ 2)
    (hHeight : (1 - c) * (1 - 2 * c) * (1 + c * k ^ 2) +
      4 * (1 - c) * c ^ 2 * k ^ 2 + (1 - c) ^ 2 * k ^ 2 / W < c * W) :
    k ∈ Set.Icc 0 (5 / 6) ∧ c ∈ Set.Icc (k / 2) (3 / 4) ∧ ℓ ∈ Set.Icc 0 (5 / 7) := by
  let h := 1 - c
  have ht : 0 < k ^ 2 := sq_pos_of_pos hk
  have hc₁ := originLast_c_gt_quarter (h := h) hc.1 rfl ht hW₀ hW hSmall hHeight
  have hh : 0 < h := by unfold h; linarith only [hc.2]
  have hgood : k ^ 2 ≤ c / (2 * h ^ 2) := by
    rcases hSmall with hSmall | hOther
    · exact hSmall.le
    · change k ^ 2 < 4 / (25 * h) at hOther
      refine hOther.le.trans ?_
      apply (div_le_div_iff₀ (by positivity : 0 < 25 * h) (by positivity : 0 < 2 * h ^ 2)).mpr
      have hp : 8 * h ≤ 25 * c := by unfold h; linarith only [hc₁]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hh.le]
  have hw := (le_div_iff₀ (by positivity : 0 < 2 * h ^ 2)).mp hgood
  apply EndpointCertificate.zeroEnd_region_of_late_bounds ⟨hc₁.le, hc.2⟩ hk.le hℓ hℓ₂ hBelowR hBelowV
  simpa only [mul_comm (k ^ 2)] using hw

end SPR.N7

namespace SPR.N7

/-- The same two early root bounds control the normalized sum of
the first two reference parameters, including the smaller-c region. -/
theorem originLast_normalized_middle_sum {h c V N k : ℝ}
    (hh : h = 1 - c) (hc : 0 ≤ c) (hk : 0 < k)
    (hN : N / k = V ^ 2 + c) (hV₁ : 1 + c < V ^ 2) (hV₃ : 3 * h < V ^ 2)
    (hV₆ : 3 / 4 < h → 6 * h < V ^ 2) :
    2 * k < N ∧ (6 * h - 2) * k ≤ N := by
  constructor
  · apply (lt_div_iff₀ hk).mp
    linarith only [hN, hh, hV₁, hV₃]
  · apply (le_div_iff₀ hk).mp
    by_cases hh₁ : h ≤ 3 / 4
    · linarith only [hN, hh, hV₃, hh₁]
    · linarith only [hN, hc, hV₆ (lt_of_not_ge hh₁)]

/-- The same filled cubic distance and head bound force the
first pole proportion below three fourths. -/
theorem originLast_c_lt_three_quarters {c h N V w : ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hcH : h = 1 - c)
    (hV : 0 < V) (hVw : V < w) (hNw : N < w)
    (hprice : c * (2 * c - 1) * w < h * N + h * (h + 2 * c ^ 2) / w - 8 * c ^ 2 * h / V) :
    c < 3 / 4 := by
  by_cases hc₁ : c < 1 / 3
  · linarith only [hc₁]
  have hc₃ := le_of_not_gt hc₁
  have hw := hV.trans hVw
  have hc₂ : h + 2 * c ^ 2 ≤ 8 * c ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ 3 * c - 1 by linarith only [hc₃])
      (show 0 ≤ 2 * c + 1 by positivity)
    nlinarith only [hp, hcH]
  have hterm : h * (h + 2 * c ^ 2) / w ≤ 8 * c ^ 2 * h / V := by
    calc
      _ ≤ h * (8 * c ^ 2) / w := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂ hh.le) hw.le
      _ ≤ h * (8 * c ^ 2) / V := div_le_div_of_nonneg_left (by positivity) hV hVw.le
      _ = _ := by ring
  have hfee : c * (2 * c - 1) * w < h * w := by
    have h := mul_lt_mul_of_pos_left hNw hh
    linarith only [hprice, hterm, h]
  have he := lt_of_mul_lt_mul_right hfee hw.le
  have hc₂' : 2 * c ^ 2 < 1 := by linarith only [he, hcH]
  by_contra! hn
  have hq := (sq_le_sq₀ (by norm_num : 0 ≤ (3 / 4 : ℝ)) hc).mpr hn
  nlinarith only [hc₂', hq]

end SPR.N7
