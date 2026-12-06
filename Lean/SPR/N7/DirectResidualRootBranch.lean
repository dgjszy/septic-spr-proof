import SPR.N7.DirectResidualCapExclusion

/-!
# Excluding the large conjugate-root branch from the same five contacts

The late pole fee and the actual first late lower contact determine
the cap. The missing ordinary quadratic coefficient is used on that
same cap, including the exact conjugate constant equal to one.
-/

namespace SPR.N7

/-- The scalar ordinary inequality after the canceled quadratic
coefficient removes the tilt of a conjugate pair above one. -/
theorem directResidual_cap_ordinary_bound {A X d s : ℝ} (hd : 1 < d)
    (hs : (1 - d) * s = d * (X - 3 * A))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 - d * (X ^ 2 - 3 * A * X + 3 * A ^ 2)) :
    X ^ 2 - 3 * A * X + 3 * A ^ 2 + (d / (d - 1) ^ 2) * (X - 3 * A) ^ 2 ≤
      d + d⁻¹ + 2 := by
  have hd₀ := zero_lt_one.trans hd
  have hnd : 1 - d ≠ 0 := (sub_neg.mpr hd).ne
  have hS : s = d * (X - 3 * A) / (1 - d) :=
    (eq_div_iff hnd).mpr ((mul_comm _ _).trans hs)
  have he : s ^ 2 / d = (d / (d - 1) ^ 2) * (X - 3 * A) ^ 2 := by
    rw [hS]
    field_simp [hd₀.ne', hnd, (sub_pos.mpr hd).ne']
    ring
  have hC : (1 + d) ^ 2 / d = d + d⁻¹ + 2 := by field_simp [hd₀.ne']; ring
  have h := div_nonneg hW hd₀.le
  rw [sub_div, sub_div, he, hC, mul_div_cancel_left₀ _ hd₀.ne'] at h
  linarith only [h]

/-- At the exceptional constant one, the same cap contradicts
the ordinary width condition without a division by zero. -/
theorem directResidual_unit_root_cap_impossible {r h s : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hp₁ : r * h < 1)
    (he : r⁻¹ - r = 3 * (h⁻¹ - h))
    (hA₂ : 3 * (h⁻¹ - h) ^ 2 + s ^ 2 ≤ 4)
    (hcap : 16 * (r * h) < (h⁻¹ - h) ^ 2 * (1 - r * h) ^ 2) :
    False := by
  let A := h⁻¹ - h
  let X := r⁻¹ - r
  have hA : A ^ 2 ≤ 4 / 3 := by
    change 3 * A ^ 2 + s ^ 2 ≤ 4 at hA₂
    linarith only [hA₂, sq_nonneg s]
  have hA₀ : A < 5 / 4 := by
    by_contra! h
    have hs := (sq_le_sq₀ (by norm_num : 0 ≤ (5 / 4 : ℝ)) (by linarith only [h])).mpr h
    linarith only [hA, hs]
  have hh₂ : 1 / 2 < h := by
    by_contra! h
    have hinv := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hh).mpr h
    norm_num at hinv
    unfold A at hA₀
    linarith only [h, hinv, hA₀]
  have hr₄ : 1 / 4 < r := by
    by_contra! h
    have hinv := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) hr).mpr h
    norm_num at hinv
    change X = 3 * A at he
    unfold X at he
    linarith only [h, hinv, he, hA₀]
  have hP : 1 / 8 < r * h := by
    have h := mul_lt_mul hr₄ hh₂.le (by norm_num : 0 < (1 / 2 : ℝ)) hr.le
    norm_num at h
    exact h
  have hgap := sub_pos.mpr hp₁
  have hsq : (1 - r * h) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 :=
    (sq_le_sq₀ hgap.le (by norm_num)).mpr (by linarith only [hP])
  have hcapbound := mul_le_mul hA hsq (sq_nonneg (1 - r * h)) (by norm_num : 0 ≤ (4 / 3 : ℝ))
  change 16 * (r * h) < A ^ 2 * (1 - r * h) ^ 2 at hcap
  nlinarith only [hP, hcap, hcapbound]

/-- The ordinary quadratic-width equation and the two true lower-source
readings force the desired conjugate constant strictly below one. -/
theorem directResidual_conjugate_constant_lt_one {r h u v w q s d : ℝ}
    (hr : 0 < r) (hrh : r < h) (hh₁ : h < 1) (hhu : h < u)
    (huv : u < v) (hvq : v < q) (hqw : q < w)
    (hd : 0 < d) (hdisc : s ^ 2 < 4 * d)
    (hprod : r * d * u * v * w < 1)
    (hfee : 2 * (v + w) < (h⁻¹ - h) * (v * w - 1))
    (hs : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h)))
    (hW : 0 ≤ (1 + d) ^ 2 - s ^ 2 -
      d * ((r⁻¹ - r) ^ 2 - 3 * (h⁻¹ - h) * (r⁻¹ - r) + 3 * (h⁻¹ - h) ^ 2))
    (hcontact : directCayley r q * directCayley u q *
      ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
        (directCayley v q * (-directCayley w q)) = 1) :
    d < 1 := by
  let A := h⁻¹ - h
  let X := r⁻¹ - r
  let p := r * h * d
  have hh := hr.trans hrh
  have hA : 0 < A := by
    have hi := (one_lt_inv₀ hh).mpr hh₁
    unfold A
    linarith only [hi, hh₁]
  have hhq := hhu.trans (huv.trans hvq)
  have hq := hh.trans hhq
  have hT : 0 < lastWordCayleyFrequency A q := by
    have hi := lastWordCayleyFrequency_strictMono A hh hq hhq
    have he : lastWordCayleyFrequency A h = 0 := by unfold A lastWordCayleyFrequency; ring
    rwa [he] at hi
  have hN : 0 < q ^ 2 + s * q + d := by
    nlinarith only [hdisc, sq_nonneg (2 * q + s)]
  have hD := directResidual_quadratic_den_pos hd hdisc q
  have hpdef : p = r * d * h := by unfold p; ring
  obtain ⟨hp, hp₁, hn, hcap⟩ := directResidual_cap_readout hA hr hrh hhu huv hvq hqw
    hd hpdef hT hprod hfee hN hD hcontact
  have hquad := directCap_numerator_discriminant hp hn
  by_contra! hnot
  rcases hnot.eq_or_lt with he | hgt
  · subst d
    change (1 - 1 : ℝ) * s = 1 * (X - 3 * A) at hs
    have hX : X = 3 * A := by linarith only [hs]
    change 0 ≤ (1 + 1) ^ 2 - s ^ 2 - 1 * (X ^ 2 - 3 * A * X + 3 * A ^ 2) at hW
    rw [hX] at hW
    have hA' : 3 * A ^ 2 + s ^ 2 ≤ 4 := by nlinarith only [hW]
    have hp' : p = r * h := mul_one _
    rw [hp'] at hp₁ hquad
    exact directResidual_unit_root_cap_impossible hr hh hp₁ hX hA' hquad
  · have hE := directResidual_cap_ordinary_bound hgt hs hW
    have hdis := directCap_discriminant_nonneg hr hh hgt hE
    have hp' : p = d * (r * h) := by unfold p; ring
    rw [← hp'] at hdis
    have hp₅ := directCap_parameter_gt hgt (mul_pos hr hh) hp hp₁ hp' hdis hE hquad
    exact directResidual_cap_impossible hr hh hd hdisc hA hp₅ hp₁ hq hs hn hcap

end SPR.N7
