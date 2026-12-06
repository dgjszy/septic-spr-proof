import SPR.N7.DirectResidualLargeOrigin
import SPR.N7.LastWordCayleyLift

/-!
# The common late cap from the physical lower-source reading

The two last actual pole heights give one strict sum bound.
Keeping the same three reference factors and replacing only
their product by its upper bound gives the exact positive cap.
-/

namespace SPR.N7

/-- The ratio of the actual late amplitudes imposes one strict
inequality on the same two positive sheet parameters. -/
theorem directResidual_late_pole_fee {A v w : ℝ} (hv : 0 < v) (hvw : v < w)
    (htv : 0 < lastWordCayleyFrequency A v) (htw : 0 < lastWordCayleyFrequency A w)
    (hfee : (v + v⁻¹) / lastWordCayleyFrequency A v <
      (w + w⁻¹) / lastWordCayleyFrequency A w) :
    2 * (v + w) < A * (v * w - 1) := by
  have hw := hv.trans hvw
  have h := (div_lt_div_iff₀ htv htw).mp hfee
  have hh := mul_pos (mul_pos hv hw) (sub_pos.mpr hvw)
  have he : v * w * ((w + w⁻¹) * lastWordCayleyFrequency A v -
      (v + v⁻¹) * lastWordCayleyFrequency A w) =
      (w - v) * (A * (v * w - 1) - 2 * (v + w)) := by
    unfold lastWordCayleyFrequency
    field_simp [hv.ne', hw.ne']
    ring
  have hh' := mul_pos (mul_pos hv hw) (sub_pos.mpr h)
  rw [he] at hh'
  exact sub_pos.mp (pos_of_mul_pos_right hh' (sub_nonneg.mpr hvw.le))

/-- The exact ratio of the two late signed reference factors. -/
noncomputable def directCapTwoPoleFraction (q m S : ℝ) : ℝ :=
  (-q ^ 2 + S * q - m) / (1 + S * q + m * q ^ 2)

/-- The late signed factor agreement has this elementary fraction. -/
theorem directCapTwoPoleFraction_eq {q v w : ℝ} (hq : 0 < q) (hv : 0 < v) (hw : 0 < w) :
    directCayley v q * (-directCayley w q) = directCapTwoPoleFraction q (v * w) (v + w) := by
  unfold directCayley directCapTwoPoleFraction
  have ht : 0 < 1 + (v + w) * q + v * w * q ^ 2 := by positivity
  field_simp [ht.ne', show (1 + v * q) ≠ 0 by positivity, show (1 + w * q) ≠ 0 by positivity]
  ring

/-- At a fixed positive pole product the fraction increases strictly with
their sum. The second comparison uses the same exact sum bound. -/
theorem directCapTwoPoleFraction_sum_mono {q m S S' : ℝ}
    (hq : 0 < q) (hm : 0 < m) (hS : 0 < S) (hlt : S < S') :
    directCapTwoPoleFraction q m S < directCapTwoPoleFraction q m S' := by
  have hS' := hS.trans hlt
  have hd : 0 < 1 + S * q + m * q ^ 2 := by positivity
  have hd' : 0 < 1 + S' * q + m * q ^ 2 := by positivity
  unfold directCapTwoPoleFraction
  apply (div_lt_div_iff₀ hd hd').mpr
  nlinarith only [mul_pos (mul_pos hq (sub_pos.mpr hlt))
    (mul_pos (add_pos zero_lt_one (sq_pos_of_pos hq)) (add_pos zero_lt_one hm))]

/-- At the exact physical sum bound, the fraction increases with
the pole product whenever the original squared frequency is positive. -/
theorem directCapTwoPoleFraction_product_mono {q A m m' : ℝ}
    (hq : 0 < q) (hA : 0 < A) (hm : 1 < m) (hmm : m < m')
    (ht : 0 < lastWordCayleyFrequency A q) :
    directCapTwoPoleFraction q m (A * (m - 1) / 2) <
      directCapTwoPoleFraction q m' (A * (m' - 1) / 2) := by
  have hm' := hm.trans hmm
  have hS : 0 < A * (m - 1) / 2 := div_pos (mul_pos hA (sub_pos.mpr hm)) (by norm_num)
  have hS' : 0 < A * (m' - 1) / 2 := div_pos (mul_pos hA (sub_pos.mpr hm')) (by norm_num)
  have hd : 0 < 1 + (A * (m - 1) / 2) * q + m * q ^ 2 := by positivity [zero_lt_one.trans hm]
  have hd' : 0 < 1 + (A * (m' - 1) / 2) * q + m' * q ^ 2 := by positivity [zero_lt_one.trans hm']
  have hqT : q ^ 2 + A * q - 1 = q * lastWordCayleyFrequency A q := by
    unfold lastWordCayleyFrequency
    field_simp [hq.ne']
    ring
  have ht' : 0 < q ^ 2 + A * q - 1 := by
    rw [hqT]
    exact mul_pos hq ht
  unfold directCapTwoPoleFraction
  apply (div_lt_div_iff₀ hd hd').mpr
  nlinarith only [mul_pos (mul_pos (sub_pos.mpr hmm) (add_pos zero_lt_one (sq_pos_of_pos hq))) ht']

/-- The numerator of the true upper cap on the late window. -/
noncomputable def directCapNumerator (A p q : ℝ) : ℝ :=
  A * (1 - p) * q - 2 * p * q ^ 2 - 2

/-- The strictly positive denominator of the same cap. -/
noncomputable def directCapDenominator (A p q : ℝ) : ℝ :=
  A * (1 - p) * q + 2 * q ^ 2 + 2 * p

/-- Substituting the strict product upper bound gives the exact cap ratio. -/
theorem directCap_fraction_inv_product {q A p : ℝ}
    (hq : 0 < q) (hA : 0 < A) (hp : 0 < p) (hp₁ : p < 1) :
    directCapTwoPoleFraction q p⁻¹ (A * (p⁻¹ - 1) / 2) =
      directCapNumerator A p q / directCapDenominator A p q := by
  have hd : 0 < directCapDenominator A p q := by
    unfold directCapDenominator
    exact add_pos (add_pos (mul_pos (mul_pos hA (sub_pos.mpr hp₁)) hq)
      (mul_pos (by norm_num) (sq_pos_of_pos hq))) (mul_pos (by norm_num) hp)
  have hinv : 0 < p⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hp).mpr hp₁)
  have hraw : 0 < 1 + (A * (p⁻¹ - 1) / 2) * q + p⁻¹ * q ^ 2 := by positivity
  unfold directCapDenominator at hd
  unfold directCapTwoPoleFraction directCapNumerator directCapDenominator
  field_simp [hp.ne', hd.ne', hraw.ne']
  ring

/-- The strictly positive late cap automatically gives its discriminant bound. -/
theorem directCap_numerator_discriminant {A p q : ℝ} (hp : 0 < p)
    (hn : 0 < directCapNumerator A p q) : 16 * p < A ^ 2 * (1 - p) ^ 2 := by
  have hsq := sq_nonneg (4 * p * q - A * (1 - p))
  unfold directCapNumerator at hn
  have hmul := mul_pos (mul_pos (by norm_num : 0 < (8 : ℝ)) hp) hn
  nlinarith only [hsq, hmul]


/-- One true late contact and the same late pole fee force a
strict positive cap reading and its exact discriminant. -/
theorem directResidual_cap_readout {A p q r h u v w σ δ : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hhh : r < h) (hhu : h < u)
    (huv : u < v) (hvq : v < q) (hqw : q < w)
    (hδ : 0 < δ) (hp : p = r * δ * h) (hT : 0 < lastWordCayleyFrequency A q)
    (hprod : r * δ * u * v * w < 1)
    (hfee : 2 * (v + w) < A * (v * w - 1))
    (hN : 0 < q ^ 2 + σ * q + δ) (hD : 0 < 1 - σ * q + δ * q ^ 2)
    (hcontact : directCayley r q * directCayley u q *
      ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) *
        (directCayley v q * (-directCayley w q)) = 1) :
    0 < p ∧ p < 1 ∧ 0 < directCapNumerator A p q ∧
      1 < directCayley r q * directCayley h q *
        ((q ^ 2 + σ * q + δ) / (1 - σ * q + δ * q ^ 2)) *
          (directCapNumerator A p q / directCapDenominator A p q) := by
  let m := v * w
  have hh := hr.trans hhh
  have hu := hh.trans hhu
  have hv := hu.trans huv
  have hq := hv.trans hvq
  have hw := hq.trans hqw
  have hm : 1 < m := by
    apply sub_pos.mp
    exact pos_of_mul_pos_right ((by positivity : 0 < 2 * (v + w)).trans hfee) hA.le
  have hp₀ : 0 < p := by rw [hp]; positivity
  have hpM : p * m < 1 := by
    rw [hp]
    have ht := mul_lt_mul_of_pos_left hhu (mul_pos hr hδ)
    exact (mul_lt_mul_of_pos_right ht (mul_pos hv hw)).trans (by simpa only [m, mul_assoc] using hprod)
  have hp₁ : p < 1 := by
    have hh := mul_lt_mul_of_pos_left hm hp₀
    simpa only [mul_one] using hh.trans hpM
  have hmInv : m < p⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hp₀).mpr (by simpa only [mul_comm] using hpM)
  have hs : v + w < A * (m - 1) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    change (v + w) * 2 < A * (v * w - 1)
    linarith only [hfee]
  have hfrac := directCapTwoPoleFraction_sum_mono hq (zero_lt_one.trans hm)
    (add_pos hv hw) hs
  have hfrac' := directCapTwoPoleFraction_product_mono hq hA hm hmInv hT
  have hF := hfrac.trans hfrac'
  rw [directCap_fraction_inv_product hq hA hp₀ hp₁, ← directCapTwoPoleFraction_eq hq hv hw] at hF
  have hsign (x : ℝ) (hx : 0 < x) (hxq : x < q) : 0 < directCayley x q :=
    div_pos (sub_pos.mpr hxq) (add_pos zero_lt_one (mul_pos hx hq))
  have hlateV := hsign v hv hvq
  have hlateW : 0 < -directCayley w q :=
    neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hqw) (add_pos zero_lt_one (mul_pos hw hq)))
  have hcap := (mul_pos hlateV hlateW).trans hF
  have hden : 0 < directCapDenominator A p q := by
    unfold directCapDenominator
    have hgap := sub_pos.mpr hp₁
    positivity
  have hn : 0 < directCapNumerator A p q := by
    exact (div_pos_iff_of_pos_right hden).mp hcap
  have hvar := directCayley_strictAnti hh.le hq.le hhu
  have hR := hsign r hr (hhh.trans (hhu.trans (huv.trans hvq)))
  have hU := hsign u hu (huv.trans hvq)
  have hH := hsign h hh (hhu.trans (huv.trans hvq))
  have hquad := div_pos hN hD
  have hmul := mul_lt_mul_of_pos_left hvar hR
  have hmul' := mul_lt_mul_of_pos_right hmul hquad
  have hres := mul_lt_mul hmul' hF.le (mul_pos hlateV hlateW) (by positivity)
  rw [hcontact] at hres
  exact ⟨hp₀, hp₁, hn, hres⟩

end SPR.N7
