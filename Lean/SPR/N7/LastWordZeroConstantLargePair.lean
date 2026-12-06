import SPR.N7.LastWordZeroConstantSigns
import SPR.N7.DirectResidualFirstContact

/-!
# A large residual pair cannot supply the same late square contact

In the large branch the reciprocal sheet quadratic has both roots
within the physical origin bound, either as two real roots or as
a conjugate pair. Comparing the two exact factored values suffices.
-/

namespace SPR.N7

/-- Strict positivity of the reciprocal quadratic from its two paired readings. -/
theorem zeroConstant_large_pair_reciprocal {h s d u q : ℝ}
    (hh : 0 < h) (hd : 1 < d) (hu : h < u) (hq : u < q)
    (hh₁ : h < 1) (hW : 2 * d * (h⁻¹ - h) ≤ s * (d - 1))
    (hprod : ∀ x > h, 0 < (x ^ 2 + s * x + d) * (1 - s * x + d * x ^ 2)) :
    (directCayley u q) ^ 2 <
      (1 - s * q + d * q ^ 2) / (q ^ 2 + s * q + d) := by
  have hd₀ := zero_lt_one.trans hd
  have hhq := hu.trans hq
  have hq₀ := hh.trans hhq
  have hu₀ := hh.trans hu
  have hA : 0 < h⁻¹ - h := sub_pos.mpr (hh₁.trans ((one_lt_inv₀ hh).mpr hh₁))
  have hs : 0 < s := pos_of_mul_pos_left ((mul_pos (mul_pos (by norm_num) hd₀) hA).trans_le hW)
    (sub_nonneg.mpr hd.le)
  obtain ⟨hQ, hP⟩ := zeroConstant_residual_products_pos hh hd₀.le hprod hhq
  have hU : 0 < directCayley u q := div_pos (sub_pos.mpr hq) (by positivity)
  by_cases hdisc : 4 * d ≤ s ^ 2
  · let D := √(s ^ 2 - 4 * d)
    let a := (s - D) / (2 * d)
    let b := (s + D) / (2 * d)
    have hD : 0 ≤ D := Real.sqrt_nonneg _
    have hD₂ : D ^ 2 = s ^ 2 - 4 * d := Real.sq_sqrt (sub_nonneg.mpr hdisc)
    have hDs : D < s := (sq_lt_sq₀ hD hs.le).mp (by rw [hD₂]; linarith only [hd₀])
    have ha : 0 < a := div_pos (sub_pos.mpr hDs) (by positivity)
    have hb : 0 < b := div_pos (add_pos_of_pos_of_nonneg hs hD) (by positivity)
    have hsum : a + b = s / d := by unfold a b; ring
    have hp : a * b = 1 / d := by
      unfold a b
      field_simp [hd₀.ne']
      linear_combination -hD₂
    have hf (x : ℝ) : 1 - s * x + d * x ^ 2 = d * (x - a) * (x - b) := by
      have hS : d * (a + b) = s := by rw [hsum, mul_div_cancel₀ _ hd₀.ne']
      have hP : d * (a * b) = 1 := by rw [hp, mul_div_cancel₀ _ hd₀.ne']
      linear_combination x * hS - hP
    have hg (x : ℝ) : x ^ 2 + s * x + d = d * (1 + a * x) * (1 + b * x) := by
      have hS : d * (a + b) = s := by rw [hsum, mul_div_cancel₀ _ hd₀.ne']
      have hP : d * (a * b) = 1 := by rw [hp, mul_div_cancel₀ _ hd₀.ne']
      linear_combination -x * hS - x ^ 2 * hP
    have hha : a ≤ h := by
      by_contra! ha'
      have H := (zeroConstant_residual_products_pos hh hd₀.le hprod ha').2
      rw [hf, sub_self, mul_zero, zero_mul] at H
      exact H.false
    have hhb : b ≤ h := by
      by_contra! hb'
      have H := (zeroConstant_residual_products_pos hh hd₀.le hprod hb').2
      rw [hf, sub_self, mul_zero] at H
      exact H.false
    have h1 := directCayley_strictAnti ha.le hq₀.le (hha.trans_lt hu)
    have h2 := directCayley_strictAnti hb.le hq₀.le (hhb.trans_lt hu)
    calc
      directCayley u q ^ 2 < directCayley a q * directCayley b q := by
        rw [pow_two]; exact mul_lt_mul h1 h2.le hU (hU.trans h1).le
      _ = _ := by
        rw [hf, hg, directCayley, directCayley, div_mul_div_comm]
        field_simp [hd₀.ne', (show 0 < 1 + a * q by positivity).ne',
          (show 0 < 1 + b * q by positivity).ne']
  · have hdisc' : s ^ 2 < 4 * d := lt_of_not_ge hdisc
    let m := √(1 / d)
    have hm : 0 < m := Real.sqrt_pos.2 (one_div_pos.mpr hd₀)
    have hm₂ : m ^ 2 = 1 / d := Real.sq_sqrt (one_div_nonneg.mpr hd₀.le)
    have hdm : d * m ^ 2 = 1 := by rw [hm₂, mul_div_cancel₀ _ hd₀.ne']
    have hs₂ : s < 2 / m := by
      apply (sq_lt_sq₀ hs.le (div_pos (by norm_num) hm).le).mp
      rw [div_pow, hm₂, div_div_eq_mul_div, div_one]
      norm_num
      exact hdisc'
    have hmA : h⁻¹ - h < m⁻¹ - m := by
      have hh := hW.trans_lt (mul_lt_mul_of_pos_right hs₂ (sub_pos.mpr hd))
      have he : 2 / m * (d - 1) = 2 * d * (m⁻¹ - m) := by
        field_simp [hm.ne']
        nlinarith only [hdm]
      rw [he] at hh
      exact lt_of_mul_lt_mul_left hh (mul_pos (by norm_num) hd₀).le
    have hmh : m < h := by
      by_contra! hb
      have hi := (inv_le_inv₀ hm hh).mpr hb
      linarith only [hb, hi, hmA]
    have hC : directCayley u q < directCayley m q :=
      directCayley_strictAnti hm.le hq₀.le (hmh.trans hu)
    have hs' : s / d < 2 * m := by
      apply (div_lt_iff₀ hd₀).mpr
      have he : 2 / m = 2 * m * d := by
        field_simp [hm.ne']
        nlinarith only [hdm]
      exact hs₂.trans_eq he
    have hnum : d * (q - m) ^ 2 ≤ 1 - s * q + d * q ^ 2 := by
      have hs'' := (div_lt_iff₀ hd₀).mp hs'
      nlinarith only [hdm, mul_nonneg (sub_nonneg.mpr hs''.le) hq₀.le]
    have hden : q ^ 2 + s * q + d ≤ d * (1 + m * q) ^ 2 := by
      have hs'' := (div_lt_iff₀ hd₀).mp hs'
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs''.le) hq₀.le,
        congrArg (fun x : ℝ ↦ x * q ^ 2) hdm]
    calc
      _ < directCayley m q ^ 2 := (sq_lt_sq₀ hU.le (hU.trans hC).le).mpr hC
      _ = d * (q - m) ^ 2 / (d * (1 + m * q) ^ 2) := by
        unfold directCayley
        rw [div_pow, mul_div_mul_left _ _ hd₀.ne']
      _ ≤ (1 - s * q + d * q ^ 2) / (q ^ 2 + s * q + d) :=
        div_le_div₀ hP.le hnum hQ hden

end SPR.N7

namespace SPR.N7

/-- The joint positive pair has ordinary constant strictly below
one once the actual first late square contact is used. -/
theorem zeroConstant_pair_lt_one {h s d u v w q : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hu : h < u) (huv : u < v) (hvq : v < q) (hqw : q < w)
    (hd : 0 ≤ d) (hW : 2 * d * (h⁻¹ - h) ≤ s * (d - 1))
    (hprod : ∀ x > h, 0 < (x ^ 2 + s * x + d) * (1 - s * x + d * x ^ 2))
    (hcontact : directCayley h q * directCayley u q *
      ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
        (directCayley v q * (-directCayley w q)) = 1) :
    d < 1 := by
  have hA := sub_pos.mpr (hh₁.trans ((one_lt_inv₀ hh).mpr hh₁))
  by_contra! hdge
  rcases hdge.eq_or_lt with he | hd'
  · subst d
    norm_num at hW
    linarith only [hA, hW]
  have hu₀ := hh.trans hu
  have hv₀ := hu₀.trans huv
  have hq₀ := hv₀.trans hvq
  have hhq := hu.trans (huv.trans hvq)
  let Q := (q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)
  obtain ⟨hnum, hden⟩ := zeroConstant_residual_products_pos hh hd hprod hhq
  have hQ : 0 < Q := div_pos hnum hden
  have hR : 0 < directCayley h q := div_pos (sub_pos.mpr hhq) (by positivity)
  have hU : 0 < directCayley u q := div_pos (sub_pos.mpr (huv.trans hvq)) (by positivity)
  have hV : 0 < directCayley v q := div_pos (sub_pos.mpr hvq) (by positivity)
  have hR' : directCayley h q < q := by
    unfold directCayley
    apply (div_lt_iff₀ (by positivity : 0 < 1 + h * q)).mpr
    nlinarith only [mul_pos hh (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q))]
  obtain ⟨hW₀, hW'⟩ := directCayley_later_bound hq₀ hqw
  have hRW : directCayley h q * (-directCayley w q) < 1 := by
    have hp' := mul_lt_mul hR' hW'.le hW₀ hq₀.le
    rwa [mul_inv_cancel₀ hq₀.ne'] at hp'
  have hVU := directCayley_strictAnti hu₀.le hq₀.le huv
  have hliq := zeroConstant_large_pair_reciprocal hh hd' hu (huv.trans hvq) hh₁ hW hprod
  have hrec : directCayley u q ^ 2 * Q < 1 := by
    have hOne : ((1 - s * q + d * q ^ 2) / (q ^ 2 + s * q + d)) * Q = 1 := by
      unfold Q
      rw [div_mul_div_comm]
      apply (div_eq_iff (mul_pos hnum hden).ne').mpr
      ring
    exact (mul_lt_mul_of_pos_right hliq hQ).trans_eq hOne
  have hUV : (directCayley u q * directCayley v q) * Q < 1 := by
    have hp' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hVU hU) hQ
    rw [← pow_two] at hp'
    exact hp'.trans hrec
  have hfinal :=
    mul_lt_mul hUV hRW.le (mul_pos hR hW₀) (show (0 : ℝ) ≤ 1 by norm_num)
  have hre : ((directCayley u q * directCayley v q) * Q) *
      (directCayley h q * (-directCayley w q)) = 1 := by
    change _ = 1
    linear_combination hcontact
  rw [hre, mul_one] at hfinal
  exact (lt_irrefl _) hfinal

end SPR.N7
