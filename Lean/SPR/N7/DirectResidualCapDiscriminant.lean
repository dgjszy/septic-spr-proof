import Mathlib.Tactic

/-!
# Exact ordinary-width discriminant in the large conjugate branch

The same positive cap imposes a necessary region for the physical
origin parameter. Completing the square and checking the small
polynomial discriminant restrict the joint cap parameter.
-/

namespace SPR.N7

/-- The exact ordinary discriminant after removing positive factors. -/
noncomputable def directCapDiscriminant (p v : ℝ) : ℝ :=
  (1 + 6 * p - 3 * p ^ 2) * v ^ 4 + 16 * p * v ^ 3 +
    (6 * p ^ 3 + 12 * p ^ 2 + 6 * p) * v ^ 2 + 16 * p ^ 3 * v +
    p ^ 4 + 6 * p ^ 3 - 3 * p ^ 2

/-- All nonconstant ordinary coefficients increase throughout the
needed range of the joint cap parameter. -/
theorem directCapDiscriminant_mono {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1 / 5) :
    MonotoneOn (directCapDiscriminant p) (Set.Ici 0) := by
  intro v hv w hw hvw
  have hp₂ : 0 ≤ 6 * p - 3 * p ^ 2 := by
    have he := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hp.le)
      (show 0 ≤ 2 - p by linarith only [hp₁])
    nlinarith only [he]
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvw 4)
    (show 0 ≤ 1 + 6 * p - 3 * p ^ 2 by linarith only [hp₂])
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvw 3)
    (show 0 ≤ 16 * p by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvw 2)
    (show 0 ≤ 6 * p ^ 3 + 12 * p ^ 2 + 6 * p by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hvw (show 0 ≤ 16 * p ^ 3 by positivity)
  unfold directCapDiscriminant
  linarith only [h₄, h₃, h₂, h₁]

/-- The cap's ordinary discriminant is negative in the first small
parameter range even at its largest available ordinate. -/
theorem directCapDiscriminant_diag_neg {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1 / 8) :
    directCapDiscriminant p p < 0 := by
  have hp₂ : p ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hp₁ _
  have h₁ : p ^ 2 - 6 * p - 3 < 0 := by linarith only [hp₂, hp]
  have h₂ : 3 * p ^ 2 + 6 * p - 1 < 0 := by linarith only [hp₂, hp₁]
  have he : directCapDiscriminant p p =
      -p ^ 2 * (p ^ 2 - 6 * p - 3) * (3 * p ^ 2 + 6 * p - 1) := by
    unfold directCapDiscriminant
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hp)) h₁) h₂

/-- The second small range is also incompatible with a real
ordinary width when its ordinate is at most half the cap parameter. -/
theorem directCapDiscriminant_half_neg {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1 / 5) :
    directCapDiscriminant p (p / 2) < 0 := by
  have hp₂ : p ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hp₁ _
  have hp₃ : p ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hp.le hp₁ _
  have h : 0 < p ^ 4 - 10 * p ^ 3 - 75 * p ^ 2 - 40 * p + 16 := by
    linarith only [pow_nonneg hp.le 4, hp₃, hp₂, hp₁]
  have he : directCapDiscriminant p (p / 2) =
      -(3 * p ^ 2) / 16 * (p ^ 4 - 10 * p ^ 3 - 75 * p ^ 2 - 40 * p + 16) := by
    unfold directCapDiscriminant
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num) (sq_pos_of_pos hp))) (by norm_num)) h

/-- Completion of the ordinary width square controls the physical origin. -/
theorem directCap_origin_square_le {A X η d : ℝ} (hd : 1 < d)
    (hη : η = d / (d - 1) ^ 2)
    (hE : X ^ 2 - 3 * A * X + 3 * A ^ 2 + η * (X - 3 * A) ^ 2 ≤ d + d⁻¹ + 2) :
    A ^ 2 ≤ (4 / 3) * (d + d⁻¹ - 1) := by
  have hd₀ := zero_lt_one.trans hd
  have hden := sub_pos.mpr hd
  have hp : 0 < η := by rw [hη]; exact div_pos hd₀ (sq_pos_of_pos hden)
  have hmul := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4 * (1 + η) by positivity)
  have hsq := sq_nonneg (2 * (1 + η) * X - 3 * (1 + 2 * η) * A)
  have he : 4 * (1 + η) * (d + d⁻¹ + 2) =
      3 * (1 + 4 * η) * ((4 / 3) * (d + d⁻¹ - 1)) := by
    rw [hη]
    field_simp [hd₀.ne', hden.ne']
    ring
  rw [he] at hmul
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * (1 + 4 * η))
  nlinarith only [hmul, hsq]

/-- The necessary lower cap inequality is already too large for
the ordinary origin bound when the normalized quadratic lies below two. -/
theorem directCap_origin_contradiction {A d p : ℝ} (hd₁ : 1 < d) (hd₂ : d < 2)
    (hp : 1 / 8 < p) (hp₁ : p < 1)
    (hA : A ^ 2 ≤ (4 / 3) * (d + d⁻¹ - 1))
    (hcap : 16 * p < A ^ 2 * (1 - p) ^ 2) : False := by
  have hd : 0 < d := zero_lt_one.trans hd₁
  have hsum : d + d⁻¹ < 5 / 2 := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [add_mul, inv_mul_cancel₀ hd.ne']
    nlinarith only [mul_pos (sub_pos.mpr hd₂) (show 0 < d - 1 / 2 by linarith only [hd₁])]
  have hA₂ : A ^ 2 < 2 := by linarith only [hA, hsum]
  have hgap := sub_pos.mpr hp₁
  have hgap₂ : (1 - p) ^ 2 < (7 / 8 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hgap.le (by norm_num)).mpr (by linarith only [hp])
  have hu := mul_lt_mul hA₂ hgap₂.le (sq_pos_of_pos hgap) (by norm_num : 0 ≤ (2 : ℝ))
  nlinarith only [hu, hcap, hp]

/-- Ordinary discriminant and true cap jointly force the strict
lower bound on the cap parameter. -/
theorem directCap_parameter_gt {A X d p v : ℝ} (hd : 1 < d)
    (hv : 0 < v) (hp : 0 < p) (hp₁ : p < 1) (hpv : p = d * v)
    (hdisc : 0 ≤ directCapDiscriminant p v)
    (hE : X ^ 2 - 3 * A * X + 3 * A ^ 2 + (d / (d - 1) ^ 2) * (X - 3 * A) ^ 2 ≤
      d + d⁻¹ + 2)
    (hcap : 16 * p < A ^ 2 * (1 - p) ^ 2) : 1 / 5 < p := by
  by_contra! hp₅
  have hm := directCapDiscriminant_mono hp hp₅
  have hvp : v < p := by rw [hpv]; nlinarith only [mul_pos (sub_pos.mpr hd) hv]
  have hp₈ : 1 / 8 < p := by
    by_contra! he
    exact (directCapDiscriminant_diag_neg hp he).not_ge (hdisc.trans (hm hv.le hp.le hvp.le))
  have hd₂ : d < 2 := by
    by_contra! he
    have hv₂ : v ≤ p / 2 := by
      rw [le_div_iff₀ (by norm_num : 0 < (2 : ℝ)), hpv]
      simpa only [mul_comm v 2] using mul_le_mul_of_nonneg_right he hv.le
    exact (directCapDiscriminant_half_neg hp hp₅).not_ge
      (hdisc.trans (hm hv.le (div_nonneg hp.le (by norm_num)) hv₂))
  exact directCap_origin_contradiction hd hd₂ hp₈ hp₁
    (directCap_origin_square_le hd rfl hE) hcap

end SPR.N7
