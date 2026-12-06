import SPR.N7.LastWordShortWindowPrice

/-!
# The short-window price is bounded at the fixed endpoint

The three factors of the same secant cost, normalized by the
strict early-root margin, are nondecreasing as the late contact
moves right within the reference window.
-/

namespace SPR.N7

/-- Moving the late contact right increases the ratio that uses the
same two early reference poles and the same amplitude ratio. -/
theorem lastWord_short_shape_mono {x y d N r : ℝ}
    (hxy : x < y) (hyd : y < d) (hdN : d ≤ N) (hr : 0 < r) :
    let b (t : ℝ) := √(r * ((t - y) / (t - x)))
    0 < b d ∧ b d ≤ b N ∧ (d - y) / b d ≤ (N - y) / b N := by
  let b (t : ℝ) := √(r * ((t - y) / (t - x)))
  have hyN := hyd.trans_le hdN
  have hxd := hxy.trans hyd
  have hxN := hxy.trans hyN
  have hb {t : ℝ} (ht : y < t) : 0 < b t :=
    Real.sqrt_pos.mpr (mul_pos hr (div_pos (sub_pos.mpr ht) (sub_pos.mpr (hxy.trans ht))))
  refine ⟨hb hyd, ?_, ?_⟩
  · apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply (div_le_div_iff₀ (sub_pos.mpr hxd) (sub_pos.mpr hxN)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdN) (sub_pos.mpr hxy).le]
  have he {t : ℝ} (ht : y < t) : ((t - y) / b t) ^ 2 = (t - y) * (t - x) / r := by
    rw [div_pow, show b t ^ 2 = r * ((t - y) / (t - x)) from
      Real.sq_sqrt (mul_pos hr (div_pos (sub_pos.mpr ht) (sub_pos.mpr (hxy.trans ht)))).le]
    field_simp [hr.ne', (sub_pos.mpr ht).ne', (sub_pos.mpr (hxy.trans ht)).ne']
  apply (sq_le_sq₀ (div_pos (sub_pos.mpr hyd) (hb hyd)).le
    (div_pos (sub_pos.mpr hyN) (hb hyN)).le).mp
  rw [he hyd, he hyN]
  exact div_le_div_of_nonneg_right (mul_le_mul (sub_le_sub_right hdN _) (sub_le_sub_right hdN _)
    (sub_pos.mpr hxd).le (sub_pos.mpr hyN).le) hr.le

/-- The exact affine distance comparison also permits a negative
slope, provided the two readouts stay strictly positive. -/
theorem lastWord_short_affine_ratio_mono {x d N S m : ℝ}
    (hxd : x < d) (hdN : d ≤ N) (hS : 0 < S)
    (hLd : 0 < S + m * (d - x)) (hLN : 0 < S + m * (N - x)) :
    (d - x) / (S + m * (d - x)) ≤ (N - x) / (S + m * (N - x)) := by
  apply (div_le_div_iff₀ hLd hLN).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hdN) hS.le]

/-- The normalized fee on the whole physical late window is bounded
by its cost at the sum of the early parameters. -/
theorem lastWord_short_fee_endpoint {x y d N r S m j C : ℝ}
    (hxy : x < y) (hyd : y < d) (hdN : d ≤ N) (hr : 0 < r) (hS : 0 < S) (hj : 0 ≤ j)
    (hLd : 0 < S + m * (d - x)) (hLN : 0 < S + m * (N - x)) :
    let b (t : ℝ) := √(r * ((t - y) / (t - x)))
    j * (N - x) * (N - y) / (S + m * (N - x)) < C * b N / (1 + b N) ^ 2 →
      j * (d - x) * (d - y) / (S + m * (d - x)) < C * b d / (1 + b d) ^ 2 := by
  let b (t : ℝ) := √(r * ((t - y) / (t - x)))
  let L (t : ℝ) := S + m * (t - x)
  let J (t : ℝ) := j * (t - x) * (t - y) / L t
  let A (t : ℝ) := b t / (1 + b t) ^ 2
  change J N < C * b N / (1 + b N) ^ 2 → J d < C * b d / (1 + b d) ^ 2
  simp only [mul_div_assoc]
  intro hN
  obtain ⟨hb, hbM, hrM⟩ := lastWord_short_shape_mono hxy hyd hdN hr
  change 0 < b d at hb
  change b d ≤ b N at hbM
  have hbN := hb.trans_le hbM
  have hAff := lastWord_short_affine_ratio_mono (hxy.trans hyd) hdN hS hLd hLN
  have hPow : (1 + b d) ^ 2 ≤ (1 + b N) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hbM])
  have hP₁ := mul_le_mul hAff hrM
    (div_pos (sub_pos.mpr hyd) hb).le (div_pos (sub_pos.mpr (hxy.trans (hyd.trans_le hdN))) hLN).le
  have hP₂ := mul_le_mul hP₁ hPow (sq_nonneg _) (mul_nonneg
    (div_pos (sub_pos.mpr (hxy.trans (hyd.trans_le hdN))) hLN).le
    (div_pos (sub_pos.mpr (hyd.trans_le hdN)) hbN).le)
  have hJ {t : ℝ} (hL : 0 < L t) (hb₀ : 0 < b t) :
      J t / A t = j * (((t - x) / L t) * ((t - y) / b t) * (1 + b t) ^ 2) := by
    unfold J A
    field_simp [hL.ne', hb₀.ne', (show 0 < 1 + b t by positivity).ne']
  have hA {t : ℝ} (hb₀ : 0 < b t) : 0 < A t := div_pos hb₀ (by positivity)
  apply (div_lt_iff₀ (hA hb)).mp
  calc
    J d / A d ≤ J N / A N := by
      rw [hJ hLd hb, hJ hLN hbN]
      exact mul_le_mul_of_nonneg_left hP₂ hj
    _ < C := (div_lt_iff₀ (hA hbN)).mpr hN

/-- The larger middle pole case can be bounded with rational endpoints.
This retains strictness through both changes of comparison. -/
theorem lastWord_short_large_middle_factor {v Z : ℝ}
    (hv : 5 / 2 ≤ v) (hZ : 0 < Z) (hZ₂ : Z ^ 2 = 1 + v ^ 2) :
    2 < (2 - min 1 (v / 8)) * Z * (Z - 1) / (Z + 1) := by
  have hv₀ : 0 < v := by linarith only [hv]
  have hZv : v < Z := by
    by_contra! h
    nlinarith only [hZ₂, mul_nonneg (sub_nonneg.mpr h) (add_pos hv₀ hZ).le]
  have hZ₀ : 8 / 3 < Z := by
    by_contra! h
    nlinarith only [hZ₂, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 8 / 3 + Z by positivity),
      mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ v + 5 / 2 by positivity)]
  have hFrac : (5 / 11 : ℝ) < (Z - 1) / (Z + 1) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [hZ₀])
  have hFrac₀ := (by norm_num : (0 : ℝ) < 5 / 11).trans hFrac
  have he : (2 - min 1 (v / 8)) * Z * (Z - 1) / (Z + 1) =
      ((2 - min 1 (v / 8)) * v) * (Z / v * ((Z - 1) / (Z + 1))) := by
    field_simp [hv₀.ne', (show 0 < Z + 1 by positivity).ne']
  rw [he]
  rcases le_total v 8 with hv₈ | hv₈
  · rw [min_eq_right (by linarith only [hv₈] : v / 8 ≤ 1)]
    by_cases hv₃ : v ≤ 3
    · have hZ' : 21 / 20 ≤ Z / v := by
        apply (le_div_iff₀ hv₀).mpr
        by_contra! h
        have hs := mul_pos (sub_pos.mpr h) (show 0 < 21 / 20 * v + Z by positivity)
        nlinarith only [hZ₂, hs, mul_nonneg (sub_nonneg.mpr hv₃) (show 0 ≤ 3 + v by positivity)]
      have hP : (135 / 32 : ℝ) ≤ (2 - v / 8) * v := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 16 - (v + 5 / 2) by
          linarith only [hv₈])]
      have hp := mul_le_mul hZ' hFrac.le (by norm_num : (0 : ℝ) ≤ 5 / 11)
        ((by norm_num : (0 : ℝ) ≤ 21 / 20).trans hZ')
      exact (by norm_num : (2 : ℝ) < (135 / 32) * ((21 / 20) * (5 / 11))).trans_le
        (mul_le_mul hP hp (by norm_num) ((by norm_num : (0 : ℝ) ≤ 135 / 32).trans hP))
    · have hZ' : 1 ≤ Z / v := (le_div_iff₀ hv₀).mpr (by simpa only [one_mul] using hZv.le)
      have hP : (39 / 8 : ℝ) ≤ (2 - v / 8) * v := by
        have h := le_of_not_ge hv₃
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 16 - (v + 3) by
          linarith only [hv₈])]
      have hp := mul_le_mul hZ' hFrac.le (by norm_num : (0 : ℝ) ≤ 5 / 11)
        (zero_le_one.trans hZ')
      exact (by norm_num : (2 : ℝ) < (39 / 8) * (1 * (5 / 11))).trans_le
        (mul_le_mul hP hp (by norm_num) ((by norm_num : (0 : ℝ) ≤ 39 / 8).trans hP))
  · rw [min_eq_left (by linarith only [hv₈] : 1 ≤ v / 8)]
    have hZ' : 1 ≤ Z / v := (le_div_iff₀ hv₀).mpr (by simpa only [one_mul] using hZv.le)
    have hp := mul_le_mul hZ' hFrac.le (by norm_num : (0 : ℝ) ≤ 5 / 11) (zero_le_one.trans hZ')
    have hv' : (8 : ℝ) ≤ (2 - 1) * v := by simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using hv₈
    exact (by norm_num : (2 : ℝ) < 8 * (1 * (5 / 11))).trans_le
      (mul_le_mul hv' hp (by norm_num) ((by norm_num : (0 : ℝ) ≤ 8).trans hv'))

end SPR.N7
