import SPR.N7.SinglePoleNegativeToPrice

/-!
# The ordinary quadratic cases at a single-pole terminal point

The nonnegative real quadratic with its normalized strict chord
has a positive leading term. If its discriminant vanishes
its unique real root lies strictly before the last reference pole.
-/

namespace SPR.N7

/-- A globally nonnegative quadratic with strict scaled amplitude
growth has a positive leading coefficient. In its zero-determinant
case the residual is the square of one real affine factor. -/
theorem singlePole_quadratic_exit_cases {a b c u v : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hQ : ∀ t, 0 ≤ a * t ^ 2 + b * t + c)
    (hprice : v * Real.sqrt (a * u ^ 2 + b * u + c) <
      u * Real.sqrt (a * v ^ 2 + b * v + c)) :
    0 < a ∧ (b ^ 2 < 4 * a * c ∨
      ∃ r ∈ Set.Ioo 0 v, ∀ t, a * t ^ 2 + b * t + c = a * (t - r) ^ 2) := by
  have hv := hu.trans huv
  have hc : 0 ≤ c := by simpa using hQ 0
  have hbp : b < 0 := by
    by_contra! hb
    exact hprice.not_ge (sqrt_quadratic_scaled_le hb hc hu huv (hQ u) (hQ v))
  have ha : 0 < a := by
    by_contra! h
    let t := (c + 1) / (-b)
    have ht : 0 < t := div_pos (by linarith only [hc]) (neg_pos.mpr hbp)
    have hb : b * t = -(c + 1) := by unfold t; field_simp [hbp.ne]
    have hbad := hQ t
    rw [hb] at hbad
    linarith only [hbad, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  let r := -b / (2 * a)
  have hr : 0 < r := div_pos (neg_pos.mpr hbp) (mul_pos (by norm_num) ha)
  have hdet : 0 ≤ 4 * a * c - b ^ 2 := by
    have h := mul_nonneg (by positivity : 0 ≤ 4 * a) (hQ r)
    have he : 4 * a * (a * r ^ 2 + b * r + c) = 4 * a * c - b ^ 2 := by
      unfold r
      field_simp [ha.ne']
      ring
    rwa [he] at h
  refine ⟨ha, ?_⟩
  rcases hdet.eq_or_lt with h | h
  · right
    have hb : b = -(2 * a * r) := by unfold r; field_simp [ha.ne']
    have hform (t : ℝ) : a * t ^ 2 + b * t + c = a * (t - r) ^ 2 := by
      have hc' : c = a * r ^ 2 := by
        unfold r
        field_simp [ha.ne']
        nlinarith only [h]
      rw [hb, hc']
      ring
    have hs := (sq_lt_sq₀ (mul_nonneg hv.le (Real.sqrt_nonneg _))
      (mul_nonneg hu.le (Real.sqrt_nonneg _))).mpr hprice
    rw [mul_pow, mul_pow, Real.sq_sqrt (hQ u), Real.sq_sqrt (hQ v), hform u, hform v] at hs
    have hp : v ^ 2 * (u - r) ^ 2 < u ^ 2 * (v - r) ^ 2 := by
      apply lt_of_mul_lt_mul_left _ ha.le
      nlinarith only [hs]
    have htail : 0 < 2 * u * v - (v + u) * r := by
      have hgap : u ^ 2 * (v - r) ^ 2 - v ^ 2 * (u - r) ^ 2 =
          ((v - u) * r) * (2 * u * v - (v + u) * r) := by ring
      have h := sub_pos.mpr hp
      rw [hgap] at h
      exact pos_of_mul_pos_right h (mul_nonneg (sub_nonneg.mpr huv.le) hr.le)
    have hrv : r < v := by
      by_contra! h
      have h₁ := mul_le_mul_of_nonneg_left h (add_nonneg hv.le hu.le)
      nlinarith only [h₁, htail, mul_pos hv (sub_pos.mpr huv)]
    exact ⟨r, ⟨hr, hrv⟩, hform⟩
  · exact Or.inl (sub_pos.mp h)

end SPR.N7
