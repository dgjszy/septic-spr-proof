import SPR.N7.LastWordShortEndpointReturn

/-!
# The direct short window pays the half-secant

The genuine ordinary odd width has degree at most two. The middle
pole bound and the actual final pole therefore suffice for the
half-secant comparison at the widest point of the late interval.
-/

namespace SPR.N7

/-- In the two possible short-window ranges, the middle-pole distance
supplies the strict numerical factor required by the half-secant. -/
theorem directLast_short_middle_factor {v Z : ℝ}
    (hv : 4 / 3 ≤ v) (hZ : 0 < Z) (hZ₂ : Z ^ 2 = 1 + v ^ 2) :
    let C := 2 - min 1 (v / 8)
    (3 ≤ v ^ 2 → 1 < C * Z * (Z - 1) / (Z + 1)) ∧
      (v ^ 2 ≤ 3 → 9 / 16 < C * Z * (Z - 1) / (v * (Z + 1))) := by
  let C := 2 - min 1 (v / 8)
  have hv₀ : 0 < v := (by norm_num : (0 : ℝ) < 4 / 3).trans_le hv
  have hC : 1 ≤ C := by unfold C; linarith only [min_le_left (1 : ℝ) (v / 8)]
  change (3 ≤ v ^ 2 → 1 < C * Z * (Z - 1) / (Z + 1)) ∧
    (v ^ 2 ≤ 3 → 9 / 16 < C * Z * (Z - 1) / (v * (Z + 1)))
  constructor
  · intro hR
    have hZ₂' : 2 ≤ Z :=
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hZ.le).mp (by linarith only [hR, hZ₂])
    apply (lt_div_iff₀ (by positivity : 0 < Z + 1)).mpr
    by_cases hv' : v ≤ 7 / 2
    · have hC' : (25 / 16 : ℝ) ≤ C := by
        unfold C
        linarith only [min_le_right (1 : ℝ) (v / 8), hv']
      have h₁ := mul_le_mul_of_nonneg_right hC' (mul_nonneg hZ.le (show 0 ≤ Z - 1 by linarith only [hZ₂']))
      nlinarith only [h₁, hZ₂', sq_nonneg (Z - 2)]
    have hV := lt_of_not_ge hv'
    have hZ₃ : 3 < Z := by
      apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3) hZ.le).mp
      nlinarith only [hZ₂, (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 2) hv₀.le).mpr hV]
    have h₁ := mul_le_mul_of_nonneg_right hC (mul_nonneg hZ.le (show 0 ≤ Z - 1 by linarith only [hZ₃]))
    nlinarith only [h₁, hZ₃, sq_nonneg (Z - 3)]
  · intro hR
    have hv₂ : v ≤ 2 := (sq_le_sq₀ hv₀.le (by norm_num : (0 : ℝ) ≤ 2)).mp (by linarith only [hR])
    have hZ₀ : 5 / 3 ≤ Z := by
      apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 3) hZ.le).mp
      nlinarith only [hZ₂, (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hv₀.le).mpr hv]
    have h₁ (a : ℝ) (ha : 0 ≤ a) (haZ : a ≤ Z) : a / (a + 1) ≤ Z / (Z + 1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [haZ]
    have h₂ (b : ℝ) (hb : 0 ≤ b) (hbZ : b ^ 2 * (Z + 1) ≤ Z - 1) :
        b ≤ v / (Z + 1) := by
      apply (sq_le_sq₀ hb (by positivity)).mp
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hbZ (show 0 ≤ Z + 1 by positivity), hZ₂]
    have hEq : C * Z * (Z - 1) / (v * (Z + 1)) = C * (Z / (Z + 1)) * (v / (Z + 1)) := by
      have he : (Z - 1) / v = v / (Z + 1) := by
        apply (div_eq_div_iff hv₀.ne' (show 0 < Z + 1 by positivity).ne').mpr
        nlinarith only [hZ₂]
      calc
        _ = C * (Z / (Z + 1)) * ((Z - 1) / v) := by
          field_simp [hv₀.ne', (show 0 < Z + 1 by positivity).ne'] <;> ring
        _ = _ := by rw [he]
    rw [hEq]
    by_cases hv' : v ≤ 3 / 2
    · have hC' : (29 / 16 : ℝ) ≤ C := by
        unfold C
        linarith only [min_le_right (1 : ℝ) (v / 8), hv']
      have hf := h₁ (5 / 3) (by norm_num) hZ₀
      have hg := h₂ (1 / 2) (by norm_num) (by linarith only [hZ₀])
      have hp := mul_le_mul (mul_le_mul hC' hf (by positivity) (zero_le_one.trans hC))
        hg (by norm_num) (mul_nonneg (zero_le_one.trans hC) (by positivity))
      exact (by norm_num : (9 / 16 : ℝ) < (29 / 16) * ((5 / 3) / (5 / 3 + 1)) * (1 / 2)).trans_le hp
    have hv' := lt_of_not_ge hv'
    have hz' : 9 / 5 ≤ Z := by
      apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 9 / 5) hZ.le).mp
      nlinarith only [hZ₂, (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hv₀.le).mpr hv']
    have hC' : (7 / 4 : ℝ) ≤ C := by
      unfold C
      linarith only [min_le_right (1 : ℝ) (v / 8), hv₂]
    have hf := h₁ (9 / 5) (by norm_num) hz'
    have hg := h₂ (8 / 15) (by norm_num) (by linarith only [hz'])
    have hp := mul_le_mul (mul_le_mul hC' hf (by positivity) (zero_le_one.trans hC))
      hg (by norm_num) (mul_nonneg (zero_le_one.trans hC) (by positivity))
    exact (by norm_num : (9 / 16 : ℝ) < (7 / 4) * ((9 / 5) / (9 / 5 + 1)) * (8 / 15)).trans_le hp

/-- The half-secant at the last point of the short interval is strictly
smaller than the true two-root deficit. -/
theorem directLast_short_endpoint_fee {u v w h : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hv : 4 / 3 ≤ v) (hh : 0 < h) (hw : w < h⁻¹) (hSum : 16 / 9 ≤ h + v) :
    let b := √((1 + u ^ 2) / (1 + v ^ 2))
    let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
    (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * (u + v)) < (2 - G) * b / (1 + b) ^ 2 := by
  let Z := √(1 + v ^ 2)
  let b := √((1 + u ^ 2) / (1 + v ^ 2))
  let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
  let C := 2 - min 1 (v / 8)
  have hv₀ := hu.trans huv
  have hw₀ := hv₀.trans hvw
  have hZ : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have hZ₂ : Z ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb₂ : b ^ 2 = (1 + u ^ 2) / (1 + v ^ 2) := Real.sq_sqrt (by positivity)
  have hb₁ : b ≤ 1 := by
    apply (sq_le_sq₀ hb.le zero_le_one).mp
    rw [hb₂, one_pow]
    exact (div_le_one (by positivity)).mpr
      (add_le_add_right ((sq_le_sq₀ hu.le hv₀.le).mpr huv.le) 1)
  have hZb : Z⁻¹ < b := by
    apply (sq_lt_sq₀ (inv_pos.mpr hZ).le hb.le).mp
    rw [inv_pow, hZ₂, hb₂, ← one_div]
    exact div_lt_div_of_pos_right (by linarith only [sq_pos_of_pos hu]) (by positivity)
  have hG := (lastWord_short_gamma_middle hu huv hZ hZ₂).1
  have hC : 0 < C := by unfold C; linarith only [min_le_left (1 : ℝ) (v / 8)]
  have hC' : C ≤ 2 - G := by unfold C; linarith only [hG]
  have hFee := lastWord_short_fee_increases (inv_pos.mpr hZ).le hZb hb₁
  have hStrong : C * Z / (Z + 1) ^ 2 < (2 - G) * b / (1 + b) ^ 2 := by
    calc
      _ = C * (Z⁻¹ / (1 + Z⁻¹) ^ 2) := by field_simp [hZ.ne'] <;> ring
      _ < C * (b / (1 + b) ^ 2) := mul_lt_mul_of_pos_left hFee hC
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hC' (by positivity)
  let P := (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * (u + v))
  have hR : P < (v * w / (1 + v * w)) / (v * (u + v)) := by
    unfold P
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    field_simp [hv₀.ne', (show 0 < 1 + v * w by positivity).ne']
    linarith only [mul_lt_mul_of_pos_left hvw hu]
  have hN : v ^ 2 ≤ v * (u + v) := by nlinarith only [mul_pos hu hv₀]
  have hV₁ : v * w / (1 + v * w) < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ zero_lt_one)
  have hV₂ : v * w / (1 + v * w) ≤ (9 / 16) * v := by
    have hhw : h * w < 1 := by simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hw hh
    have hRatioBound := (div_le_div_iff₀ (show 0 < 1 + v * w by positivity) (show 0 < v + h by positivity)).mpr
      (show v * w * (v + h) ≤ v * (1 + v * w) by nlinarith only [mul_le_mul_of_nonneg_left hhw.le hv₀.le])
    refine hRatioBound.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < v + h)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show 16 / 9 ≤ v + h by linarith only [hSum]) hv₀.le]
  have hF := directLast_short_middle_factor hv hZ hZ₂
  change P < _
  apply lt_trans _ hStrong
  by_cases hlarge : 3 ≤ v ^ 2
  · have h₁ := hR.trans_le (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv₀) hN)
    have h₂ := h₁.trans (div_lt_div_of_pos_right hV₁ (sq_pos_of_pos hv₀))
    apply h₂.trans
    have hf := (lt_div_iff₀ (show 0 < Z + 1 by positivity)).mp (hF.1 hlarge)
    apply (div_lt_div_iff₀ (sq_pos_of_pos hv₀) (by positivity)).mpr
    have hs : v ^ 2 = (Z - 1) * (Z + 1) := by nlinarith only [hZ₂]
    rw [hs]
    nlinarith only [mul_lt_mul_of_pos_right hf (show 0 < Z + 1 by positivity)]
  · have h₁ := hR.trans_le (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv₀) hN)
    have h₂ := h₁.trans_le (div_le_div_of_nonneg_right hV₂ (sq_nonneg v))
    apply h₂.trans
    have hf := (lt_div_iff₀ (show 0 < v * (Z + 1) by positivity)).mp (hF.2 (le_of_not_ge hlarge))
    apply (div_lt_div_iff₀ (sq_pos_of_pos hv₀) (by positivity)).mpr
    have hs : v ^ 2 = (Z - 1) * (Z + 1) := by nlinarith only [hZ₂]
    conv_rhs => rw [hs]
    nlinarith only [mul_lt_mul_of_pos_right hf (show 0 < Z + 1 by positivity)]

end SPR.N7
