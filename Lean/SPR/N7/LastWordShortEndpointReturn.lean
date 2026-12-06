import SPR.N7.LastWordShortEndpointReadout
import SPR.N7.LastWordShortDistanceMargin

/-!
# The short endpoint price for every genuine zero-constant source

The two strict early tests give the entire middle-pole range.
Comparing the exact short endpoint in its two branches pays the
full late secant term for the original admissible cutoff.
-/

namespace SPR.N7

/-- The two scalar excess bounds in terms of the same middle pole. -/
theorem lastWord_short_gamma_middle {u v Z : ℝ} (hu : 0 < u) (huv : u < v)
    (hZ : 0 < Z) (hZ₂ : Z ^ 2 = 1 + v ^ 2) :
    let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
    G ≤ min 1 (v / 8) ∧ G ≤ v ^ 4 / (8 * Z ^ 3) := by
  let k := v⁻¹ ^ 2
  let G := max 0 (lastWordShortGamma (u / v) k)
  have hv := hu.trans huv
  have hk : 0 < k := sq_pos_of_pos (inv_pos.mpr hv)
  obtain ⟨h₁, h₂⟩ := lastWord_short_gamma_bounds (div_pos hu hv) ((div_lt_one hv).mpr huv) hk
  have hK : √k = v⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hv.le)
  have hg : √(1 + k) = Z / v := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hZ hv).le).mp
    rw [Real.sq_sqrt (by positivity), div_pow, hZ₂]
    unfold k
    field_simp [hv.ne'] <;> ring
  have hRatio : 1 + k = Z ^ 2 / v ^ 2 := by
    rw [hZ₂]
    unfold k
    field_simp [hv.ne'] <;> ring
  have hsmall : 1 / (8 * √k * (1 + k) * √(1 + k)) = v ^ 4 / (8 * Z ^ 3) := by
    rw [hK, hg, hRatio]
    field_simp [hv.ne', hZ.ne'] <;> ring
  have hn : 1 ≤ √(1 + k) := by
    have h := Real.sqrt_le_sqrt (show 1 ≤ 1 + k by linarith only [hk])
    simpa only [Real.sqrt_one] using h
  have hDen : 8 * √k ≤ 8 * √k * (1 + k) * √(1 + k) := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + k by linarith only [hk])
      (show 0 ≤ 8 * √k by positivity)
    rw [mul_one] at h
    exact h.trans (by
      have h' := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8 * √k * (1 + k) by positivity)
      simpa only [mul_one] using h')
  have hG : G ≤ v / 8 := by
    refine h₂.trans ((div_le_div_of_nonneg_left zero_le_one (by positivity) hDen).trans_eq ?_)
    rw [hK]
    field_simp [hv.ne']
  exact ⟨le_min h₁ hG, h₂.trans_eq hsmall⟩

/-- The short endpoint's full secant cost is smaller than the strict
contact deficit available throughout the actual window. -/
theorem lastWord_short_endpoint_return {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hR : 3 < v ^ 2) (hprod : v ^ 2 ≤ 25 / 4 → 2 < (u * v) * v ^ 2) :
    let b := √((1 + u ^ 2) / (1 + v ^ 2))
    let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
    2 * (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * (u + v)) < (2 - G) * b / (1 + b) ^ 2 := by
  let R := v ^ 2
  let p := u * v
  let Q := v / w
  let Z := √(1 + v ^ 2)
  let G := max 0 (lastWordShortGamma (u / v) (v⁻¹ ^ 2))
  let b := √((1 + u ^ 2) / (1 + v ^ 2))
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hp : 0 < p := mul_pos hu hv
  have hQ : 0 < Q := div_pos hv hw
  have hQ₁ : Q < 1 := (div_lt_one hw).mpr hvw
  have hZ : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have hZ₂ : Z ^ 2 = 1 + R := Real.sq_sqrt (by positivity)
  have hb₂ : b ^ 2 = (1 + u ^ 2) / (1 + R) := Real.sq_sqrt (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hZb : Z⁻¹ < b := by
    apply (sq_lt_sq₀ (inv_nonneg.mpr hZ.le) hb.le).mp
    rw [inv_pow, hZ₂, hb₂, ← one_div]
    exact div_lt_div_of_pos_right (by linarith only [sq_pos_of_pos hu]) (by positivity)
  have hb₁ : b ≤ 1 := by
    apply (sq_le_sq₀ hb.le zero_le_one).mp
    rw [hb₂, one_pow]
    apply (div_le_one (by positivity)).mpr
    linarith only [(sq_lt_sq₀ hu.le hv.le).mpr huv]
  obtain ⟨hG, hG'⟩ := lastWord_short_gamma_middle hu huv hZ hZ₂
  change G ≤ min 1 (v / 8) at hG
  change G ≤ v ^ 4 / (8 * Z ^ 3) at hG'
  change _ < (2 - G) * b / (1 + b) ^ 2
  by_cases hsmall : R ≤ 25 / 4
  · have hS := lastWord_short_actual_secant_bound (sq_pos_of_pos hv) hp hQ hQ₁ (hprod hsmall)
    have he : 2 * (1 + u * v) * w / ((1 + u * w) * (1 + v * w) * (u + v)) =
        2 * (1 + p) * R * Q / ((Q + p) * (Q + R) * (R + p)) := by
      unfold p R Q
      field_simp [hu.ne', hv.ne', hw.ne', (show 0 < 1 + u * w by positivity).ne',
        (show 0 < 1 + v * w by positivity).ne', (show 0 < u + v by positivity).ne',
        (show 0 < v / w + u * v by positivity).ne', (show 0 < v / w + v ^ 2 by positivity).ne',
        (show 0 < v ^ 2 + u * v by positivity).ne'] <;> ring
    rw [he]
    apply hS.trans
    apply lastWord_short_small_middle_fee hR hsmall hZ hZ₂ hZb hb₁
    rw [show (v ^ 2) ^ 2 = v ^ 4 by ring]
    exact hG'
  · have hv' : 5 / 2 ≤ v := by
      by_contra! hn
      have he := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hv.le).mp
        (show (5 / 2 : ℝ) ^ 2 < v ^ 2 by linarith only [lt_of_not_ge hsmall])
      exact hn.not_ge he.le
    have hF := lastWord_short_large_middle_factor hv' hZ hZ₂
    have hbase : 2 / v ^ 2 < (2 - min 1 (v / 8)) * Z⁻¹ / (1 + Z⁻¹) ^ 2 := by
      have he : (2 - min 1 (v / 8)) * Z⁻¹ / (1 + Z⁻¹) ^ 2 =
          (2 - min 1 (v / 8)) * Z / (Z + 1) ^ 2 := by
        field_simp [hZ.ne', (show 0 < 1 + Z⁻¹ by positivity).ne', (show 0 < Z + 1 by positivity).ne']
      rw [he]
      have hEq : v ^ 2 = (Z - 1) * (Z + 1) := by nlinarith only [hZ₂]
      have h := (lt_div_iff₀ (show 0 < Z + 1 by positivity)).mp hF
      apply (div_lt_div_iff₀ (sq_pos_of_pos hv) (sq_pos_of_pos (by positivity : 0 < Z + 1))).mpr
      rw [hEq]
      nlinarith only [mul_lt_mul_of_pos_right h (show 0 < Z + 1 by positivity)]
    have hmid : 2 / (v * (u + v)) ≤ 2 / v ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hv)
      nlinarith only [mul_pos hu hv]
    have hC : 0 < 2 - min 1 (v / 8) := by
      have h : min 1 (v / 8) ≤ 1 := min_le_left _ _
      linarith only [h]
    apply (lastWord_short_secant_simple hu hv hvw).trans
    apply hmid.trans_lt
    rw [mul_div_assoc] at hbase ⊢
    exact (hbase.trans (mul_lt_mul_of_pos_left
      (lastWord_short_fee_increases (inv_nonneg.mpr hZ.le) hZb hb₁) hC)).trans_le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hG _) (div_nonneg hb.le (sq_nonneg _)))

end SPR.N7
