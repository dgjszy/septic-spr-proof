import SPR.N7.LastWordFlatScale
import SPR.N7.OriginLastClosedParameterRegion

/-!
# The actual early root bounds in the normalized long window

The true middle pole and the first two genuine angular gaps control
the normalized pole sum, the cutoff in the small proportion region,
and the minimum middle height used in the late window.
-/

namespace SPR.N7

/-- The two strict early bounds and the genuine middle frequency give
every middle-pole constraint required by the late payment. -/
theorem lastWord_zeroConstant_scaled_pole_bounds {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hR : 3 < v ^ 2)
    (hRsmall : v ^ 2 ≤ 25 / 4 → 2 < u * v * v ^ 2)
    (hY : 2 * u < v - v⁻¹) :
    let l := √(1 + u * v)
    let h := (1 + u * v)⁻¹
    let c := 1 - h
    let k := l / v
    let N := k⁻¹ + c * k
    let y := (v - v⁻¹) / l
    k < 1 ∧ (7 / 12 : ℝ) * √h ≤ y ∧ 2 * k < N ∧ (6 * h - 2) * k ≤ N ∧
      3 * h * k ^ 2 ≤ 1 ∧ (1 + c) * k ^ 2 ≤ 1 ∧
      (k ^ 2 < c / (2 * h ^ 2) ∨ k ^ 2 < 4 / (25 * h)) := by
  let l := √(1 + u * v)
  let h := (1 + u * v)⁻¹
  let c := 1 - h
  let k := l / v
  let N := k⁻¹ + c * k
  let y := (v - v⁻¹) / l
  have huv := mul_pos hu hv
  have hP := add_pos zero_lt_one huv
  have hl : 0 < l := Real.sqrt_pos.mpr hP
  have hl₂ : l ^ 2 = 1 + u * v := Real.sq_sqrt hP.le
  have hk : 0 < k := div_pos hl hv
  have hh : 0 < h := inv_pos.mpr hP
  have hhl : h * l ^ 2 = 1 := by rw [hl₂]; exact inv_mul_cancel₀ hP.ne'
  have hci : c = (u * v) * h := by
    unfold c h
    field_simp [hP.ne'] <;> ring
  have hc : 0 < c := hci.symm ▸ mul_pos huv hh
  have hp : 1 + 2 * (u * v) < v ^ 2 := by
    have h := mul_lt_mul_of_pos_right hY hv
    rw [sub_mul, inv_mul_cancel₀ hv.ne'] at h
    nlinarith only [h]
  have hV : 1 + c < (v / l) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hl)]
    rw [add_mul, one_mul, hci, mul_assoc, hhl, mul_one, hl₂]
    linarith only [hp]
  have hV₃ : 3 * h < (v / l) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hl), mul_assoc, hhl, mul_one]
    exact hR
  have hV₆ (hh₃ : 3 / 4 < h) : 6 * h < (v / l) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hl), mul_assoc, hhl, mul_one]
    by_contra! hsmall
    have hprod := hRsmall (hsmall.trans (by norm_num))
    have hup : u * v < 1 / 3 := by
      have h₃ : (3 / 4 : ℝ) < 1 / (1 + u * v) := by simpa only [one_div] using hh₃
      have h := (lt_div_iff₀ hP).mp h₃
      linarith only [h]
    have h := mul_lt_mul_of_pos_right hup (sq_pos_of_pos hv)
    linarith only [h, hprod, hsmall]
  have hk₂ : k ^ 2 < 1 := by
    unfold k
    rw [div_pow, div_lt_one (sq_pos_of_pos hv), hl₂]
    linarith only [hp, huv]
  have hk₁ : k < 1 := (sq_lt_sq₀ hk.le zero_le_one).mp (by simpa using hk₂)
  have hS : √h = l⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg h) (inv_pos.mpr hl).le).mp
    rw [Real.sq_sqrt hh.le, inv_pow, hl₂]
  have hv₁ : 3 / 2 < v := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hv.le).mp
    nlinarith only [hR]
  have hv₂ : v⁻¹ ≤ 2 / 3 := by
    apply (inv_le_comm₀ hv (by norm_num : (0 : ℝ) < 2 / 3)).mpr
    norm_num
    exact hv₁.le
  have hy : (7 / 12 : ℝ) * √h ≤ y := by
    rw [hS, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith only [hv₁, hv₂]) hl.le
  have hSum : N / k = (v / l) ^ 2 + c := by
    have hInv : k⁻¹ = v / l := by unfold k; rw [inv_div]
    unfold N
    rw [add_div, mul_div_cancel_right₀ _ hk.ne', div_eq_mul_inv, ← pow_two, hInv]
  obtain ⟨hN, hN₆⟩ := originLast_normalized_middle_sum (h := h) (c := c) (V := v / l)
    (by unfold c; ring) hc.le hk hSum hV hV₃ hV₆
  have hEq : (v / l) ^ 2 * k ^ 2 = 1 := by
    rw [← mul_pow]
    unfold k
    field_simp [hl.ne', hv.ne']
  have hR' : 3 * h * k ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right hV₃.le (sq_nonneg k)).trans_eq hEq
  have hV' : (1 + c) * k ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right hV.le (sq_nonneg k)).trans_eq hEq
  have hkReading : h * k ^ 2 = (v ^ 2)⁻¹ := by
    unfold k
    rw [div_pow, ← mul_div_assoc, hhl, one_div]
  have hsmall : k ^ 2 < c / (2 * h ^ 2) ∨ k ^ 2 < 4 / (25 * h) := by
    by_cases hR₀ : v ^ 2 ≤ 25 / 4
    · left
      have he : 2 * h ^ 2 * k ^ 2 = 2 * h / v ^ 2 := by
        rw [show 2 * h ^ 2 * k ^ 2 = (2 * h) * (h * k ^ 2) by ring, hkReading, ← div_eq_mul_inv]
      apply (lt_div_iff₀ (by positivity : 0 < 2 * h ^ 2)).mpr
      rw [mul_comm, he, hci, div_lt_iff₀ (sq_pos_of_pos hv)]
      nlinarith only [mul_pos hh (sub_pos.mpr (hRsmall hR₀))]
    · right
      apply (lt_div_iff₀ (by positivity : 0 < 25 * h)).mpr
      rw [show k ^ 2 * (25 * h) = 25 * (h * k ^ 2) by ring, hkReading, ← div_eq_mul_inv,
        div_lt_iff₀ (sq_pos_of_pos hv)]
      linarith only [lt_of_not_ge hR₀]
  exact ⟨hk₁, hy, hN, hN₆, hR', hV', hsmall⟩

end SPR.N7
