import SPR.N7.DirectPhysicalOriginMap
import SPR.N7.LastWordFlatPhysicalHeights

/-!
# A common upper bound for the first height on the high-origin chart

The first height increases in each flat pole. With the first two
original parameters saturated at their known product, the height
has a decreasing rational dependence on the original pole sum.
-/

namespace SPR.N7

/-- The common first height from its three positive flat parameters. -/
noncomputable def directLastFirstHeight (u v w : ℝ) : ℝ :=
  ((u - u⁻¹) + (v - v⁻¹) + (w - w⁻¹) + (u * v * w - (u * v * w)⁻¹)) / 2

/-- Each of the three pole parameters preserves the height order. -/
theorem directLast_first_height_mono {u v w U V W : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (huU : u ≤ U) (hvV : v ≤ V) (hwW : w ≤ W) :
    directLastFirstHeight u v w ≤ directLastFirstHeight U V W := by
  have hF {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : a - a⁻¹ ≤ b - b⁻¹ :=
    sub_le_sub hb ((inv_le_inv₀ (ha.trans_le hb) ha).mpr hb)
  have hprod := mul_le_mul (mul_le_mul huU hvV hv.le (hu.trans_le huU).le)
    hwW hw.le (mul_pos (hu.trans_le huU) (hv.trans_le hvV)).le
  unfold directLastFirstHeight
  linarith only [hF hu huU, hF hv hvV, hF hw hwW, hF (mul_pos (mul_pos hu hv) hw) hprod]

/-- The true late cutoff and the original pole-product bound permit
the same virtual extreme second pole in the first height comparison. -/
theorem directLast_first_height_saturate {h u v w : ℝ}
    (hh : 0 < h) (hhu : h < u) (huv : u < v) (hw : 0 < w)
    (hw' : w ≤ h⁻¹) (hp : u * v ≤ 13 / 2) :
    directLastFirstHeight (directCayley h u) (directCayley h v) w ≤
      directLastFirstHeight (directCayley h u) (directCayley h (13 / (2 * u))) h⁻¹ := by
  have hu := hh.trans hhu
  have hv := hu.trans huv
  have hvMax : v ≤ 13 / (2 * u) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hp])
  have hMap : directCayley h v ≤ directCayley h (13 / (2 * u)) := by
    unfold directCayley
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hvMax, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hvMax)]
  have hU : 0 < directCayley h u := div_pos (sub_pos.mpr hhu) (by positivity)
  have hV : 0 < directCayley h v := div_pos (sub_pos.mpr (hhu.trans huv)) (by positivity)
  exact directLast_first_height_mono hU hV hw le_rfl hMap hw'

/-- With fixed original product thirteen halves the exact first
height is bounded at the minimal original sum when the origin is high. -/
theorem directLast_high_origin_first_height_cap {h u : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hhu : h < u) (hu₁ : u ≤ 1) (hhigh : 1 ≤ 3 * h ^ 2) :
    directLastFirstHeight (directCayley h u) (directCayley h (13 / (2 * u))) h⁻¹ ≤
      directLastFirstHeight (directCayley h 1) (directCayley h (13 / 2)) h⁻¹ := by
  let p : ℝ := 13 / 2
  let v := p / u
  let n := u + v
  let b := 1 + p
  let D (x : ℝ) := 1 + h * x + h ^ 2 * p
  let E (x : ℝ) := p - h * x + h ^ 2
  let A (x : ℝ) := ((1 - h ^ 2) * x + 2 * h * (p - 1)) / D x
  let C (x : ℝ) := E x / D x
  let Q (x : ℝ) := (x + h + 2 * h * (p - 1) + h ^ 3 * p) / E x
  have hu := hh.trans hhu
  have hp : 0 < p := by unfold p; norm_num
  have hv : 0 < v := div_pos hp hu
  have huv : u * v = p := by unfold v; rw [mul_comm u, div_mul_cancel₀ _ hu.ne']
  have hvh : h < v := by
    apply (lt_div_iff₀ hu).mpr
    unfold p
    nlinarith only [mul_le_mul hh₁.le hu₁ hu.le (by norm_num : (0 : ℝ) ≤ 1)]
  have hn : b ≤ n := by
    unfold b n v
    apply (le_of_mul_le_mul_right ?_ hu)
    field_simp [hu.ne']
    have h := mul_nonneg (sub_nonneg.mpr hu₁) (show 0 ≤ p - u by unfold p; linarith only [hu₁])
    nlinarith only [h]
  have hb : 0 < b := by unfold b; positivity
  have hn' := hb.trans_le hn
  have hd (x : ℝ) (hx : 0 < x) : 0 < D x := by unfold D; positivity
  have hEn : 0 < E n := by
    have he : E n = (u - h) * (v - h) := by unfold E n; linear_combination -huv
    rw [he]
    exact mul_pos (sub_pos.mpr hhu) (sub_pos.mpr hvh)
  have hEb : 0 < E b := by
    have hh' : E n ≤ E b := by unfold E; nlinarith only [mul_le_mul_of_nonneg_left hn hh.le]
    exact hEn.trans_le hh'
  have hAm : A n ≤ A b := by
    unfold A
    apply (div_le_div_iff₀ (hd n hn') (hd b hb)).mpr
    have hHp : 0 ≤ h ^ 2 * p - 1 := by unfold p; linarith only [hhigh]
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1 + h ^ 2 by positivity) hHp)
      (sub_nonneg.mpr hn)]
  have hCm : C n ≤ C b := by
    unfold C E D
    apply (div_le_div_iff₀ (hd n hn') (hd b hb)).mpr
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ h + h ^ 3 by positivity)
      (show 0 ≤ 1 + p by positivity)) (sub_nonneg.mpr hn)]
  have hQm : Q b ≤ Q n := by
    have hN : b + h + 2 * h * (p - 1) + h ^ 3 * p ≤ n + h + 2 * h * (p - 1) + h ^ 3 * p :=
      by linarith only [hn]
    have hN₀ : 0 ≤ b + h + 2 * h * (p - 1) + h ^ 3 * p := by
      have hp' : 0 ≤ p - 1 := by unfold p; norm_num
      positivity
    have hE : E n ≤ E b := by unfold E; nlinarith only [mul_le_mul_of_nonneg_left hn hh.le]
    exact (div_le_div_of_nonneg_left hN₀ hEn hE).trans (div_le_div_of_nonneg_right hN hEn.le)
  have hRead {a c : ℝ} (ha : h < a) (hc : h < c) (hprod : a * c = p) :
      directLastFirstHeight (directCayley h a) (directCayley h c) h⁻¹ =
        (A (a + c) + (h⁻¹ - h) + C (a + c) / h - Q (a + c)) / 2 := by
    have ha₀ := hh.trans ha
    have hc₀ := hh.trans hc
    have hDa : 0 < 1 + h * a := by positivity
    have hDc : 0 < 1 + h * c := by positivity
    have hPa : 0 < a - h := sub_pos.mpr ha
    have hPc : 0 < c - h := sub_pos.mpr hc
    have hE' : E (a + c) = (a - h) * (c - h) := by unfold E; linear_combination -hprod
    have hD' : D (a + c) = (1 + h * a) * (1 + h * c) := by unfold D; linear_combination -(h ^ 2) * hprod
    unfold directLastFirstHeight directCayley A C Q
    rw [hD', hE', inv_inv, ← hprod]
    field_simp [hDa.ne', hDc.ne', hPa.ne', hPc.ne', hh.ne', ha₀.ne', hc₀.ne'] <;> ring
  have hvForm : (13 : ℝ) / (2 * u) = v := by unfold v p; rw [div_div]
  rw [hvForm, hRead hhu hvh huv]
  have hbForm : b = 1 + (13 / 2 : ℝ) := rfl
  rw [hRead hh₁ (hh₁.trans (by norm_num : (1 : ℝ) < 13 / 2))
    (show (1 : ℝ) * (13 / 2) = p by unfold p; ring), ← hbForm]
  have hC' := div_le_div_of_nonneg_right hCm hh.le
  linarith only [hAm, hC', hQm]

end SPR.N7
