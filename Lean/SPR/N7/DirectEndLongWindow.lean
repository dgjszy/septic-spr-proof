import SPR.N7.DirectEndTerminalReturn
import SPR.N7.LastWordLateAngle
import SPR.N7.LastWordZeroConstantShortReturn

/-!
# The normalized long window pays the actual moving-point allowance

The same late gap, first height, and two early amplitude readings
suffice for the certified terminal inequality. The actual cutoff
lies beyond the last source root throughout the return.
-/

namespace SPR.N7

/-- The same normalized affine distance is positive throughout the
parameter region used by the terminal certificate. -/
theorem directEnd_scaled_affine_reading {c k H : ℝ}
    (hc : 0 < c) (hc₁ : c < 1) (hk : 0 < k) (hk₁ : k < 1) (hH : 0 < H) (hH₁ : H < 1) :
    let h := 1 - c
    let x := c * k - h / (c * k)
    let y := k⁻¹ - h / k⁻¹
    let d := k⁻¹ + c * k + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let a := (S y - S x) / (y - x)
    let l := S x + a * (d - x)
    let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
    0 < L ∧ l = S y + a * (d - y) ∧ l = L / k := by
  let h := 1 - c
  let x := c * k - h / (c * k)
  let y := k⁻¹ - h / k⁻¹
  let d := k⁻¹ + c * k + H
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let a := (S y - S x) / (y - x)
  let l := S x + a * (d - x)
  let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
  have hh : 0 < h := sub_pos.mpr hc₁
  have hu : 0 < c * k := mul_pos hc hk
  have hv : 0 < k⁻¹ := inv_pos.mpr hk
  have huv : c * k < k⁻¹ := by
    have he := mul_lt_mul_of_pos_right hc₁ hk
    rw [one_mul] at he
    exact he.trans (hk₁.trans ((one_lt_inv₀ hk).mpr hk₁))
  have hxy : x < y := by
    have he := div_lt_div_of_pos_left hh hu huv
    exact sub_lt_sub huv he
  have ha : a = 2 * c - 1 := by
    change (S y - S x) / (y - x) = _
    rw [lastWordScaled_distance_secant hh hu huv, mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
    unfold h
    rw [show c + (1 - c) = 1 by ring, div_one]
    ring
  have hL : 0 < L := by
    have hHK := (mul_lt_mul_of_pos_right hH₁ hk).trans (by simpa using hk₁)
    unfold L
    nlinarith only [hHK, mul_nonneg hc.le (sq_nonneg k), mul_nonneg (mul_nonneg hc.le hH.le) hk.le]
  have hl : l = S y + a * (d - y) := by
    unfold l a
    field_simp [(sub_pos.mpr hxy).ne']
    ring
  refine ⟨hL, hl, ?_⟩
  change l = L / k
  have hSy : S y = k⁻¹ + h / k⁻¹ := lastWordScaled_distance hh hv
  rw [hl, ha, hSy, div_inv_eq_mul]
  unfold y d h L
  rw [div_inv_eq_mul]
  field_simp [hk.ne'] <;> ring

/-- In the normalized long window the complete original charge is
strictly paid at all permitted upper positions and cutoffs. -/
theorem directEnd_long_window_payment {c k H w M ζ s a e f T r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 13 / 15) (hk : 0 < k) (hk₁ : k < 1)
    (hH : 0 < H) (hH₁ : H < 1) (hw : 0 < w)
    (hζ : H ^ 2 < ζ) (hζ₁ : ζ ≤ 1)
    (hSum : w = k⁻¹ + c * k + H + ζ / H + (1 - c) * (1 - ζ) / w)
    (hM : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c - (1 - c) / (c * w))
    (hHead : 2 * c * k - 2 * (1 - c + c ^ 2 * k ^ 2) / (w + c * k) < M)
    (hsa : s < a) (hef : e < f) (hfT : f < T) (hr : 0 < r) :
    let h := 1 - c
    let x := c * k - h / (c * k)
    let y := k⁻¹ - h / k⁻¹
    let z := w - h / w
    let d := k⁻¹ + c * k + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
    let a₀ := (S y - S x) / (y - x)
    let l := S x + a₀ * (d - x)
    let j := ((S z - S y) / (z - y) - a₀) / (z - x)
    let J := j * (d - x) * (d - y) / l
    let sD := (T - y) * (1 - L₀) / (d - y)
    let χ := j * (d - x) * (z - d) * (T - y) / (l * (T - d))
    x < s → a < y → d < e → z < f →
    (7 / 12 : ℝ) * √h ≤ y →
    (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y →
    ∃ K > 0, 0 < l ∧ 0 < J ∧ 0 < sD ∧ K * min 1 χ ≤ sD ∧
      ∀ t ∈ Set.Icc y d, 3 / 2 < K + (1 + lastWordFlatAngleIncrement T h t) := by
  let h := 1 - c
  let x := c * k - h / (c * k)
  let y := k⁻¹ - h / k⁻¹
  let z := w - h / w
  let d := k⁻¹ + c * k + H
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
  let a₀ := (S y - S x) / (y - x)
  let l := S x + a₀ * (d - x)
  let j := ((S z - S y) / (z - y) - a₀) / (z - x)
  let J := j * (d - x) * (d - y) / l
  let sD := (T - y) * (1 - L₀) / (d - y)
  let χ := j * (d - x) * (z - d) * (T - y) / (l * (T - d))
  change x < s → a < y → d < e → z < f → (7 / 12 : ℝ) * √h ≤ y →
    (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y →
    ∃ K > 0, 0 < l ∧ 0 < J ∧ 0 < sD ∧ K * min 1 χ ≤ sD ∧
      ∀ t ∈ Set.Icc y d, 3 / 2 < K + (1 + lastWordFlatAngleIncrement T h t)
  intro hxs hay hde hzf hy hX hY
  have hc' := hc₁.trans_lt (by norm_num : (13 : ℝ) / 15 < 1)
  have hh : 0 < h := sub_pos.mpr hc'
  have hh₁ : h ≤ 1 := sub_le_self _ hc.le
  let B := √((h + c ^ 2 * k ^ 2) * (k * (k + H)) / ((1 + c * H * k) * (1 + h * k ^ 2)))
  let V := 1 + c * k ^ 2 + H * k + H * k
  let Z := H * (1 - h * H * k / V)
  let K := 1 / 2 - Z * k * (1 + c * k ^ 2 + H * k) / ((1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2)
  let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
  let D₀ := 1 + c * k ^ 2 + 2 * c * H * k
  let D₁ := 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 -
    4 * c * h * k ^ 2 * (h + c ^ 2 * k ^ 2) / (V + c * k ^ 2)
  let J' := 2 * h * (k * (k + H)) * (1 + c * H * k) / (((3 * D₀ + 2 * D₁) / 5) * L)
  let Pi := (k + H) / (k + H + Z)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hb₂ : B ^ 2 = (h + c ^ 2 * k ^ 2) * (k * (k + H)) /
      ((1 + c * H * k) * (1 + h * k ^ 2)) := Real.sq_sqrt (by positivity)
  have hDef := directEnd_early_deficit hc hc' hk hk₁ hH hsa hef hxs hay hde ⟨r, hr, hX, hY⟩
  have hPrice := directEnd_comparison hc.le hc₁ hk hk₁ hH hH₁ hb hb₂ hDef
  change 0 < K ∧ 0 < J' ∧ 0 < Pi ∧ K * min J' Pi < 1 - L₀ at hPrice
  obtain ⟨hK, hJ', hPi, hPrice⟩ := hPrice
  obtain ⟨hGapW, hGapZ⟩ := directEnd_late_gaps hc hh hh₁ hk hH hw hζ hζ₁ hSum
  have hVeq : V = 1 + c * k ^ 2 + 2 * H * k := by unfold V; ring
  have hzGap : Z < z - d := by
    unfold Z
    rw [hVeq]
    exact hGapZ
  have hV : 0 < V := by unfold V; positivity
  have hZ : 0 < Z := by
    unfold Z
    apply mul_pos hH
    apply sub_pos.mpr
    apply (div_lt_one hV).mpr
    have h := mul_le_mul_of_nonneg_right hh₁ (mul_pos hH hk).le
    unfold V
    nlinarith only [h, mul_pos hH hk, mul_nonneg hc.le (sq_nonneg k)]
  have hZ_H : Z < H := by
    have hP : 0 < h * H * k / V := by positivity
    unfold Z
    nlinarith only [mul_pos hH hP]
  have hdy : d - y = k + H := by
    unfold d y h
    rw [div_inv_eq_mul]
    ring
  have hyd : y < d := sub_pos.mp (hdy.symm ▸ add_pos hk hH)
  have hdz : d < z := sub_pos.mp (hZ.trans hzGap)
  obtain ⟨hL, hl₀, hl₁⟩ := directEnd_scaled_affine_reading hc hc' hk hk₁ hH hH₁
  have hl : 0 < l := by
    change l = L / k at hl₁
    rw [hl₁]
    exact div_pos hL hk
  have hJread := directEnd_terminal_secant_le hc hc₁ hk hk₁ hH hH₁ hGapW hM hHead
  have hJrel : 0 < J ∧ J ≤ J' := by
    change l = S y + a₀ * (d - y) at hl₀
    unfold J
    rw [hl₀]
    simpa only [J', D₁, hVeq] using hJread
  have hmin := directEnd_terminal_ratios_le hyd hdz hzf hZ hzGap.le hJrel.1.le hJrel.2
  have hPiEq : (d - y) / (d - y + Z) = Pi := by rw [hdy]
  rw [hPiEq] at hmin
  have hstrict : K * min ((d - y) / (f - y)) (J * (z - d) / (f - d)) < 1 - L₀ :=
    (mul_le_mul_of_nonneg_left hmin hK.le).trans_lt hPrice
  have hCut := lastWord_late_motion_of_terminal_ratio hyd hdz hzf hfT hJrel.1.le hK.le hstrict.le
  have hJpos : 0 < sD := by
    unfold sD
    exact div_pos (mul_pos (sub_pos.mpr (hyd.trans (hdz.trans (hzf.trans hfT))))
      ((mul_pos hK (lt_min hJ' hPi)).trans hPrice)) (sub_pos.mpr hyd)
  have hChi : J * (z - d) * (T - y) / ((d - y) * (T - d)) = χ := by
    unfold J χ
    field_simp [hl.ne', (sub_pos.mpr hyd).ne', (sub_pos.mpr (hdz.trans (hzf.trans hfT))).ne'] <;> ring
  rw [hChi] at hCut
  refine ⟨K, hK, hl, hJrel.1, hJpos, hCut, ?_⟩
  intro t ht
  have h₁ : Z < d - y := by linarith only [hdy, hZ_H, hk]
  have h₂ : Z < T - d := hzGap.trans (sub_lt_sub_right (hzf.trans hfT) d)
  have hAng := lastWordFlat_angle_lower hh hZ h₁ h₂ hy ht.1 ht.2
  have hC : Z * d / (d ^ 2 + 4 * h) =
      Z * k * (1 + c * k ^ 2 + H * k) / ((1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2) := by
    unfold d
    field_simp [hk.ne', (show 0 < d ^ 2 + 4 * h by positivity).ne',
      (show 0 < (1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2 by positivity).ne'] <;> ring
  rw [hC] at hAng
  unfold K
  linarith only [hAng]

end SPR.N7
