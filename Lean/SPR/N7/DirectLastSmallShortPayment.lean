import SPR.N7.DirectLastShortReturn
import SPR.N7.OriginLastWindowFees

/-!
# The short direct late interval pays half the interpolation charge

The actual two early pole products give a strict deficit. After
the reciprocal transport this deficit pays the moving-point fee,
and the middle position gives the required angular sign.
-/

namespace SPR.N7

/-- The same seven flat contacts pay the short physical fee. -/
theorem directLast_small_short_payment {p : Fin 3 → ℝ} {t : Fin 7 → ℝ}
    {u v w h T r : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hv : 4 / 3 ≤ v) (hh : 0 < h) (hw : w < h⁻¹) (hSum : 16 / 9 ≤ h + v)
    (h₀ : p 0 = u - u⁻¹) (h₁ : p 1 = v - v⁻¹) (h₂ : p 2 = w - w⁻¹)
    (ht : StrictMono t) (hxs : p 0 < t 0) (hay : t 1 < p 1) (hyc : p 1 < t 3)
    (hez : t 5 < p 2) (hzf : p 2 < t 6) (hfT : t 6 < T) (hShort : t 4 ≤ u + v)
    (hr : 0 < r)
    (hX : (t 0 - p 0) * (t 1 - p 0) * (t 6 - p 0) =
      r * (t 4 - p 0) * (t 5 - p 0) * lastWordFlatAmplitude (p 0))
    (hY : (p 1 - t 0) * (p 1 - t 1) * (t 6 - p 1) =
      r * (t 4 - p 1) * (t 5 - p 1) * lastWordFlatAmplitude (p 1)) :
    LastWordLongPayment p t T 1 (1 / 2) ∧
      3 / 2 ≤ 1 / 2 + (1 + lastWordFlatAngleIncrement T 1 (t 3)) := by
  have hsa := ht (by decide : (0 : Fin 7) < 1)
  have hcd := ht (by decide : (3 : Fin 7) < 4)
  have hde := ht (by decide : (4 : Fin 7) < 5)
  have hef := ht (by decide : (5 : Fin 7) < 6)
  have hyd := hyc.trans hcd
  have hdz := hde.trans hez
  have hT := hzf.trans hfT
  have hFee := directLast_flat_short_return hu huv hvw hv hh hw hSum
    (h₀ ▸ hxs) hsa (h₁ ▸ hay) (h₁ ▸ hyd) hShort hde hef hr (h₀ ▸ hX) (h₁ ▸ hY)
  let S := lastWordFlatAmplitude
  let m := (S (p 1) - S (p 0)) / (p 1 - p 0)
  let l := S (p 0) + m * (t 4 - p 0)
  let j := ((S (p 2) - S (p 1)) / (p 2 - p 1) - m) / (p 2 - p 0)
  let U (a : ℝ) := (a - t 0) * (a - t 1) / (a - p 0)
  let L₀ := (S (t 4) ^ 2 / S (p 1) ^ 2) / (U (t 4) / U (p 1))
  let J := j * (t 4 - p 0) * (t 4 - p 1) / l
  have hData : 0 < l ∧ 0 < J ∧ (1 / 2) * J < 1 - L₀ := by
    simpa only [l, J, j, m, L₀, U, h₀, h₁, h₂, S] using hFee
  obtain ⟨hl, hJ, hDef⟩ := hData
  have hslope : 0 < (T - p 1) * (1 - L₀) / (t 4 - p 1) :=
    div_pos (mul_pos (sub_pos.mpr (hyd.trans (hdz.trans hT)))
      ((mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hJ).trans hDef)) (sub_pos.mpr hyd)
  have hcut : (p 2 - t 4) / (T - t 4) ≤ 1 :=
    (div_le_one (sub_pos.mpr (hdz.trans hT))).mpr (sub_le_sub_right hT.le _)
  have hχ : j * (t 4 - p 0) * (p 2 - t 4) * (T - p 1) / (l * (T - t 4)) =
      J * ((p 2 - t 4) / (T - t 4)) * ((T - p 1) / (t 4 - p 1)) := by
    unfold J
    field_simp [hl.ne', (sub_pos.mpr hyd).ne', (sub_pos.mpr (hdz.trans hT)).ne'] <;> ring
  have hPaid : (1 / 2 : ℝ) *
      min 1 (j * (t 4 - p 0) * (p 2 - t 4) * (T - p 1) / (l * (T - t 4))) ≤
        (T - p 1) * (1 - L₀) / (t 4 - p 1) := by
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    rw [hχ, ← mul_assoc (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ)]
    have hC := mul_le_mul_of_nonneg_left hcut
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hJ.le)
    rw [mul_one] at hC
    have h := mul_le_mul_of_nonneg_right (hC.trans hDef.le)
      (div_nonneg (sub_pos.mpr (hyd.trans (hdz.trans hT))).le (sub_pos.mpr hyd).le)
    convert h using 1 <;> ring
  have hRatio : lastWordFlatLateHeight 1 (p 0) (t 0) (t 1) (p 1) /
      lastWordFlatLateHeight 1 (p 0) (t 0) (t 1) (t 4) = L₀ := by
    simpa only [L₀, S, lastWordFlatAmplitude, mul_one] using
      lastWordFlat_actual_height_ratio (h := (1 : ℝ)) zero_lt_one hxs hsa hay hyd
  refine ⟨⟨by simpa only [l, m, S, lastWordFlatAmplitude, mul_one] using hl, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hRatio]
    exact hslope
  · dsimp only
    rw [hRatio]
    simpa only [l, j, m, S, lastWordFlatAmplitude, mul_one] using hPaid
  · have hv₁ : 1 < v := (by norm_num : (1 : ℝ) < 4 / 3).trans_le hv
    have hy₀ : 0 < p 1 := by
      rw [h₁]
      exact sub_pos.mpr (((inv_lt_one₀ (zero_lt_one.trans hv₁)).mpr hv₁).trans hv₁)
    have hc₀ := hy₀.trans hyc
    have hcT := (hcd.trans hdz).trans hT
    unfold lastWordFlatAngleIncrement
    have h := div_nonneg (mul_nonneg (sub_pos.mpr hcT).le hc₀.le)
      (show 0 ≤ (t 3) ^ 2 + 4 * (1 : ℝ) by positivity)
    linarith only [h]

end SPR.N7
