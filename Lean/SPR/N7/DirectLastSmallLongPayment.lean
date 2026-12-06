import SPR.N7.DirectEndLongWindow
import SPR.N7.DirectLastHighOriginHead
import SPR.N7.LastWordLongOffsetReadout
import SPR.N7.OriginLastWindowFees
import SPR.N7.DirectLastNormalizedMiddle

/-!
# The long direct late window pays the full physical fee

The two true filled roots determine the normalized offset and its
product. The true first pole height and both signed products are
preserved by that same normalization.
-/

namespace SPR.N7

/-- The unscaled direct first estimate gives the single normalized
early-height bound demanded by the terminal comparison. -/
theorem directLast_small_long_head {u w l h s : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hl : 0 < l) (hL : h = 1 / l ^ 2)
    (hHead : 2 * u - 2 * (1 + u ^ 2) / (w + u) < s) :
    2 * (u / l) - 2 * (h + (u / l) ^ 2) / (w / l + u / l) < s / l := by
  have hD : 0 < w + u := add_pos hw hu
  have hD' : 0 < w / l + u / l := add_pos (div_pos hw hl) (div_pos hu hl)
  have he : (2 * u - 2 * (1 + u ^ 2) / (w + u)) / l =
      2 * (u / l) - 2 * (h + (u / l) ^ 2) / (w / l + u / l) := by
    rw [hL, ← add_div]
    field_simp [hl.ne', hD.ne'] <;> ring
  rw [← he]
  exact div_lt_div_of_pos_right hHead hl

/-- The actual positive normalized scale and long-offset readings
give a payment compatible with the original real quadratic odd width. -/
theorem directLast_small_long_payment {p : Fin 3 → ℝ} {t : Fin 7 → ℝ}
    {u v w g h₀ T r : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hh₀ : 0 < h₀) (hh₁ : h₀ < 1) (hu₁ : u < (1 - h₀) / (1 + h₀))
    (hv₀ : 4 / 3 < v) (hSum : 16 / 9 < h₀ + v) (hP : u * v < 13 / 2)
    (hg : 0 ≤ g) (ht : StrictMono t)
    (hxs : p 0 < t 0) (hay : t 1 < p 1) (hyc : p 1 < t 3)
    (hzf : p 2 < t 6) (hfT : t 6 < T) (hr : 0 < r)
    (hp₀ : p 0 = (u - u⁻¹) / √(1 + u * v))
    (hp₁ : p 1 = (v - v⁻¹) / √(1 + u * v))
    (hp₂ : p 2 = (w - w⁻¹) / √(1 + u * v))
    (hNd : u + v < t 4 * √(1 + u * v))
    (hd : directFilledQuadratic u v w g (t 4 * √(1 + u * v)) = 0)
    (he : directFilledQuadratic u v w g (t 5 * √(1 + u * v)) ≤ 0)
    (hHead : 2 * u - 2 * (1 + u ^ 2) / (w + u) < t 0 * √(1 + u * v))
    (hHeight : t 0 * √(1 + u * v) < directLastFirstHeight u v w)
    (hX : (t 0 - p 0) * (t 1 - p 0) * (t 6 - p 0) =
      r * (t 4 - p 0) * (t 5 - p 0) * √((p 0) ^ 2 + 4 * (1 / (√(1 + u * v)) ^ 2)))
    (hY : (p 1 - t 0) * (p 1 - t 1) * (t 6 - p 1) =
      r * (t 4 - p 1) * (t 5 - p 1) * √((p 1) ^ 2 + 4 * (1 / (√(1 + u * v)) ^ 2))) :
    ∃ A > 0, LastWordLongPayment p t T (1 / (√(1 + u * v)) ^ 2) A ∧
      3 / 2 ≤ A + (1 + lastWordFlatAngleIncrement T (1 / (√(1 + u * v)) ^ 2) (t 3)) := by
  let l := √(1 + u * v)
  let h := (1 + u * v)⁻¹
  let c := 1 - h
  let k := l / v
  let W := w / l
  let N := k⁻¹ + c * k
  let H := t 4 - N
  let J := (w - g - t 4 * l) / l
  let ζ := H * J
  let M := (p 0 + p 1 + p 2 + (u * v * w - (u * v * w)⁻¹) / l) / 2
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hP₀ := add_pos zero_lt_one (mul_pos hu hv)
  have hl := Real.sqrt_pos.mpr hP₀
  have hl₂ : l ^ 2 = 1 + u * v := Real.sq_sqrt hP₀.le
  have hEq : h = 1 / l ^ 2 := by rw [hl₂, one_div]
  have hhc : 1 - c = h := by unfold c; ring
  obtain ⟨hh, hc, _, hk, hx', hy', hz', hN, _, hM'⟩ :=
    lastWordFlat_scaled_readings hu hv hw
  change (u + v) / l = N at hN
  have hxp : p 0 = c * k - h / (c * k) := hp₀.trans hx'
  have hyp : p 1 = k⁻¹ - h / k⁻¹ := by rw [hp₁, hy', div_inv_eq_mul]
  have hzp : p 2 = W - h / W := hp₂.trans hz'
  have hM : 2 * M = W / h + (c - h) * N / c - h / (c * W) := by
    unfold M
    rw [hp₀, hp₁, hp₂]
    exact hM'
  have hd₄ : t 4 = k⁻¹ + c * k + H := by unfold H N; ring
  have hW : 0 < W := div_pos hw hl
  have hc₁ : c ≤ 13 / 15 := by
    have hBound := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 15 / 2) hP₀).mpr
      (show 1 + u * v < 15 / 2 by linarith only [hP])
    norm_num at hBound
    unfold c h
    linarith only [hBound]
  have hwindow := directLast_normalized_middle_bound hh₀ hh₁ hu hu₁ hv₀ hSum
  have hk₁ : k < 1 := by
    apply (div_lt_one hv).mpr
    exact (sq_lt_sq₀ hl.le hv.le).mp (hl₂.symm ▸ hwindow)
  have htde := ht (by decide : (4 : Fin 7) < 5)
  have hoff := lastWord_flat_long_offset_readout hu hv hw hg hNd
    (mul_lt_mul_of_pos_right htde hl) hd he
  have ht₄ : t 4 * l / l = t 4 := mul_div_cancel_right₀ _ hl.ne'
  dsimp only at hoff
  rw [ht₄, hN] at hoff
  have hG : 0 < H ∧ H < 1 ∧ H < J ∧ ζ ≤ 1 ∧ W = N + H + J + h * (1 - ζ) / W :=
    ⟨hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.2⟩
  obtain ⟨hH, hH₁, hHJ, hζ₁, hSum'⟩ := hG
  have hζ : H ^ 2 < ζ := by unfold ζ; simpa only [pow_two] using mul_lt_mul_of_pos_left hHJ hH
  have hSumW : W = N + H + ζ / H + h * (1 - ζ) / W := by
    simpa only [ζ, mul_comm H J, mul_div_cancel_right₀ _ hH.ne'] using hSum'
  have hck : c * k = u / l := by
    have hc' : c = u * v / (1 + u * v) := by unfold c h; field_simp [hP₀.ne']; ring
    rw [hc', ← hl₂]
    unfold k
    field_simp [hl.ne', hv.ne'] <;> ring
  have hHead' : 2 * (u / l) - 2 * (h + (u / l) ^ 2) / (W + u / l) < t 0 := by
    have hh := directLast_small_long_head hu hw hl hEq hHead
    change 2 * (u / l) - 2 * (h + (u / l) ^ 2) / (W + u / l) < t 0 * l / l at hh
    rwa [show t 0 * l / l = t 0 from mul_div_cancel_right₀ _ hl.ne'] at hh
  have hM₁ : t 0 < M := by
    have hMread : M = directLastFirstHeight u v w / l := by
      unfold M directLastFirstHeight
      rw [hp₀, hp₁, hp₂]
      ring
    rw [hMread]
    exact (lt_div_iff₀ hl).mpr hHeight
  have hHeadM : 2 * c * k - 2 * (h + c ^ 2 * k ^ 2) / (W + c * k) < M := by
    rw [mul_assoc (2 : ℝ), ← mul_pow, hck]
    exact hHead'.trans hM₁
  have hyBound : (7 / 12 : ℝ) * √h ≤ p 1 := by
    have hsv : √h = l⁻¹ := by rw [hEq, Real.sqrt_div (by norm_num), Real.sqrt_one,
      Real.sqrt_sq hl.le, one_div]
    rw [hsv, hp₁]
    apply (le_div_iff₀ hl).mpr
    have hiv := (inv_lt_inv₀ hv (by norm_num : (0 : ℝ) < 4 / 3)).mpr hv₀
    norm_num at hiv
    nlinarith only [hiv, hv₀, inv_mul_cancel₀ hl.ne']
  have hsa := ht (by decide : (0 : Fin 7) < 1)
  have hef := ht (by decide : (5 : Fin 7) < 6)
  have hDX := directEnd_long_window_payment (c := c) (k := k) (H := H) (w := W) (M := M)
    (ζ := ζ) hc hc₁ hk hk₁ hH hH₁ hW hζ hζ₁
    (by rw [hhc]; exact hSumW) (by rw [hhc]; exact hM)
    (by rw [hhc]; exact hHeadM) hsa hef hfT hr
  dsimp only at hDX
  rw [hhc, ← hxp, ← hyp, ← hzp, ← hd₄] at hDX
  obtain ⟨A, hA, hAff, _, hSlope, hPaid, hAngle⟩ := hDX hxs hay htde hzf hyBound
    (by simpa only [hEq] using hX) (by simpa only [hEq] using hY)
  have hRatio := lastWordFlat_actual_height_ratio hh hxs hsa hay
    (hyc.trans (ht (by decide : (3 : Fin 7) < 4)))
  refine ⟨A, hA, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hEq]
    exact hAff
  · dsimp only
    rw [← hEq, hRatio]
    exact hSlope
  · dsimp only
    rw [← hEq, hRatio]
    exact hPaid
  · rw [← hEq]
    exact (hAngle (t 3) ⟨hyc.le, (ht (by decide : (3 : Fin 7) < 4)).le⟩).le

end SPR.N7
