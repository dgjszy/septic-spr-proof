import SPR.N7.DirectEndLongWindow
import SPR.N7.OriginLastLongDenominator
import SPR.N7.EndpointCertificate.ZeroEndStrictRatio

/-!
# The certified strict late fee with the actual early refund

The same three normalized poles determine the divided difference and
the first two early roots determine the strict height ratio. The
Bernstein comparison is invoked on those exact parameters.
-/

namespace SPR.N7

/-- The complete compensated fee comparison on the verified closed region. -/
theorem originLast_repaid_window {c k ℓ w M s a e f r : ℝ}
    (hk : k ∈ Set.Icc 0 (5 / 6)) (hk₀ : 0 < k)
    (hc : c ∈ Set.Icc (k / 2) (3 / 4)) (hℓ : ℓ ∈ Set.Icc 0 (5 / 7))
    (hℓ₀ : 0 < ℓ) (hw : k⁻¹ < w)
    (hWlo : 1 + (c + 2 * ℓ) * k ^ 2 ≤ k * w)
    (hWhi : k * w < (7 + 10 * ((1 + ℓ) * k ^ 2)) / 7)
    (hM : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c -
      (1 - c) / (c * w))
    (hhead : 2 * c * k < M) (hsa : s < a) (hef : e < f) (hr : 0 < r) :
    let h := 1 - c
    let x := c * k - h / (c * k)
    let y := k⁻¹ - h / k⁻¹
    let z := w - h / w
    let d := k⁻¹ + c * k + ℓ * k
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
    let a₀ := (S y - S x) / (y - x)
    let l := S x + a₀ * (d - x)
    let j := ((S z - S y) / (z - y) - a₀) / (z - x)
    let J := j * (d - x) * (d - y) / l
    let C := 1 - ℓ / (1 + ℓ) - (ℓ * k) * d / (d ^ 2 + 4 * h)
    x < s → a < y → d < e →
    (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y →
    0 < l ∧ 0 < J ∧ (0 < C → C * J < 1 - L₀) := by
  let h := 1 - c
  let x := c * k - h / (c * k)
  let y := k⁻¹ - h / k⁻¹
  let z := w - h / w
  let d := k⁻¹ + c * k + ℓ * k
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
  let a₀ := (S y - S x) / (y - x)
  let l := S x + a₀ * (d - x)
  let j := ((S z - S y) / (z - y) - a₀) / (z - x)
  let J := j * (d - x) * (d - y) / l
  let C := 1 - ℓ / (1 + ℓ) - (ℓ * k) * d / (d ^ 2 + 4 * h)
  change x < s → a < y → d < e →
    (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x →
    (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y →
    0 < l ∧ 0 < J ∧ (0 < C → C * J < 1 - L₀)
  intro hxs hay hde hX hY
  have hc₀ : 0 < c := (half_pos hk₀).trans_le hc.1
  have hc₁ : c < 1 := hc.2.trans_lt (by norm_num)
  have hk₁ : k < 1 := hk.2.trans_lt (by norm_num)
  have hh : 0 < h := sub_pos.mpr hc₁
  let H := ℓ * k
  have hH : 0 < H := mul_pos hℓ₀ hk₀
  have hH₁ : H < 1 := by
    unfold H
    calc
      ℓ * k ≤ (5 / 7 : ℝ) * (5 / 6) := mul_le_mul hℓ.2 hk.2 hk.1 (by norm_num)
      _ < 1 := by norm_num
  have hw₀ : 0 < w := (inv_pos.mpr hk₀).trans hw
  have hUV : c * k < k⁻¹ := by
    have he := mul_lt_mul_of_pos_right hc₁ hk₀
    rw [one_mul] at he
    exact he.trans (hk₁.trans ((one_lt_inv₀ hk₀).mpr hk₁))
  let t := k ^ 2
  let X := (1 + ℓ) * t
  let D := 1 + (c + ℓ) * t
  let Q := D ^ 2 + 4 * h * t
  let Dh := 1 + h * t
  let Dc := 1 + c * ℓ * t
  let W := 7 + 10 * X
  let B := W * (1 + 2 * h ^ 2 +
    (c * (1 + 2 * ℓ) + 2 * h * c * (1 + c)) * t) + 21 * h ^ 2 * t
  let L := 1 + (c - (1 - 2 * c) * ℓ) * t
  let C₀ := L * Q * B
  let C₁ := 4 * h * Dc * W * (Q - ℓ * (1 + ℓ) * t * D)
  let b := √((h + c ^ 2 * t) * X / (Dh * Dc))
  have hch : c + h = 1 := by unfold h; ring
  have hL' : 1 + (2 * c - 1) * H * k + c * k ^ 2 = L := by unfold L H t; ring
  obtain ⟨hL, hLx, hLy⟩ := directEnd_scaled_affine_reading hc₀ hc₁ hk₀ hk₁ hH hH₁
  rw [hL'] at hL hLy
  have hl : 0 < l := by
    change l = L / k at hLy
    rw [hLy]
    positivity
  have hJ := lastWordTerminal_exact_secant hc₀ hh hch hk₀ hk₁ hH hH₁ hUV hw
  have hX' : k * (k + H) = X := by unfold H X t; ring
  have hDc' : 1 + c * H * k = Dc := by unfold H Dc t; ring
  have hA : J = 2 * h * X * Dc / (lastWordTerminalDenominator h c k (k * w) * L) := by
    change l = S y + a₀ * (d - y) at hLx
    unfold J
    rw [hLx]
    have hd' : c * k + k⁻¹ + H = d := by unfold H d; ring
    simpa only [hL', hX', hDc', hd'] using hJ
  have hden : 0 < lastWordTerminalDenominator h c k (k * w) := by
    unfold lastWordTerminalDenominator
    positivity
  have hDc : 0 < Dc := by unfold Dc t; positivity
  have hX₀ : 0 < X := by unfold X t; positivity
  have hJ₀ : 0 < J := by rw [hA]; positivity
  refine ⟨hl, hJ₀, fun hC ↦ ?_⟩
  have hD : k * d = D := by unfold d D t; rw [mul_add, mul_add, mul_inv_cancel₀ hk₀.ne']; ring
  have hQ : 0 < Q := by unfold Q D t; positivity
  have hψ : (ℓ * k) * d / (d ^ 2 + 4 * h) = ℓ * t * D / Q := by
    have hQ' : Q = k ^ 2 * (d ^ 2 + 4 * h) := by unfold Q t; rw [← hD]; ring
    rw [hQ', mul_assoc, hD]
    field_simp [hk₀.ne', (show 0 < d ^ 2 + 4 * h by positivity).ne'] <;> ring
  have hC' : C = (Q - ℓ * (1 + ℓ) * t * D) / ((1 + ℓ) * Q) := by
    unfold C
    rw [hψ]
    field_simp [(show 0 < 1 + ℓ by positivity).ne', hQ.ne'] <;> ring
  have hDb := originLast_terminal_denominator hc₀ hc₁ hk₀ hℓ.1 hw₀ hWlo hWhi hM hhead
  change B / (2 * W) < _ at hDb
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 < B := by unfold B t; positivity
  have hBdiv : 0 < B / (2 * W) := by positivity
  have hJ' : J < 2 * h * X * Dc / (B / (2 * W) * L) := by
    rw [hA]
    exact div_lt_div_of_pos_left (by positivity) (mul_pos hBdiv hL)
      (mul_lt_mul_of_pos_right hDb hL)
  have hPrice := mul_lt_mul_of_pos_left hJ' hC
  have hVal : C * (2 * h * X * Dc / (B / (2 * W) * L)) = t * C₁ / C₀ := by
    rw [hC']
    unfold X C₁ C₀
    field_simp [hQ.ne', hB.ne', hW.ne', hL.ne', (show 0 < 1 + ℓ by positivity).ne'] <;> ring
  rw [hVal] at hPrice
  have hPoly := EndpointCertificate.zeroEnd_strict_ratio_on_region hk hk₀ hc hℓ hL
  change t * C₁ / C₀ < 1 - Q * (1 - c * t) / ((Dh ^ 2 * Dc) * (1 + b) ^ 2) at hPoly
  have hRoot := (directEnd_early_comparison hc₀ hc₁ hk₀ hk₁ hH hsa hef hxs hay hde ⟨r, hr, hX, hY⟩).1
  have hD' : 1 + c * k ^ 2 + H * k = D := by unfold D H t; ring
  rw [hD', hX', hDc'] at hRoot
  have hswap : Dc * Dh = Dh * Dc := mul_comm _ _
  change L₀ < Q * (1 - c * t) /
    ((Dh ^ 2 * Dc) * (1 + √((h + c ^ 2 * t) * X / (Dc * Dh))) ^ 2) at hRoot
  rw [hswap] at hRoot
  exact (hPrice.trans hPoly).trans (sub_lt_sub_left hRoot 1)

end SPR.N7
