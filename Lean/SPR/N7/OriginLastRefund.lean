import SPR.N7.OriginLastLateDistance

/-!
# The same early root returns a strictly positive part of the odd-width fee

The two early factors relate the physical fractional spacing to the
true late gap. The elementary comparison keeps the actual first
filled offset until the final interpolation estimate.
-/

namespace SPR.N7

/-- The physical early spacing dominates the refund from the first filled offset. -/
theorem originLast_refund_from_factors {D E F Y Z S T ℓ : ℝ}
    (hD : 0 < D) (hDE : D < E) (hEF : E < F)
    (hY : 0 < Y) (hYS : Y < S) (hZ : 0 < Z) (hFT : F ≤ T)
    (hℓ : 0 < ℓ) (hℓ₂ : ℓ ^ 2 ≤ 1 / 2)
    (hGap₁ : ℓ / (1 + ℓ) < (F - D) / D) (hGap₂ : (F - D) / D < 1)
    (he : Y * Z * F = D * E * S)
    (hg₁ : Z * (T - D) / (D * (T + Z)) < 1) :
    let g := Z * (T - D) / (D * (T + Z))
    ℓ / (1 + ℓ) < 4 * g / (1 + g) ^ 2 := by
  let g := Z * (T - D) / (D * (T + Z))
  let gf := Z * (F - D) / (D * (F + Z))
  let t := (F - D) / D
  let θ := ℓ / (1 + ℓ)
  let P (x : ℝ) := x / (1 + (1 + x) ^ 2)
  let g₀ := ℓ * (1 + ℓ) / (2 + 6 * ℓ + 5 * ℓ ^ 2)
  have hE := hD.trans hDE
  have hF := hE.trans hEF
  have hT := hF.trans_le hFT
  have hS := hY.trans hYS
  have hFD := sub_pos.mpr (hDE.trans hEF)
  have hθ : 0 < θ := div_pos hℓ (by positivity)
  have hg : 0 < g := by unfold g; positivity [sub_pos.mpr (hDE.trans hEF |>.trans_le hFT)]
  have ht := hθ.trans hGap₁
  have hgf : gf ≤ g := by
    apply (div_le_div_iff₀ (show 0 < D * (F + Z) by positivity)
      (show 0 < D * (T + Z) by positivity)).mpr
    linear_combination mul_nonneg (mul_nonneg hZ.le hD.le)
      (mul_nonneg (sub_nonneg.mpr hFT) (add_pos hD hZ).le)
  have hden : 0 < Y * F ^ 2 + D * E * S := by positivity
  have hG : gf = E * S * (F - D) / (Y * F ^ 2 + D * E * S) := by
    apply (div_eq_div_iff (by positivity : (D * (F + Z)) ≠ 0) hden.ne').mpr
    linear_combination (F - D) * F * he
  have hcut : P t < gf := by
    have hP : P t = (F - D) * D / (D ^ 2 + F ^ 2) := by
      unfold P t
      field_simp [hD.ne', (show 0 < D ^ 2 + F ^ 2 by positivity).ne',
        (show 0 < 1 + (1 + (F - D) / D) ^ 2 by positivity).ne'] <;> ring
    rw [hP, hG]
    apply (div_lt_div_iff₀ (by positivity) hden).mpr
    have h₁ := mul_lt_mul_of_pos_left hYS hD
    have h₂ := mul_lt_mul_of_pos_right hDE hS
    have h₃ := mul_pos (sub_pos.mpr (h₁.trans h₂)) (mul_pos hFD (sq_pos_of_pos hF))
    linear_combination h₃
  have hθ₁ : θ < 1 := hGap₁.trans hGap₂
  have hPθ : P θ = g₀ := by
    unfold P θ g₀
    field_simp [(show 0 < 1 + ℓ by positivity).ne',
      (show 0 < 2 + 6 * ℓ + 5 * ℓ ^ 2 by positivity).ne',
      (show 0 < 1 + (1 + ℓ / (1 + ℓ)) ^ 2 by positivity).ne'] <;> ring
  have hinc : P θ < P t := by
    unfold P
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hθt : θ * t < 1 := by
      have h := mul_lt_mul_of_pos_right hθ₁ ht
      linarith only [h, hGap₂]
    linear_combination mul_pos (sub_pos.mpr hGap₁) (show 0 < 2 - θ * t by linarith only [hθt])
  have hgg : g₀ < g := hPθ ▸ hinc.trans (hcut.trans_le hgf)
  have hg₀ : 0 < g₀ := by unfold g₀; positivity
  have hden₀ : 0 < 2 + 6 * ℓ + 5 * ℓ ^ 2 := by positivity
  have hℓ₄ : ℓ ^ 4 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (sq_nonneg ℓ) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hℓ₂
    nlinarith only [h]
  have hpoly : 0 ≤ 4 + 12 * ℓ + 3 * ℓ ^ 2 - 20 * ℓ ^ 3 - 16 * ℓ ^ 4 := by
    nlinarith only [hℓ₄, mul_nonneg hℓ.le (sub_nonneg.mpr hℓ₂), hℓ, sq_nonneg ℓ]
  have hPrice : θ ≤ 4 * g₀ / (1 + g₀) ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + g₀) ^ 2)).mpr
    unfold θ g₀
    refine le_of_mul_le_mul_right ?_ (show 0 < (1 + ℓ) * (2 + 6 * ℓ + 5 * ℓ ^ 2) ^ 2 by positivity)
    have hh : (ℓ / (1 + ℓ) * (1 + ℓ * (1 + ℓ) / (2 + 6 * ℓ + 5 * ℓ ^ 2)) ^ 2) *
        ((1 + ℓ) * (2 + 6 * ℓ + 5 * ℓ ^ 2) ^ 2) =
        ℓ * (2 + 6 * ℓ + 5 * ℓ ^ 2 + ℓ * (1 + ℓ)) ^ 2 := by
      field_simp [hden₀.ne', (show 0 < 1 + ℓ by positivity).ne'] <;> ring
    have hh' : (4 * (ℓ * (1 + ℓ) / (2 + 6 * ℓ + 5 * ℓ ^ 2))) *
        ((1 + ℓ) * (2 + 6 * ℓ + 5 * ℓ ^ 2) ^ 2) =
        4 * ℓ * (1 + ℓ) ^ 2 * (2 + 6 * ℓ + 5 * ℓ ^ 2) := by
      field_simp [hden₀.ne'] <;> ring
    rw [hh, hh']
    linear_combination mul_nonneg hℓ.le hpoly
  apply hPrice.trans_lt
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hp : g₀ * g < 1 := by
    have h := mul_lt_mul_of_pos_right (hgg.trans hg₁) hg
    linarith only [h, hg₁]
  linear_combination mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr hgg))
    (sub_pos.mpr hp)

/-- The two chord factors give the physical early charge after the refund. -/
theorem originLast_early_refund {g τ δ θ E : ℝ}
    (hg : 0 < g) (hτ : 0 < τ) (hτ₁ : τ < 1) (hδ : 0 < δ)
    (hθ : θ ≤ 4 * g / (1 + g) ^ 2)
    (hE : δ * g / ((1 - τ) * (g + τ)) < E) : δ * θ < E := by
  have hden := mul_pos (sub_pos.mpr hτ₁) (add_pos hg hτ)
  have hCompare : 4 * g / (1 + g) ^ 2 ≤ g / ((1 - τ) * (g + τ)) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    nlinarith only [mul_nonneg hg.le (sq_nonneg (1 - g - 2 * τ))]
  exact ((mul_le_mul_of_nonneg_left (hθ.trans hCompare) hδ.le).trans_eq
    (mul_div_assoc δ g ((1 - τ) * (g + τ))).symm).trans_lt hE

end SPR.N7
