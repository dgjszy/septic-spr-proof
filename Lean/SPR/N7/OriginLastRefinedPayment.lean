import SPR.N7.OriginLastWindowFees

/-!
# The strict compensated late gap pays the refined physical fee

The same normalization used by the initial fee yields the exact
parameters for the verified strict ratio. Its physical cost adds to
the angular term over the full late window.
-/

namespace SPR.N7

/-- A strict coherent late gap upgrades the actual moving-point allowance. -/
theorem LastWordZeroConstantLongReadout.refined_payment
    {p : Fin 3 → ℝ} {x : Fin 7 → ℝ} {C : LastWordZeroConstantChart p x}
    (A : LastWordZeroConstantLongReadout C) :
    let q (i : Fin 3) := lastWordLongNode C.center C.scale A.l (p i)
    let a (i : Fin 7) := lastWordLongNode C.center C.scale A.l (x i)
    let T := C.center / A.l
    let h := 1 - A.c
    let θ := (A.H / A.k) / (1 + A.H / A.k)
    StrictMono a → q 0 < a 0 → a 1 < q 1 → q 1 < a 3 →
    a 5 < q 2 → q 2 < a 6 → a 6 < T →
    a 6 - a 4 < (√(2 : ℝ) - 1) * (a 4 - q 1) →
    (∃ K > 0, LastWordLongPayment q a T h K) →
    ∃ K ≥ 0, LastWordLongPayment q a T h K ∧
      2 - θ < K + (1 + lastWordFlatAngleIncrement T h (a 3)) ∧
      (A.H / A.k) ^ 2 ≤ 1 / 2 ∧ A.H < a 6 - a 4 := by
  let q (i : Fin 3) := lastWordLongNode C.center C.scale A.l (p i)
  let a (i : Fin 7) := lastWordLongNode C.center C.scale A.l (x i)
  let T := C.center / A.l
  let h := 1 - A.c
  let ℓ := A.H / A.k
  let θ := ℓ / (1 + ℓ)
  change StrictMono a → q 0 < a 0 → a 1 < q 1 → q 1 < a 3 →
    a 5 < q 2 → q 2 < a 6 → a 6 < T →
    a 6 - a 4 < (√(2 : ℝ) - 1) * (a 4 - q 1) →
    (∃ K > 0, LastWordLongPayment q a T h K) →
    ∃ K ≥ 0, LastWordLongPayment q a T h K ∧
      2 - θ < K + (1 + lastWordFlatAngleIncrement T h (a 3)) ∧
      ℓ ^ 2 ≤ 1 / 2 ∧ A.H < a 6 - a 4
  intro hx hxs hay hyc hez hzf hfT hGap hPaid
  obtain ⟨K₀, hK₀, P₀⟩ := hPaid
  have hh : 0 < h := sub_pos.mpr (A.c_upper.trans (by norm_num))
  have hx₀ : q 0 = A.c * A.k - h / (A.c * A.k) := A.first
  have hy₀ : q 1 = A.k⁻¹ - h / A.k⁻¹ := A.middle
  have hz₀ : q 2 = A.w - h / A.w := A.last
  have hd₀ : a 4 = A.k⁻¹ + A.c * A.k + A.H := A.late
  have hdy : a 4 - q 1 = A.H + A.k := by
    rw [hd₀, hy₀, div_inv_eq_mul]
    unfold h
    ring
  have hcd := hx (show (3 : Fin 7) < 4 by decide)
  have hde := hx (show (4 : Fin 7) < 5 by decide)
  have hyd := hyc.trans hcd
  have hdz := hde.trans hez
  have hdT := hdz.trans (hzf.trans hfT)
  have hdy' := sub_pos.mpr hyd
  have hTd := sub_pos.mpr hdT
  have hz := hzf
  rw [hz₀] at hz
  have hdz' := hdz
  rw [hz₀, hd₀] at hdz'
  have hGap' := hGap
  rw [hdy, hd₀] at hGap'
  obtain ⟨hk, hc, hℓ, hℓ₂, hℓ₁, hTail, hWlo, hWhi⟩ :=
    originLast_small_window A.c_pos A.c_upper A.k_pos A.H_pos A.offsets A.product A.w_pos
      A.g_nonneg A.sum A.frozen A.middle_sum A.middle_sum_small A.head_height A.first_height
      A.middle_square A.first_square A.small_disjunction hdz' hz hGap' A.cubic_nonpos
  rw [← hd₀] at hTail
  have hℓ₀ : 0 < ℓ := div_pos A.H_pos A.k_pos
  have hℓk : ℓ * A.k = A.H := div_mul_cancel₀ _ A.k_pos.ne'
  let Y := A.H * a 4 / ((a 4) ^ 2 + 4 * h)
  let K := max 0 (1 - θ - Y)
  have hK : 0 ≤ K := le_max_left _ _
  have hA3 := lastWordFlat_angle_lower hh A.H_pos
    (by rw [hdy]; exact lt_add_of_pos_right _ A.k_pos)
    (hTail.trans (sub_lt_sub_right hfT (a 4))) A.middle_bound hyc.le hcd.le
  have hAngle : 2 - θ < K + (1 + lastWordFlatAngleIncrement T h (a 3)) := by
    have hD : 1 - θ - Y ≤ K := le_max_right _ _
    linarith only [hD, hA3]
  refine ⟨K, hK, ⟨P₀.affine, P₀.slope, ?_⟩, hAngle, hℓ₂, hTail⟩
  by_cases hC : 0 < 1 - θ - Y
  · let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let U (t : ℝ) := (t - a 0) * (t - a 1) / (t - q 0)
    let L₀ := (S (a 4) ^ 2 / S (q 1) ^ 2) / (U (a 4) / U (q 1))
    let b := (S (q 1) - S (q 0)) / (q 1 - q 0)
    let l := S (q 0) + b * (a 4 - q 0)
    let j := ((S (q 2) - S (q 1)) / (q 2 - q 1) - b) / (q 2 - q 0)
    let J := j * (a 4 - q 0) * (a 4 - q 1) / l
    let χ := j * (a 4 - q 0) * (q 2 - a 4) * (T - q 1) / (l * (T - a 4))
    let sD := (T - q 1) * (1 - L₀) / (a 4 - q 1)
    have hK' : K = 1 - θ - Y := max_eq_right hC.le
    have hX := A.first_product
    have hY := A.middle_product
    change (a 0 - q 0) * (a 1 - q 0) * (a 6 - q 0) =
      (a 4 - q 0) * (a 5 - q 0) * S (q 0) at hX
    change (q 1 - a 0) * (q 1 - a 1) * (a 6 - q 1) =
      (a 4 - q 1) * (a 5 - q 1) * S (q 1) at hY
    have hdℓ : a 4 = A.k⁻¹ + A.c * A.k + ℓ * A.k := by rw [hℓk]; exact hd₀
    have hFee : 0 < l ∧ 0 < J ∧ K * J < 1 - L₀ := by
      rw [hK']
      dsimp only [l, J, j, b, L₀, U, S, Y, θ]
      rw [hx₀, hy₀, hz₀, hdℓ, ← hℓk]
      rw [hx₀, hdℓ] at hX
      rw [hy₀, hdℓ] at hY
      have hRepaid := originLast_repaid_window hk A.k_pos hc hℓ hℓ₀ A.w_pos hWlo hWhi
        A.head_height A.first_height (hx (by decide : (0 : Fin 7) < 1))
        (hx (by decide : (5 : Fin 7) < 6)) zero_lt_one
        (hx₀ ▸ hxs) (hy₀ ▸ hay) (hdℓ ▸ hde)
        (by simpa only [one_mul] using hX) (by simpa only [one_mul] using hY)
      exact ⟨hRepaid.1, hRepaid.2.1, hRepaid.2.2 (by
        change 0 < 1 - θ - (ℓ * A.k) * (A.k⁻¹ + A.c * A.k + ℓ * A.k) /
          ((A.k⁻¹ + A.c * A.k + ℓ * A.k) ^ 2 + 4 * h)
        rw [← hdℓ, hℓk]
        exact hC)⟩
    have hCost : χ = J * (q 2 - a 4) * (T - q 1) / ((a 4 - q 1) * (T - a 4)) := by
      unfold χ J
      field_simp [hFee.1.ne', hdy'.ne', hTd.ne'] <;> ring
    have hcut : (q 2 - a 4) / (T - a 4) ≤ 1 :=
      (div_le_one hTd).mpr (sub_le_sub_right (hzf.trans hfT).le _)
    have hMove : K * min 1 χ ≤ sD := by
      apply (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) χ) hK).trans
      rw [hCost]
      have hs : 0 < (T - q 1) / (a 4 - q 1) := div_pos (sub_pos.mpr (hyd.trans hdT)) hdy'
      have hread : J * (q 2 - a 4) * (T - q 1) / ((a 4 - q 1) * (T - a 4)) =
          J * ((q 2 - a 4) / (T - a 4)) * ((T - q 1) / (a 4 - q 1)) := by
        field_simp [hdy'.ne', hTd.ne'] <;> ring
      rw [hread, ← mul_assoc K]
      have hcut' := mul_le_mul_of_nonneg_left hcut (mul_nonneg hK hFee.2.1.le)
      rw [mul_one] at hcut'
      have h := mul_le_mul_of_nonneg_right (hcut'.trans hFee.2.2.le) hs.le
      unfold sD
      simpa only [← mul_div_assoc, ← mul_assoc K J, mul_comm (1 - L₀) (T - q 1)] using h
    have hRatio : lastWordFlatLateHeight h (q 0) (a 0) (a 1) (q 1) /
        lastWordFlatLateHeight h (q 0) (a 0) (a 1) (a 4) = L₀ :=
      lastWordFlat_actual_height_ratio hh hxs (hx (by decide : (0 : Fin 7) < 1)) hay hyd
    dsimp only
    rw [hRatio]
    exact hMove
  · have hKz : K = 0 := max_eq_left (le_of_not_gt hC)
    dsimp only
    rw [hKz, zero_mul]
    exact P₀.slope.le

end SPR.N7
