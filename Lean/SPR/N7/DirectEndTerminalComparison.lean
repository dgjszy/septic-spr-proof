import SPR.N7.EndpointCertificate.DirectEndPricePositive
import SPR.N7.DirectEndPriceRatio
import SPR.N7.LastWordTerminalEarlyBound

/-!
# The direct terminal polynomial returns the exact moving-point threshold

The two bounds on the same terminal denominator define a weighted
mean. The exact rational threshold is the ratio appearing in the
certified polynomial, with strictly positive denominators.
-/

namespace SPR.N7

/-- The weighted harmonic expression pays the smaller of the two positive fees. -/
theorem lastWord_terminal_min_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ 3 * a * b / (2 * a + b) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * a + b)).mpr
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr h)]

/-- The two physical upper estimates have the same denominator
as the exact polynomial threshold. -/
theorem directEnd_threshold_identity {X U A Δ Z L G : ℝ}
    (hX : 0 < X) (hU : 0 < U) (hΔ : 0 < Δ) (hL : 0 < L) (hG : 0 < G)
    (hZ : 0 ≤ Z) :
    let Q := X * U + Z
    let J := G * X / L
    let Pi := X * U / Q
    let K := 1 / 2 - Z * A / (U * Δ)
    let N₀ := 2 * Δ * (2 * G * Q + U * L)
    let N₁ := 3 * G * (U * Δ - 2 * Z * A)
    K * (3 * J * Pi / (2 * J + Pi)) = X * N₁ / N₀ := by
  let Q := X * U + Z
  let J := G * X / L
  let Pi := X * U / Q
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg (mul_pos hX hU) hZ
  have hJ : 0 < J := div_pos (mul_pos hG hX) hL
  have hPi : 0 < Pi := div_pos (mul_pos hX hU) hQ
  have hden : 0 < 2 * G * Q + U * L := by positivity
  have he : 3 * J * Pi / (2 * J + Pi) = 3 * G * X * U / (2 * G * Q + U * L) := by
    apply (div_eq_div_iff (by positivity : (2 * J + Pi) ≠ 0) hden.ne').mpr
    unfold J Pi
    field_simp [hL.ne', hQ.ne'] <;> ring
  change (1 / 2 - Z * A / (U * Δ)) * (3 * J * Pi / (2 * J + Pi)) =
    X * (3 * G * (U * Δ - 2 * Z * A)) / (2 * Δ * (2 * G * Q + U * L))
  rw [he]
  field_simp [hU.ne', hΔ.ne', hden.ne'] <;> ring

/-- The certified direct price implies the strict terminal fee
comparison on the actual normalized long late parameter range. -/
theorem directEnd_comparison {c k H B L₀ : ℝ}
    (hc : 0 ≤ c) (hc₁ : c ≤ 13 / 15) (hk : 0 < k) (hk₁ : k < 1)
    (hH : 0 < H) (hH₁ : H < 1) (hB : 0 ≤ B)
    (hbsq :
      let h := 1 - c
      let X := k * (k + H)
      let Dc := 1 + c * H * k
      let Dh := 1 + h * k ^ 2
      B ^ 2 = (h + c ^ 2 * k ^ 2) * X / (Dc * Dh))
    (hroot :
      let h := 1 - c
      let X := k * (k + H)
      let Dc := 1 + c * H * k
      let Dh := 1 + h * k ^ 2
      let E := 1 + H * k - 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
      2 * B - X * E / (Dh * (Dc * Dh)) < (1 - L₀) * (1 + B) ^ 2) :
    let h := 1 - c
    let X := k * (k + H)
    let Dc := 1 + c * H * k
    let A := 1 + c * k ^ 2 + H * k
    let U := A + H * k
    let Δ := A ^ 2 + 4 * h * k ^ 2
    let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
    let Z := H * (1 - h * H * k / U)
    let W := U + c * k ^ 2
    let B₀ := h + c ^ 2 * k ^ 2
    let D₀ := 1 + c * k ^ 2 + 2 * c * H * k
    let D₁ := 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 - 4 * c * h * k ^ 2 * B₀ / W
    let J := 2 * h * X * Dc / (((3 * D₀ + 2 * D₁) / 5) * L)
    let Pi := (k + H) / (k + H + Z)
    let K := 1 / 2 - Z * k * A / Δ
    0 < K ∧ 0 < J ∧ 0 < Pi ∧ K * min J Pi < 1 - L₀ := by
  let h := 1 - c
  let X := k * (k + H)
  let Dc := 1 + c * H * k
  let Dh := 1 + h * k ^ 2
  let Db := Dc * Dh
  let B₀ := h + c ^ 2 * k ^ 2
  let A := 1 + c * k ^ 2 + H * k
  let U := A + H * k
  let Z₁ := U - h * H * k
  let Δ := A ^ 2 + 4 * h * k ^ 2
  let L := 1 + (2 * c - 1) * H * k + c * k ^ 2
  let Z := H * (1 - h * H * k / U)
  let E := 1 + H * k - 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
  let W := U + c * k ^ 2
  let D₀ := 1 + c * k ^ 2 + 2 * c * H * k
  let D₁ := 2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2 - 4 * c * h * k ^ 2 * B₀ / W
  let j₀ := (3 * D₀ * W + 2 * (W * (2 * h ^ 2 + 2 * c * h * (1 + c) * k ^ 2) -
    4 * c * h * k ^ 2 * B₀)) * L
  let j₁ := 10 * h * Dc * W
  let N₀ := 2 * Δ * (2 * j₁ * (X * U + k * H * Z₁) + U * j₀)
  let N₁ := 3 * j₁ * (U * Δ - 2 * H * k * Z₁ * A)
  let B₁ := 2 * (4 + 11 * B₀) * (9 * k + 5 * H)
  let B₂ := 15 * (Dc + Dh) * (9 * k + H)
  let J := 2 * h * X * Dc / (((3 * D₀ + 2 * D₁) / 5) * L)
  let Pi := (k + H) / (k + H + Z)
  let K := 1 / 2 - Z * k * A / Δ
  have hh : 0 < h := by unfold h; linarith only [hc₁]
  have hh₁ : h ≤ 1 := sub_le_self _ hc
  have hc_lt : c < 1 := lt_of_le_of_lt hc₁ (by norm_num)
  have hX : 0 < X := by unfold X; positivity
  have hDc : 0 < Dc := by unfold Dc; positivity
  have hDh : 0 < Dh := by unfold Dh; positivity
  have hA : 0 < A := by unfold A; positivity
  have hU : 0 < U := by unfold U; positivity
  have hW : 0 < W := by unfold W; positivity
  have hΔ : 0 < Δ := by unfold Δ; positivity
  have hLH : H * k < 1 := by
    exact (mul_lt_mul_of_pos_right hH₁ hk).trans_le (by simpa only [one_mul] using hk₁.le)
  have hck : c * k ^ 2 < 1 := by
    have hs : k ^ 2 < 1 := by
      nlinarith only [mul_pos (sub_pos.mpr hk₁) (show 0 < 1 + k by positivity)]
    have hm := mul_lt_mul_of_pos_right hc_lt (sq_pos_of_pos hk)
    rw [one_mul] at hm
    exact hm.trans hs
  have hL : 0 < L := by
    unfold L
    have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc) hH.le) hk.le
    nlinarith only [hLH, h, mul_nonneg hc (sq_nonneg k)]
  have hZ₁ : 0 < Z₁ := by
    unfold Z₁ U
    have he := mul_le_mul_of_nonneg_right hh₁ (mul_pos hH hk).le
    linarith only [he, hA]
  have hZeq : Z = H * Z₁ / U := by
    unfold Z Z₁
    field_simp [hU.ne'] <;> ring
  have hZ : 0 < Z := hZeq.symm ▸ div_pos (mul_pos hH hZ₁) hU
  have hZH : Z < H := by
    have hp := div_pos (mul_pos (mul_pos hh hH) hk) hU
    unfold Z
    nlinarith only [mul_pos hH hp]
  have hK : 0 < K := by
    unfold K
    have hZk := mul_lt_mul_of_pos_right hZH hk
    have hAk : 2 * H * k < A := by
      unfold A
      linarith only [hLH, mul_nonneg hc (sq_nonneg k)]
    have h := mul_lt_mul_of_pos_right (show 2 * Z * k < A by linarith only [hZk, hAk]) hA
    have hp := (div_lt_iff₀ hΔ).mpr (show Z * k * A < (1 / 2) * Δ by
      unfold Δ
      nlinarith only [h, mul_nonneg hh.le (sq_nonneg k)])
    linarith only [hp]
  have hK₁ : K < 1 / 2 := sub_lt_self _ (div_pos (mul_pos (mul_pos hZ hk) hA) hΔ)
  have hPi : 0 < Pi := div_pos (add_pos hk hH) (add_pos (add_pos hk hH) hZ)
  have hPi₁ : Pi ≤ 1 := (div_le_one (add_pos (add_pos hk hH) hZ)).mpr
    (le_add_of_nonneg_right hZ.le)
  have hB₀_lo : (2 / 15 : ℝ) ≤ B₀ := by
    unfold B₀ h
    linarith only [hc₁, mul_nonneg (sq_nonneg c) (sq_nonneg k)]
  have hB₀_hi : B₀ ≤ 1 := by
    unfold B₀ h
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hck.le)]
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hD₁ : 0 < D₁ := by
    have hW₁ : 1 ≤ W := by
      unfold W U A
      linarith only [mul_nonneg hc (sq_nonneg k), mul_nonneg hH.le hk.le]
    have hf : B₀ / W ≤ 1 := (div_le_one hW).mpr (hB₀_hi.trans hW₁)
    have hb := mul_le_mul_of_nonneg_left hf (show 0 ≤ 4 * c * h * k ^ 2 by positivity)
    have he : 4 * c * h * k ^ 2 * B₀ / W = (4 * c * h * k ^ 2) * (B₀ / W) := by ring
    have hpos := mul_pos (sq_pos_of_pos hh) (sub_pos.mpr hck)
    have hch : c + h = 1 := by unfold h; ring
    unfold D₁
    rw [he]
    nlinarith only [hb, hpos, congrArg (fun t : ℝ ↦ t * (c * h * k ^ 2)) hch]
  have hJ : 0 < J := by unfold J; positivity
  have hj₀_eq : j₀ = (3 * D₀ + 2 * D₁) * W * L := by
    unfold j₀ D₁
    field_simp [hW.ne'] <;> ring
  have hj₀ : 0 < j₀ := by rw [hj₀_eq]; positivity
  have hj₁ : 0 < j₁ := by unfold j₁; positivity
  have hN₀ : 0 < N₀ := by unfold N₀; positivity
  have hB₂ : 0 < B₂ := by unfold B₂; positivity
  have hJ_eq : J = j₁ * X / j₀ := by
    unfold J j₁
    rw [hj₀_eq]
    have h := add_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hD₀)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hD₁)
    field_simp [h.ne', hW.ne', hL.ne'] <;> ring
  have hPi_eq : Pi = X * U / (X * U + k * H * Z₁) := by
    unfold Pi
    rw [hZeq]
    have hd := add_pos (mul_pos hX hU) (mul_pos (mul_pos hk hH) hZ₁)
    field_simp [hU.ne', hd.ne', (add_pos (add_pos hk hH) (div_pos (mul_pos hH hZ₁) hU)).ne']
    unfold X
    ring
  have hK_eq : K = 1 / 2 - (k * H * Z₁) * A / (U * Δ) := by
    unfold K
    rw [hZeq]
    field_simp [hU.ne', hΔ.ne'] <;> ring
  have hN_eq : K * (3 * J * Pi / (2 * J + Pi)) = X * N₁ / N₀ := by
    rw [hJ_eq, hPi_eq, hK_eq]
    have he := directEnd_threshold_identity hX hU hΔ hj₀ hj₁
      (mul_pos (mul_pos hk hH) hZ₁).le (A := A)
    simpa only [N₁, N₀, show k * H * Z₁ = H * k * Z₁ by ring,
      show 2 * (H * k * Z₁) = 2 * H * k * Z₁ by ring] using he
  have hHarm : 3 * J * Pi / (2 * J + Pi) ≤ 3 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * J + Pi)).mpr
    have he := mul_le_mul_of_nonneg_left hPi₁ (show 0 ≤ 3 * J by positivity)
    linarith only [he, hPi]
  have hN_lt : X * N₁ / N₀ < 1 := by
    rw [← hN_eq]
    have hp := mul_le_mul_of_nonneg_left hHarm hK.le
    linarith only [hp, hK₁]
  have hF := EndpointCertificate.directEndPrice_pos ⟨hc, hc₁⟩ hk hk₁.le ⟨hH.le, hH₁.le⟩
  have hF' : (H + k) * B₂ * (E * N₀ + N₁ * Dh * (Db + B₀ * X)) <
      2 * B₁ * Dh * Db * (N₀ - X * N₁) := by
    apply sub_pos.mp
    change 0 < EndpointCertificate.directEndPrice (fun z : ℤ ↦ (z : ℝ)) c k H at hF
    simpa only [EndpointCertificate.directEndPrice, Int.cast_ofNat, Int.cast_one,
      X, E, N₀, N₁, j₀, j₁, B₁, B₂, D₀, Dh, Dc, Db, B₀, U, A, Z₁, Δ, L, W, h,
      add_comm k H] using hF
  have hB_bound : k * B₁ / B₂ ≤ B :=
    directEnd_early_root_lower hB₀_lo hB₀_hi hk hH.le hDc hDh hB hbsq
  have hStrict := directEnd_ratio_of_polynomial hk hDh (mul_pos hDc hDh) hB₂ hN₀ rfl
    hN_lt hB hbsq hB_bound hF' hroot
  rw [← hN_eq] at hStrict
  exact ⟨hK, hJ, hPi, (mul_le_mul_of_nonneg_left (lastWord_terminal_min_le hJ hPi) hK.le).trans_lt hStrict⟩

end SPR.N7
