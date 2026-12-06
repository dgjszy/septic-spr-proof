import SPR.N7.LastWordEarlyRootDistance

/-!
# The direct terminal polynomial pays the physical ratio price

The ratio comparison uses the same early square root on both
sides. Clearing the strictly positive denominators gives precisely
the polynomial tested on the direct terminal cube.
-/

namespace SPR.N7

/-- The exact strict polynomial comparison and the true early-root
bound imply the claimed threshold on the same late height ratio. -/
theorem directEnd_ratio_of_polynomial {k H X Dh Db B₀ B₁ B₂ N₀ N₁ E B L₀ : ℝ}
    (hk : 0 < k) (hDh : 0 < Dh) (hDb : 0 < Db) (hB₂ : 0 < B₂) (hN₀ : 0 < N₀)
    (hX : X = k * (k + H))
    (hT : X * N₁ / N₀ < 1)
    (hB : 0 ≤ B) (hBsq : B ^ 2 = B₀ * X / Db) (hB₁ : k * B₁ / B₂ ≤ B)
    (hF : (H + k) * B₂ * (E * N₀ + N₁ * Dh * (Db + B₀ * X)) <
      2 * B₁ * Dh * Db * (N₀ - X * N₁))
    (hL : 2 * B - X * E / (Dh * Db) < (1 - L₀) * (1 + B) ^ 2) :
    X * N₁ / N₀ < 1 - L₀ := by
  let T := X * N₁ / N₀
  let R := X * E / (Dh * Db)
  have hcut : 0 < 1 - T := sub_pos.mpr hT
  have he : R + T * (1 + B ^ 2) < 2 * (1 - T) * (k * B₁ / B₂) := by
    unfold R T
    rw [hBsq]
    let D := Dh * Db * (B₂ * N₀)
    have hden : 0 < D := mul_pos (mul_pos hDh hDb) (mul_pos hB₂ hN₀)
    apply lt_of_mul_lt_mul_right _ hden.le
    have hLHS :
        (X * E / (Dh * Db) + X * N₁ / N₀ * (1 + B₀ * X / Db)) * D =
          k * ((H + k) * B₂ * (E * N₀ + N₁ * Dh * (Db + B₀ * X))) := by
      calc
        _ = X * (B₂ * (E * N₀ + N₁ * Dh * (Db + B₀ * X))) := by
          unfold D
          field_simp [hDh.ne', hDb.ne', hB₂.ne', hN₀.ne'] <;> ring
        _ = _ := by
          conv_lhs => arg 1; rw [hX]
          ring
    have hRHS :
        (2 * (1 - X * N₁ / N₀) * (k * B₁ / B₂)) * D =
          k * (2 * B₁ * Dh * Db * (N₀ - X * N₁)) := by
      unfold D
      field_simp [hDh.ne', hDb.ne', hB₂.ne', hN₀.ne'] <;> ring
    rw [hLHS, hRHS]
    exact mul_lt_mul_of_pos_left hF hk
  have hp := he.trans_le (mul_le_mul_of_nonneg_left hB₁
    (mul_pos (by norm_num : 0 < (2 : ℝ)) hcut).le)
  have ht : T * (1 + B) ^ 2 < (1 - L₀) * (1 + B) ^ 2 := by
    change 2 * B - R < _ at hL
    nlinarith only [hp, hL]
  exact lt_of_mul_lt_mul_right ht (sq_nonneg _)

end SPR.N7
