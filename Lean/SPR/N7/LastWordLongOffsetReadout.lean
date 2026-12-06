import SPR.N7.LastWordFlatLateCompanion
import SPR.N7.LastWordFlatScale

/-!
# The two filled late offsets under the common positive normalization

The actual first lower root and the actual second negative readout
fix the larger root of a quadratic with the same frozen residual.
The scaled product identity supplies the exact late-gap parameters.
-/

namespace SPR.N7

/-- The first filled offset is strictly below one on the normalized
long window. The second offset still bounds the actual second root. -/
theorem lastWord_flat_long_offset_readout {u v w g d e : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hg : 0 ≤ g)
    (hNd : u + v < d) (hde : d < e)
    (hd : directFilledQuadratic u v w g d = 0)
    (he : directFilledQuadratic u v w g e ≤ 0) :
    let l := √(1 + u * v)
    let h := (1 + u * v)⁻¹
    let N := (u + v) / l
    let W := w / l
    let D := d / l
    let E := e / l
    let H := D - N
    let K := (w - g - d) / l
    0 < H ∧ H < 1 ∧ H < K ∧ H * K ≤ 1 ∧ E ≤ N + K ∧
      W = N + H + K + h * (1 - H * K) / W := by
  let l := √(1 + u * v)
  let h := (1 + u * v)⁻¹
  let N := (u + v) / l
  let W := w / l
  let D := d / l
  let E := e / l
  let H := D - N
  let K := (w - g - d) / l
  let e' := u + v + w - g - d
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hl₂ : l ^ 2 = 1 + u * v := Real.sq_sqrt (by positivity)
  have hW : 0 < W := div_pos hw hl
  have hH : 0 < H := sub_pos.mpr (div_lt_div_of_pos_right hNd hl)
  obtain ⟨hEe, hsmall, hm, hm₁⟩ := lastWord_filled_quadratic_offsets hu hv hw hg hNd hde hd he
  change e ≤ e' at hEe
  have hE : E ≤ N + K := by
    have h := div_le_div_of_nonneg_right hEe hl.le
    have heq : e' / l = N + K := by unfold e' N K; ring
    exact heq ▸ h
  have hHK : H < K := by
    have h : D < N + K := (div_lt_div_of_pos_right hde hl).trans_le hE
    unfold H
    linarith only [h]
  have hprod : H * K = 1 - w * g := by
    have heq : (d - (u + v)) * (w - g - d) = (1 + u * v) * (1 - w * g) := by
      unfold directFilledQuadratic at hd
      linear_combination -hd
    unfold H D N K
    field_simp [hl.ne']
    rw [heq, hl₂]
  have hP : H * K ≤ 1 := hprod.trans_le hm₁
  have hH₁ : H < 1 := by
    have hsq : H ^ 2 < 1 := by
      have h := mul_lt_mul_of_pos_left hHK hH
      rw [← pow_two] at h
      exact h.trans_le hP
    exact (sq_lt_sq₀ hH.le zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hh : h = 1 / l ^ 2 := by unfold h; rw [hl₂, one_div]
  have hG : h * (1 - H * K) / W = g / l := by
    rw [hprod, hh]
    unfold W
    field_simp [hl.ne', hw.ne'] <;> ring
  refine ⟨hH, hH₁, hHK, hP, hE, ?_⟩
  change W = N + H + K + h * (1 - H * K) / W
  rw [hG]
  unfold W N H D K
  ring

end SPR.N7
