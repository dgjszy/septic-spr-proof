import SPR.N7.EndProjectiveNormalization

/-!
# The strict price in the normalized single-pole chart

The surviving contact fixes one common positive frequency unit.
The normalized residual price is the exact original price times
one common gain and the squared local projective multiplier.
-/

namespace SPR.N7

open Polynomial Set

private theorem singlePoleRatio_rescale {l m c t k : ℝ} {H : ℝ[X]}
    (hc : 0 < c) (hl : t ≠ l) (hm : t ≠ m) :
    singlePoleRatio (l / c) (m / c) 1 (t / c) * (growthRescale c (k / c) H).eval (t / c) =
      k * (singlePoleRatio l m c t * H.eval t) := by
  rw [growthRescale_eval, mul_div_cancel₀ _ hc.ne']
  unfold singlePoleRatio
  rw [← sub_div, ← sub_div, show 1 - t / c = (c - t) / c by field_simp [hc.ne']]
  field_simp [hc.ne', sub_ne_zero.mpr hl, sub_ne_zero.mpr hm]

/-- The same normalized ratio readings recover the original four-height
amplitudes with an explicit common factor. -/
theorem growthNormalized_ratio_value {l m c d k t : ℝ} {H : ℝ[X]}
    (hd : 0 < d) (hc₀ : 0 < c) (hc : c < d) (hl : l < d) (hm : m < d) (ht : t < d)
    (htl : t ≠ l) (htm : t ≠ m) (hH : H.natDegree ≤ 2) :
    let φ := growthToProjective d
    let b := φ c
    let a (x : ℝ) := 1 - x / d
    let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
    let H'' := growthRescale b (k / b) H'
    singlePoleRatio (φ l / b) (φ m / b) 1 (φ t / b) * H''.eval (φ t / b) =
      (k * (d * a c * a l * a m)) * growthProjectiveScale d (φ t) ^ 2 *
        (fourHeightRatio l m c d t * H.eval t) := by
  let φ := growthToProjective d
  let b := φ c
  let a (x : ℝ) := 1 - x / d
  let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
  have hb : 0 < b := div_pos (mul_pos hd hc₀) (sub_pos.mpr hc)
  have hinj := (growthToProjective_strictMonoOn hd).injOn
  have htl' : φ t ≠ φ l := fun he ↦ htl (hinj ht hl he)
  have htm' : φ t ≠ φ m := fun he ↦ htm (hinj ht hm he)
  change singlePoleRatio (φ l / b) (φ m / b) 1 (φ t / b) *
      (growthRescale b (k / b) H').eval (φ t / b) = _
  rw [singlePoleRatio_rescale hb htl' htm', growthProjective_ratio_value hd hl hm hc ht htl htm hH]
  ring

/-- Normalizing the surviving contact preserves the strict baseline and
both positive early amplitudes. -/
theorem growthNormalized_strict_price {u l m v c d k : ℝ} {H : ℝ[X]}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hvc : v < c) (hc : c < d)
    (hk : 0 < k) (hH : H.natDegree ≤ 2)
    (h₀ : 0 < fourHeightRatio l m c d 0 * H.eval 0)
    (h₁ : 0 < fourHeightRatio l m c d u * H.eval u)
    (hprice : let z (t : ℝ) := fourHeightRatio l m c d t * H.eval t
      (v - u) * Real.sqrt (z 0) + v * Real.sqrt (z u) < u * Real.sqrt (z v)) :
    let φ := growthToProjective d
    let b := φ c
    let a (x : ℝ) := 1 - x / d
    let R := singlePoleRatio (φ l / b) (φ m / b) 1
    let H'' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
    let z (t : ℝ) := R t * H''.eval t
    0 < z 0 ∧ 0 < z (φ u / b) ∧
      (φ v / b - φ u / b) * Real.sqrt (z 0) + (φ v / b) * Real.sqrt (z (φ u / b)) <
        (φ u / b) * Real.sqrt (z (φ v / b)) := by
  let φ := growthToProjective d
  let b := φ c
  let a (x : ℝ) := 1 - x / d
  let R := singlePoleRatio (φ l / b) (φ m / b) 1
  let H'' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
  let z (t : ℝ) := R t * H''.eval t
  let γ := k * (d * a c * a l * a m)
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have huv := hul.trans (hlm.trans hmv)
  have hv := hu.trans huv
  have hc₀ := hv.trans hvc
  have hd := hc₀.trans hc
  have hmd := hmv.trans (hvc.trans hc)
  have hld := hlm.trans hmd
  have hud := hul.trans hld
  have hvd := hvc.trans hc
  have hb : 0 < b := div_pos (mul_pos hd hc₀) (sub_pos.mpr hc)
  have ha {t : ℝ} (ht : t < d) : 0 < a t := sub_pos.mpr ((div_lt_one hd).mpr ht)
  have hγ : 0 < γ := mul_pos hk (mul_pos (mul_pos (mul_pos hd (ha hc)) (ha hld)) (ha hmd))
  have hrel {t : ℝ} (ht : t < d) (hl : t ≠ l) (hm : t ≠ m) :
      z (φ t / b) = γ * growthProjectiveScale d (φ t) ^ 2 *
        (fourHeightRatio l m c d t * H.eval t) :=
    growthNormalized_ratio_value hd hc₀ hc hld hmd ht hl hm hH
  have hzero : φ 0 = 0 := by simp [φ, growthToProjective]
  have hz₀ := hrel hd hl.ne hm.ne
  rw [hzero, zero_div] at hz₀
  simp only [growthProjectiveScale, zero_div, add_zero, one_pow, mul_one] at hz₀
  have hz_u := hrel hud hul.ne (hul.trans hlm).ne
  have hz_v := hrel hvd (hlm.trans hmv).ne.symm hmv.ne.symm
  have hJu : 0 < growthProjectiveScale d (φ u) := by
    rw [(growthProjective_inverse hd hud).1]
    exact div_pos hd (sub_pos.mpr hud)
  change 0 < z 0 ∧ 0 < z (φ u / b) ∧
    (φ v / b - φ u / b) * Real.sqrt (z 0) + φ v / b * Real.sqrt (z (φ u / b)) <
      φ u / b * Real.sqrt (z (φ v / b))
  refine ⟨?_, ?_, ?_⟩
  · rw [hz₀]
    exact mul_pos hγ h₀
  · rw [hz_u]
    exact mul_pos (mul_pos hγ (pow_pos hJu _)) h₁
  · rw [hz₀, hz_u, hz_v]
    have h := growthProjective_strict_price hd huv hvd hγ hprice
    have h' := (div_lt_div_iff_of_pos_right hb).mpr h
    convert h' using 1 <;> ring

end SPR.N7
