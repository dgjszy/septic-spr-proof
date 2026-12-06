import SPR.N7.LastWordZeroConstantEarlyComparison
import SPR.N7.LastWordEarlyPoleProduct

/-!
# The genuine first root and first height imply the two pole bounds

The actual even width supplies the strict residual modulus bound.
The same signed early square contact and the first lower height
then give the two exact inequalities in the two pole parameters.
-/

namespace SPR.N7

/-- The six-factor relation at the first square contact has a strict
quadratic comparison from its true residual factor. -/
theorem zeroConstant_early_quadratic {q u v w R : ℝ}
    (hu : 0 < u) (huq : u < q) (hqv : q < v) (hvw : v < w)
    (hbound : R * ((w - q) / (1 + w * q)) ^ 2 < 1)
    (hcontact : directCayley u q * directCayley v q * directCayley w q * (q * R) = 1) :
    let t := q - q⁻¹
    w * (t ^ 2 - (u + v) * t + 2 * (1 + u * v)) + (1 - u * v) * t - 2 * (u + v) < 0 := by
  let t := q - q⁻¹
  let A := (q - u) / (1 + u * q)
  let B := (v - q) / (1 + v * q)
  let C := (w - q) / (1 + w * q)
  have hq := hu.trans huq
  have hv := hq.trans hqv
  have hw := hv.trans hvw
  have hqw := hqv.trans hvw
  have hA : 0 < A := div_pos (sub_pos.mpr huq) (by positivity)
  have hB : 0 < B := div_pos (sub_pos.mpr hqv) (by positivity)
  have hC : 0 < C := div_pos (sub_pos.mpr hqw) (by positivity)
  have he₁ : directCayley v q = -B := by unfold directCayley B; rw [← neg_div]; ring
  have he₂ : directCayley w q = -C := by unfold directCayley C; rw [← neg_div]; ring
  rw [he₁, he₂] at hcontact
  change A * -B * -C * (q * R) = 1 at hcontact
  have h : 1 < q * A * B / C := by
    have hAB := div_pos (mul_pos (mul_pos hq hA) hB) hC
    have he := mul_lt_mul_of_pos_left hbound hAB
    change q * A * B / C * (R * C ^ 2) < q * A * B / C * 1 at he
    have he' : q * A * B / C * (R * C ^ 2) = 1 := by
      rw [show R * C ^ 2 = C * (R * C) by ring, ← mul_assoc, div_mul_cancel₀ _ hC.ne']
      linear_combination hcontact
    simpa only [he', mul_one] using he
  have hden₁ : 0 < 1 + u * q := by positivity
  have hden₂ : 0 < 1 + v * q := by positivity
  have hden₃ : 0 < 1 + w * q := by positivity
  have hc := (lt_div_iff₀ hC).mp h
  rw [one_mul] at hc
  have he : q * A * B = q * (q - u) * (v - q) / ((1 + u * q) * (1 + v * q)) := by
    unfold A B
    field_simp [hden₁.ne', hden₂.ne'] <;> ring
  rw [he] at hc
  unfold C at hc
  have hdiff := (div_lt_div_iff₀ hden₃ (mul_pos hden₁ hden₂)).mp hc
  have heq : q * (q - u) * (v - q) * (1 + w * q) -
      (w - q) * ((1 + u * q) * (1 + v * q)) =
        -q ^ 2 * (w * (t ^ 2 - (u + v) * t + 2 * (1 + u * v)) +
          (1 - u * v) * t - 2 * (u + v)) := by
    unfold t
    field_simp [hq.ne']
    ring
  have hh : 0 < -q ^ 2 * (w * (t ^ 2 - (u + v) * t + 2 * (1 + u * v)) +
      (1 - u * v) * t - 2 * (u + v)) := by
    rw [← heq]
    exact sub_pos.mpr hdiff
  change w * (t ^ 2 - (u + v) * t + 2 * (1 + u * v)) +
    (1 - u * v) * t - 2 * (u + v) < 0
  by_contra! hn
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg q)) hn)

/-- The strict early quadratic and the actual first height give both
inequalities for the existing small-middle-pole lemma. -/
theorem zeroConstant_early_pole_inequalities {u v w s M : ℝ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hs : 2 * u < s) (hsy : s < v - v⁻¹)
    (hM : s < M)
    (hM' : 2 * M = (u - u⁻¹) + (v - v⁻¹) + (w - w⁻¹) + (u * v * w - (u * v * w)⁻¹))
    (hquad : w * (s ^ 2 - (u + v) * s + 2 * (1 + u * v)) + (1 - u * v) * s - 2 * (u + v) < 0) :
    let R := v ^ 2
    let p := u * v
    let Q := v / w
    R > 1 + 2 * p ∧
      (R - 1 - 2 * p) ^ 2 > (1 - Q) * ((6 + 2 * p) * (R + p) + (1 - p) ^ 2 * (1 + Q)) ∧
      p * (1 + p) * R > R * Q * (1 - p) + p * (1 + 3 * p) * Q + (1 + p) * Q ^ 2 := by
  let R := v ^ 2
  let p := u * v
  let Q := v / w
  have hv := hu.trans huv
  have hw := hv.trans hvw
  have hp : 0 < p := mul_pos hu hv
  have hQ := div_pos hv hw
  have hvInv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
  have hR : R > 1 + 2 * p := by
    have h := mul_lt_mul_of_pos_right (hs.trans hsy) hv
    unfold R p
    nlinarith only [h, hvInv]
  let b := u + v - (1 - p) / w
  let c := 2 * (1 + p) - 2 * (u + v) / w
  have hc : s ^ 2 - b * s + c < 0 := by
    have he : w * (s ^ 2 - b * s + c) =
        w * (s ^ 2 - (u + v) * s + 2 * (1 + u * v)) + (1 - u * v) * s - 2 * (u + v) := by
      unfold b c p
      field_simp [hw.ne']
      ring
    by_contra! h
    exact hquad.not_ge (he ▸ mul_nonneg hw.le h)
  have hd : 0 < b ^ 2 - 4 * c := by nlinarith only [hc, sq_nonneg (2 * s - b)]
  have he : (R - 1 - 2 * p) ^ 2 - (1 - Q) * ((6 + 2 * p) * (R + p) + (1 - p) ^ 2 * (1 + Q)) =
      R * (b ^ 2 - 4 * c) := by
    unfold R p Q b c
    field_simp [hw.ne']
    ring
  refine ⟨hR, sub_pos.mp (he.trans_gt (mul_pos (sq_pos_of_pos hv) hd)), ?_⟩
  have hH : 0 < 2 * M - 4 * u := by linarith only [hs, hM]
  have hh : p * (1 + p) * R - (R * Q * (1 - p) + p * (1 + 3 * p) * Q + (1 + p) * Q ^ 2) =
      (p * v * Q) * (2 * M - 4 * u) := by
    rw [hM']
    unfold R p Q
    field_simp [hu.ne', hv.ne', hw.ne']
    ring
  exact sub_pos.mp (hh.trans_gt (mul_pos (mul_pos (mul_pos hp hv) hQ) hH))

end SPR.N7
