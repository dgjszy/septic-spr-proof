import SPR.N7.SinglePoleWidthBasisSigns

/-!
# Real-square root motion and the strict baseline

Normalize the square to have value one at the last pole.
A coordinate in the unit interval is then the normalized zero
reading, while its complement is the first-pole reading.
The mixed baseline decreases as this coordinate increases.
-/

namespace SPR.N7

/-- The real-square root corresponding to the normalized first
amplitude coordinate. -/
noncomputable def singlePoleSquareRoot (u v x : ℝ) : ℝ :=
  x * u * v / (v - u + x * u)

/-- The root remains strictly in the first positive reference
interval and has both exact normalized early amplitudes. -/
theorem singlePoleSquareRoot_amplitudes {u v x : ℝ}
    (hu : 0 < u) (huv : u < v) (hx : 0 < x) (hx₁ : x < 1) :
    let r := singlePoleSquareRoot u v x
    0 < r ∧ r < u ∧ r / (v - r) = u * x / (v - u) ∧
      (u - r) / (v - r) = u * (1 - x) / v := by
  let d := v - u + x * u
  let r := singlePoleSquareRoot u v x
  have hv := hu.trans huv
  have hd : 0 < d := add_pos (sub_pos.mpr huv) (mul_pos hx hu)
  have hr : 0 < r := div_pos (mul_pos (mul_pos hx hu) hv) hd
  have hru : r < u := by
    apply (div_lt_iff₀ hd).mpr
    unfold d
    nlinarith only [mul_pos (mul_pos hu (sub_pos.mpr hx₁)) (sub_pos.mpr huv)]
  have hvr : 0 < v - r := sub_pos.mpr (hru.trans huv)
  have he : d * r = x * u * v := by
    change d * (x * u * v / d) = _
    field_simp [hd.ne']
  have hgap : d * (v - r) = v * (v - u) := by
    unfold d at he ⊢
    nlinarith only [he]
  have hgap' : d * (u - r) = u * (v - u) * (1 - x) := by
    unfold d at he ⊢
    nlinarith only [he]
  refine ⟨hr, hru, ?_, ?_⟩
  · apply (div_eq_div_iff hvr.ne' (sub_pos.mpr huv).ne').mpr
    apply mul_left_cancel₀ hd.ne'
    linear_combination (v - u) * he - u * x * hgap
  · apply (div_eq_div_iff hvr.ne' hv.ne').mpr
    apply mul_left_cancel₀ hd.ne'
    linear_combination v * hgap' - u * (1 - x) * hgap

/-- Every early real root has a unique amplitude coordinate
in the open unit interval. -/
theorem singlePoleSquareRoot_inverse {u v r : ℝ}
    (hu : 0 < u) (huv : u < v) (hr : 0 < r) (hru : r < u) :
    let x := (v - u) * r / (u * (v - r))
    0 < x ∧ x < 1 ∧ singlePoleSquareRoot u v x = r := by
  let x := (v - u) * r / (u * (v - r))
  have hv := hu.trans huv
  have hvr := sub_pos.mpr (hru.trans huv)
  have hD := mul_pos hu hvr
  have hx : 0 < x := div_pos (mul_pos (sub_pos.mpr huv) hr) hD
  have hx₁ : x < 1 := by
    apply (div_lt_iff₀ hD).mpr
    nlinarith only [mul_pos hv (sub_pos.mpr hru)]
  refine ⟨hx, hx₁, ?_⟩
  change singlePoleSquareRoot u v x = r
  unfold singlePoleSquareRoot
  have hd : 0 < v - u + x * u := add_pos (sub_pos.mpr huv) (mul_pos hx hu)
  apply (div_eq_iff hd.ne').mpr
  unfold x
  field_simp [hu.ne', hvr.ne']
  ring

/-- The strict spectral baseline is exactly the indicated affine
function of the ordinary normalized real-square amplitude. -/
theorem singlePole_square_price_iff {u v K₀ K₁ K₂ x : ℝ}
    (hu : 0 < u) (huv : u < v) (hx : 0 < x) (hx₁ : x < 1)
    (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    let r := singlePoleSquareRoot u v x
    (v - u) * Real.sqrt ((r / (v - r)) ^ 2 / K₀) +
        v * Real.sqrt (((u - r) / (v - r)) ^ 2 / K₁) < u * Real.sqrt (1 / K₂) ↔
      x * Real.sqrt (K₂ / K₀) + (1 - x) * Real.sqrt (K₂ / K₁) < 1 := by
  let r := singlePoleSquareRoot u v x
  obtain ⟨hr, hru, hl, hm⟩ := singlePoleSquareRoot_amplitudes hu huv hx hx₁
  have hv := hu.trans huv
  have hk := Real.sqrt_pos.mpr hK₂
  change (v - u) * Real.sqrt ((r / (v - r)) ^ 2 / K₀) +
    v * Real.sqrt (((u - r) / (v - r)) ^ 2 / K₁) < u * Real.sqrt (1 / K₂) ↔ _
  rw [hl, hm, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (mul_nonneg hu.le hx.le) (sub_nonneg.mpr huv.le)),
    Real.sqrt_sq (div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hx₁.le)) hv.le),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_div hK₂.le, Real.sqrt_div hK₂.le]
  have hL : (v - u) * (u * x / (v - u) / Real.sqrt K₀) +
      v * (u * (1 - x) / v / Real.sqrt K₁) =
      (u / Real.sqrt K₂) *
        (x * (Real.sqrt K₂ / Real.sqrt K₀) + (1 - x) * (Real.sqrt K₂ / Real.sqrt K₁)) := by
    field_simp [(sub_pos.mpr huv).ne', hv.ne', hk.ne']
  have hrhs : u * (1 / Real.sqrt K₂) = (u / Real.sqrt K₂) * 1 := by ring
  rw [hL, hrhs]
  exact mul_lt_mul_iff_of_pos_left (div_pos hu hk)

/-- The real-square cost decreases as its amplitude coordinate
increases inside the same contact chart. -/
theorem singlePole_square_price_antitone {K₀ K₁ K₂ x y : ℝ}
    (hK₁ : 0 < K₁) (horder : K₁ < K₀) (hK₂ : 0 < K₂) (hxy : x ≤ y) :
    y * Real.sqrt (K₂ / K₀) + (1 - y) * Real.sqrt (K₂ / K₁) ≤
      x * Real.sqrt (K₂ / K₀) + (1 - x) * Real.sqrt (K₂ / K₁) := by
  have h := Real.sqrt_lt_sqrt (div_nonneg hK₂.le (hK₁.trans horder).le)
    ((div_lt_div_iff_of_pos_left hK₂ (hK₁.trans horder) hK₁).mpr horder)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h.le)]

end SPR.N7
