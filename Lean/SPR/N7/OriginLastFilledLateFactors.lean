import Mathlib.Tactic

/-!
# The genuine filled late polynomial and the last actual root

Freezing the residual at the first late contact retains the same
two reference parameters and the common physical quadratic width.
The coefficient identity compares the original last root without
assuming that the two early roots of the filled cubic are real.
-/

namespace SPR.N7

/-- The normalized quadratic at a frozen residual value. -/
noncomputable def originLastFilledD (h N w g t : ℝ) : ℝ :=
  t ^ 2 - (N + w) * t + (1 + N * w) - g * (N + w / h - t)

/-- A factorization with the true first root determines its second
offset and the distance to the actual last reference pole. -/
theorem originLast_filled_quadratic_identities {h N w g H K : ℝ}
    (hh : 0 < h) (hw : 0 < w) (hH : 0 < H)
    (h₁ : originLastFilledD h N w g (N + H) = 0)
    (h₂ : w = N + H + K + g) :
    w * g = h * (1 - H * K) ∧
      (w - h / w) - (N + H) = K * (1 - h * H / w) := by
  have he : w * g = h * (1 - H * K) := by
    unfold originLastFilledD at h₁
    have hd : h * (w / h) = w := mul_div_cancel₀ _ hh.ne'
    linear_combination -h * h₁ - g * hd - h * H * h₂
  refine ⟨he, ?_⟩
  field_simp [hw.ne']
  linear_combination w * h₂ + he

/-- The same normalized cubic after the residual is frozen at the actual first late root. -/
noncomputable def originLastFilledP (h N w g t : ℝ) : ℝ :=
  let R := N + w / h - t
  let D₀ := t ^ 2 - (N + w) * t + (1 + N * w)
  (-(t * D₀) + 2 * h * R - g * (t * R + 2 * D₀))

/-- The exact filled cubic expansion at the sum of the two offsets. -/
theorem originLast_filled_cubic_expansion {h N w g H K t : ℝ}
    (hh : 0 < h) (hplus : w = N + H + K + g) (hmul : w * g = h * (1 - H * K)) :
    originLastFilledP h N w g t =
      (N + H + K - t) * (t ^ 2 - N * t + 2 + (2 * h - 1) * H * K) +
        H * K * (N - (2 * h - 1) * (H + K)) := by
  have hdiff : w - g = N + H + K := by linarith only [hplus]
  have he : originLastFilledP h N w g t =
      -t ^ 3 + (N + (w - g)) * t ^ 2 +
        (-1 - 2 * h - N * (w - g) + (w * g) * (2 - 1 / h)) * t +
          2 * h * N + 2 * (w - g) - 2 * N * (w * g) := by
    unfold originLastFilledP
    field_simp [hh.ne']
    ring
  rw [he, hdiff, hmul]
  field_simp [hh.ne']
  ring

/-- The actual last root cannot precede the common filled offsets.
Only its true evaluated nonpositive sign on the filled cubic is used. -/
theorem originLast_last_after_filled_offsets {h N w g H K f : ℝ}
    (hh : 0 < h) (hH : 0 < H) (hK : 0 < K) (hHK : H * K ≤ 1)
    (hN : 0 ≤ N) (hf : N ≤ f)
    (hhead : 0 < N - (2 * h - 1) * (H + K))
    (hplus : w = N + H + K + g) (hmul : w * g = h * (1 - H * K))
    (hP : originLastFilledP h N w g f ≤ 0) :
    N + H + K < f := by
  by_contra! hn
  have h₁ := mul_nonneg (sub_nonneg.mpr hf) (hN.trans hf)
  have h₂ := mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) hh).le (mul_pos hH hK).le
  have ha : 0 ≤ f ^ 2 - N * f + 2 + (2 * h - 1) * H * K := by
    nlinarith only [h₁, h₂, hHK]
  have hb := mul_nonneg (sub_nonneg.mpr hn) ha
  have hc := mul_pos (mul_pos hH hK) hhead
  rw [originLast_filled_cubic_expansion hh hplus hmul] at hP
  linarith only [hP, hb, hc]

end SPR.N7
