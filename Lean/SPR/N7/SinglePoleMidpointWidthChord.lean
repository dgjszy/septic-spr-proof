import Mathlib.Tactic

/-!
# The fixed-pole width chord at the midpoint

The exact value and derivative at one give four denominator
weights, one for each ordinary monomial of the width. At the
midpoint the two interior monomial readings lie below the
endpoint chord for both early poles. The comparison is a
two-variable inequality in the contact gaps.
-/

namespace SPR.N7

/-- The denominator basis of the midpoint width moment at a fixed
pair of contact gaps. -/
noncomputable def midpointWidthDen (L M : ℝ) (j : Fin 4) : ℝ :=
  1 / L + 1 / M - (3 / 2 : ℝ) - (j.val : ℝ) / 2 +
    (if j.val = 3 then (L * M) ^ 2 else 0)

/-- The late reciprocal offset numerator at the ordinary monomial. -/
noncomputable def midpointWidthLateNum (L M : ℝ) (j : Fin 4) : ℝ :=
  1 / 2 - (L * M) ^ 2 *
    (if j.val = 2 then 1 else if j.val = 3 then 9 / 2 - 2 * (L + M) else 0)

/-- The non-affine part of the early residual reading after removing
a multiple of the late offset. -/
noncomputable def midpointWidthEarlyNum (L M r : ℝ) (j : Fin 4) : ℝ :=
  1 / 2 - (if j.val = 3 then r * (L * M) ^ 2 else 0)

private theorem midpoint_den_product_bound {L M : ℝ} (hL : 0 < L)
    (hM : 0 < M) (hL₂ : L < 1 / 2) (hM₂ : M < 1 / 2) :
    let a := (L * M) ^ 2
    let s := L + M
    a < 1 / 16 ∧ a * midpointWidthDen L M 1 ≤ s ^ 2 / 8 ∧
      a * midpointWidthDen L M 2 ≤ s ^ 2 / 10 ∧
      (7 / 2 - 2 * s) * (s ^ 2 / 10) ≤ 3 / 20 := by
  let a := (L * M) ^ 2
  let s := L + M
  have hs : s < 1 := by unfold s; linarith only [hL₂, hM₂]
  have hs₀ : 0 < s := add_pos hL hM
  have hLM : L * M < 1 / 4 := by
    have h₁ := mul_lt_mul_of_pos_right hL₂ hM
    have h₂ := mul_lt_mul_of_pos_left hM₂ (by norm_num : (0 : ℝ) < 1 / 2)
    nlinarith only [h₁, h₂]
  have ha : a < 1 / 16 := by
    have h := (sq_lt_sq₀ (mul_nonneg hL.le hM.le) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hLM
    unfold a
    nlinarith only [h]
  have h₁ : a * midpointWidthDen L M 1 = L * M * s - 2 * a := by
    unfold midpointWidthDen a s
    norm_num
    field_simp [hL.ne', hM.ne']
    ring
  have h₂ : a * midpointWidthDen L M 2 = L * M * s - (5 / 2) * a := by
    unfold midpointWidthDen a s
    norm_num
    field_simp [hL.ne', hM.ne']
    ring
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [h₁]
    unfold a
    nlinarith only [sq_nonneg (4 * L * M - s)]
  · rw [h₂]
    unfold a
    nlinarith only [sq_nonneg (5 * L * M - s)]
  · have hform : 3 / 20 - (7 / 2 - 2 * s) * (s ^ 2 / 10) =
        (1 - s) * (3 + 3 * s - 4 * s ^ 2) / 20 := by ring
    have hp : 0 ≤ 3 + 3 * s - 4 * s ^ 2 := by
      have h := mul_nonneg hs₀.le (sub_nonneg.mpr hs.le)
      linarith only [h, hs]
    apply sub_nonneg.mp
    rw [hform]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) hp) (by norm_num)

/-- The four monomial late offsets are strictly increasing. For
both early poles (whose gap lies in `[0, 1]`), the two internal
residual readings lie strictly below the endpoint chord. -/
theorem midpointWidth_chord {L M r : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hL₂ : L < 1 / 2) (hM₂ : M < 1 / 2) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    let f := midpointWidthDen L M
    let x (j : Fin 4) := midpointWidthLateNum L M j / f j
    let y (j : Fin 4) := midpointWidthEarlyNum L M r j / f j
    (∀ j, 0 < f j) ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧
      (∀ j : Fin 4, y j ≤ y 0 + ((x j - x 0) / (x 3 - x 0)) * (y 3 - y 0)) := by
  let f := midpointWidthDen L M
  let n := midpointWidthLateNum L M
  let p := midpointWidthEarlyNum L M r
  let x (j : Fin 4) := n j / f j
  let y (j : Fin 4) := p j / f j
  let a := (L * M) ^ 2
  let s := L + M
  let Q := 9 / 2 - 2 * s
  have ha : 0 < a := sq_pos_of_pos (mul_pos hL hM)
  have hs : s < 1 := by unfold s; linarith only [hL₂, hM₂]
  have hs₀ : 0 < s := add_pos hL hM
  have hQ : 5 / 2 < Q := by unfold Q; linarith only [hs]
  have hLo := (lt_div_iff₀ hL).mpr (show 2 * L < 1 by linarith only [hL₂])
  have hMo := (lt_div_iff₀ hM).mpr (show 2 * M < 1 by linarith only [hM₂])
  have hf (j : Fin 4) : 0 < f j := by
    have hj : (j.val : ℝ) < 4 := by exact_mod_cast j.isLt
    unfold f midpointWidthDen
    by_cases he : j.val = 3
    · rw [if_pos he]
      change 0 < 1 / L + 1 / M - 3 / 2 - _ / 2 + a
      linarith only [hLo, hMo, hj, ha]
    · rw [if_neg he]
      linarith only [hLo, hMo, hj]
  have hDen₁ : f 1 = f 0 - 1 / 2 := by unfold f midpointWidthDen; norm_num <;> ring
  have hDen₂ : f 2 = f 1 - 1 / 2 := by unfold f midpointWidthDen; norm_num <;> ring
  have hDen₃ : f 3 = f 2 - 1 / 2 + a := by unfold f midpointWidthDen a; norm_num <;> ring
  have hN₀ : n 0 = 1 / 2 := by unfold n midpointWidthLateNum; norm_num
  have hN₁ : n 1 = 1 / 2 := by unfold n midpointWidthLateNum; norm_num
  have hN₂ : n 2 = 1 / 2 - a := by unfold n midpointWidthLateNum a; norm_num
  have hN₃ : n 3 = 1 / 2 - a * Q := by unfold n midpointWidthLateNum a Q s; norm_num
  have hP₀ : p 0 = 1 / 2 := by unfold p midpointWidthEarlyNum; norm_num
  have hP₁ : p 1 = 1 / 2 := by unfold p midpointWidthEarlyNum; norm_num
  have hP₂ : p 2 = 1 / 2 := by unfold p midpointWidthEarlyNum; norm_num
  have hP₃ : p 3 = 1 / 2 - r * a := by unfold p midpointWidthEarlyNum a; norm_num
  have ⟨ha₁, haf₁, haf₂, hs₂⟩ := midpoint_den_product_bound hL hM hL₂ hM₂
  change a < 1 / 16 at ha₁
  change a * f 1 ≤ s ^ 2 / 8 at haf₁
  change a * f 2 ≤ s ^ 2 / 10 at haf₂
  have hx₀₁ : x 0 < x 1 := by
    apply (div_lt_div_iff₀ (hf 0) (hf 1)).mpr
    rw [hN₀, hN₁, hDen₁]
    linarith
  have hx₁₂ : x 1 < x 2 := by
    apply (div_lt_div_iff₀ (hf 1) (hf 2)).mpr
    rw [hN₁, hN₂, hDen₂]
    have hh := (sq_lt_sq₀ hs₀.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hs
    nlinarith only [haf₁, hh]
  have hx₂₃ : x 2 < x 3 := by
    apply (div_lt_div_iff₀ (hf 2) (hf 3)).mpr
    rw [hN₂, hN₃, hDen₃]
    have hQa : 0 ≤ Q - 1 := by linarith only [hQ]
    have hmul := mul_le_mul_of_nonneg_left haf₂ hQa
    have hQ' : Q - 1 = 7 / 2 - 2 * s := by unfold Q; ring
    change (7 / 2 - 2 * s) * (s ^ 2 / 10) ≤ 3 / 20 at hs₂
    rw [← hQ'] at hs₂
    nlinarith only [hmul, hs₂, ha₁, sq_nonneg a]
  have hx₀₃ := hx₀₁.trans (hx₁₂.trans hx₂₃)
  have hY₀ : y 0 = x 0 := by unfold y x; rw [hP₀, hN₀]
  have hY₁ : y 1 = x 1 := by unfold y x; rw [hP₁, hN₁]
  have hy₃ : y 3 - x 3 = a * (Q - r) / f 3 := by
    unfold y x
    rw [hP₃, hN₃, ← sub_div]
    congr 1
    ring
  have hg : 0 < y 3 - x 3 := by
    rw [hy₃]
    exact div_pos (mul_pos ha (by linarith only [hQ, hr₁])) (hf 3)
  refine ⟨hf, hx₀₁, hx₁₂, hx₂₃, ?_⟩
  change ∀ j : Fin 4, y j ≤ y 0 + (x j - x 0) / (x 3 - x 0) * (y 3 - y 0)
  intro j
  fin_cases j
  · change y 0 ≤ y 0 + (x 0 - x 0) / (x 3 - x 0) * (y 3 - y 0)
    simp
  · change y 1 ≤ y 0 + (x 1 - x 0) / (x 3 - x 0) * (y 3 - y 0)
    rw [hY₁, hY₀]
    have hpos := mul_pos (div_pos (sub_pos.mpr hx₀₁) (sub_pos.mpr hx₀₃)) hg
    have he : x 0 + (x 1 - x 0) / (x 3 - x 0) * (y 3 - x 0) - x 1 =
        (x 1 - x 0) / (x 3 - x 0) * (y 3 - x 3) := by
      field_simp [sub_ne_zero.mpr hx₀₃.ne']
      ring
    linarith only [he, hpos]
  · change y 2 ≤ y 0 + (x 2 - x 0) / (x 3 - x 0) * (y 3 - y 0)
    rw [hY₀]
    have hdiff : y 2 - x 2 = a / f 2 := by
      unfold y x
      rw [hP₂, hN₂, ← sub_div]
      congr 1
      ring
    have hgood : a / f 2 * (x 3 - x 0) < (x 2 - x 0) * (a * (Q - r) / f 3) := by
      unfold x
      rw [hN₀, hN₂, hN₃]
      have hform : (1 / 2 - a * Q) / f 3 - (1 / 2) / f 0 =
          (3 / 4 - a * (Q * f 0 + 1 / 2)) / (f 0 * f 3) := by
        field_simp [(hf 0).ne', (hf 3).ne']
        rw [hDen₃, hDen₂, hDen₁]
        ring
      have hform₂ : (1 / 2 - a) / f 2 - (1 / 2) / f 0 =
          (1 / 2 - a * f 0) / (f 0 * f 2) := by
        field_simp [(hf 0).ne', (hf 2).ne']
        rw [hDen₂, hDen₁]
        ring
      rw [hform, hform₂]
      have hd : 0 < a / (f 0 * f 2 * f 3) :=
        div_pos ha (mul_pos (mul_pos (hf 0) (hf 2)) (hf 3))
      have he : 0 < (Q - r) * (1 / 2 - a * f 0) - (3 / 4 - a * (Q * f 0 + 1 / 2)) := by
        have hp := mul_nonneg ha.le (mul_nonneg hr (hf 0).le)
        nlinarith only [hQ, hr₁, ha, hp]
      have heq : (1 / 2 - a * f 0) / (f 0 * f 2) * (a * (Q - r) / f 3) -
          a / f 2 * ((3 / 4 - a * (Q * f 0 + 1 / 2)) / (f 0 * f 3)) =
          (a / (f 0 * f 2 * f 3)) *
            ((Q - r) * (1 / 2 - a * f 0) - (3 / 4 - a * (Q * f 0 + 1 / 2))) := by
        field_simp [(hf 0).ne', (hf 2).ne', (hf 3).ne']
      apply sub_pos.mp
      rw [heq]
      exact mul_pos hd he
    have he : a / f 2 < (x 2 - x 0) / (x 3 - x 0) * (y 3 - x 3) := by
      rw [div_mul_eq_mul_div, hy₃]
      apply (lt_div_iff₀ (sub_pos.mpr hx₀₃)).mpr
      exact hgood
    have hid : x 0 + (x 2 - x 0) / (x 3 - x 0) * (y 3 - x 0) - x 2 =
        (x 2 - x 0) / (x 3 - x 0) * (y 3 - x 3) := by
      field_simp [sub_ne_zero.mpr hx₀₃.ne']
      ring
    linarith only [he, hid, hdiff]
  · change y 3 ≤ y 0 + (x 3 - x 0) / (x 3 - x 0) * (y 3 - y 0)
    rw [div_self (sub_ne_zero.mpr hx₀₃.ne'), one_mul]
    linarith

end SPR.N7
