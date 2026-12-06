import Mathlib.Tactic

/-!
# The late contact charge retains all positive product terms

The reciprocal height has its three actual simple poles. Comparing
the residues directly gives the strict late slope comparison. The
last source factor can then be multiplied back without losing either
positive first-order contribution.
-/

namespace SPR.N7

/-- The residual distance squared in the original physical frequency. -/
noncomputable def lastWordLateDistanceSq (α β t : ℝ) : ℝ := (t - α) ^ 2 + β ^ 2

/-- The distance-weighted height read at the same true upper window. -/
noncomputable def lastWordLateHeight (o x s a α β t : ℝ) : ℝ :=
  (t - o) * (t - s) * (t - a) / ((t - x) * lastWordLateDistanceSq α β t)

/-- The three residues of the reciprocal of the exact late height. -/
theorem lastWordLateHeight_inv_residues {o x s a α β t : ℝ}
    (hos : o < s) (hsa : s < a) (hat : a < t)
    (hβ : 0 < β) :
    let I := lastWordLateDistanceSq α β
    let A₀ := (o - x) * I o / ((o - s) * (o - a))
    let As := (s - x) * I s / ((s - o) * (s - a))
    let Aa := (a - x) * I a / ((a - o) * (a - s))
    (lastWordLateHeight o x s a α β t)⁻¹ =
      1 + A₀ / (t - o) + As / (t - s) + Aa / (t - a) := by
  have hI : 0 < lastWordLateDistanceSq α β t := by
    unfold lastWordLateDistanceSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ)
  dsimp only
  unfold lastWordLateHeight
  rw [inv_div]
  field_simp [hI.ne', sub_ne_zero.mpr hos.ne,
    sub_ne_zero.mpr hos.ne', sub_ne_zero.mpr hsa.ne, sub_ne_zero.mpr hsa.ne',
    sub_ne_zero.mpr (hos.trans hsa).ne, sub_ne_zero.mpr (hos.trans hsa).ne',
    sub_ne_zero.mpr (hos.trans (hsa.trans hat)).ne',
    sub_ne_zero.mpr (hsa.trans hat).ne', sub_ne_zero.mpr hat.ne']
  unfold lastWordLateDistanceSq
  ring

/-- The normalized late slope, referred to the same middle pole. -/
noncomputable def lastWordLateHeightSlope (o x s a α β y t : ℝ) : ℝ :=
  (t - o) * (1 - lastWordLateHeight o x s a α β y / lastWordLateHeight o x s a α β t) / (t - y)

/-- The paired strict residue comparison orders the same height slopes. -/
theorem lastWordLateHeightSlope_decreases {o x s a α β y t d : ℝ}
    (hox : o < x) (hxs : x < s) (hsa : s < a) (hay : a < y)
    (hyt : y < t) (htd : t < d) (hα : α < s) (hβ : 0 < β) :
    lastWordLateHeightSlope o x s a α β y d < lastWordLateHeightSlope o x s a α β y t := by
  let I := lastWordLateDistanceSq α β
  let A₀ := (o - x) * I o / ((o - s) * (o - a))
  let As := (s - x) * I s / ((s - o) * (s - a))
  let Aa := (a - x) * I a / ((a - o) * (a - s))
  let H := lastWordLateHeight o x s a α β
  have hos := hox.trans hxs
  have hxy := hxs.trans (hsa.trans hay)
  have hI {u : ℝ} : 0 < I u := by unfold I lastWordLateDistanceSq; positivity
  have hH {u : ℝ} (hu : a < u) : 0 < H u := by
    unfold H lastWordLateHeight
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr ((hos.trans hsa).trans hu))
      (sub_pos.mpr (hsa.trans hu))) (sub_pos.mpr hu))
      (mul_pos (sub_pos.mpr ((hxs.trans hsa).trans hu)) hI)
  have hslope {u : ℝ} (hu : y < u) :
      lastWordLateHeightSlope o x s a α β y u = H y *
        (A₀ / (y - o) + As * (u - o) / ((y - s) * (u - s)) +
          Aa * (u - o) / ((y - a) * (u - a))) := by
    have he_y := lastWordLateHeight_inv_residues (x := x) (α := α) hos hsa hay hβ
    have he_u := lastWordLateHeight_inv_residues (x := x) (α := α) hos hsa (hay.trans hu) hβ
    change (H y)⁻¹ = 1 + A₀ / (y - o) + As / (y - s) + Aa / (y - a) at he_y
    change (H u)⁻¹ = 1 + A₀ / (u - o) + As / (u - s) + Aa / (u - a) at he_u
    have hshape : lastWordLateHeightSlope o x s a α β y u =
        H y * ((u - o) * ((H y)⁻¹ - (H u)⁻¹) / (u - y)) := by
      unfold lastWordLateHeightSlope
      change (u - o) * (1 - H y / H u) / (u - y) =
        H y * ((u - o) * ((H y)⁻¹ - (H u)⁻¹) / (u - y))
      have hy := (hH hay).ne'
      have hnu := (hH (hay.trans hu)).ne'
      generalize H y = Y at hy ⊢
      generalize H u = U at hnu ⊢
      field_simp [hy, hnu, sub_ne_zero.mpr hu.ne']
    rw [hshape, he_y, he_u]
    field_simp [sub_ne_zero.mpr (hox.trans hxy).ne', sub_ne_zero.mpr (hsa.trans hay).ne',
      sub_ne_zero.mpr hay.ne', sub_ne_zero.mpr (hox.trans (hxy.trans hu)).ne',
      sub_ne_zero.mpr (hsa.trans (hay.trans hu)).ne', sub_ne_zero.mpr (hay.trans hu).ne',
      sub_ne_zero.mpr hu.ne']
    ring
  have hAs : As * (s - o) = -((s - x) * I s) / (a - s) := by
    unfold As
    field_simp [sub_ne_zero.mpr hos.ne', sub_ne_zero.mpr hsa.ne, sub_ne_zero.mpr hsa.ne']
    ring
  have hAa : Aa * (a - o) = (a - x) * I a / (a - s) := by
    unfold Aa
    field_simp [sub_ne_zero.mpr (hos.trans hsa).ne', sub_ne_zero.mpr hsa.ne']
  have hI' : I s < I a := by
    unfold I lastWordLateDistanceSq
    have hs := sub_pos.mpr hα
    have ha := sub_lt_sub_right hsa α
    have hh := (sq_lt_sq₀ hs.le (hs.trans ha).le).mpr ha
    linarith only [hh]
  have hmass : (s - x) * I s / (a - s) < (a - x) * I a / (a - s) := by
    apply div_lt_div_of_pos_right _ (sub_pos.mpr hsa)
    exact mul_lt_mul (sub_lt_sub_right hsa x) hI'.le hI (sub_pos.mpr (hxs.trans hsa)).le
  have hden : (y - a) * (t - a) * (d - a) < (y - s) * (t - s) * (d - s) := by
    have h₁ := sub_pos.mpr hay
    have h₂ := sub_pos.mpr (hay.trans hyt)
    have h₃ := sub_pos.mpr (hay.trans (hyt.trans htd))
    exact mul_lt_mul
      (mul_lt_mul (sub_lt_sub_left hsa y) (sub_le_sub_left hsa.le t) h₂
        (sub_pos.mpr (hsa.trans hay)).le)
      (sub_le_sub_left hsa.le d) h₃ (mul_pos (sub_pos.mpr (hsa.trans hay))
        (sub_pos.mpr (hsa.trans (hay.trans hyt)))).le
  have haD : 0 < (y - a) * (t - a) * (d - a) :=
    mul_pos (mul_pos (sub_pos.mpr hay) (sub_pos.mpr (hay.trans hyt)))
      (sub_pos.mpr (hay.trans (hyt.trans htd)))
  have hsD : 0 < (y - s) * (t - s) * (d - s) := haD.trans hden
  have hpos : 0 < As * (s - o) / ((y - s) * (t - s) * (d - s)) +
      Aa * (a - o) / ((y - a) * (t - a) * (d - a)) := by
    rw [hAa, hAs, neg_div, neg_div, neg_add_eq_sub]
    apply sub_pos.mpr
    exact (div_lt_div_of_pos_right hmass hsD).trans_le
      (div_le_div_of_nonneg_left
        (div_nonneg (mul_nonneg (sub_pos.mpr (hxs.trans hsa)).le hI.le)
          (sub_pos.mpr hsa).le) haD hden.le)
  rw [hslope (hyt.trans htd), hslope hyt]
  apply mul_lt_mul_of_pos_left _ (hH hay)
  have hdiff :
      (A₀ / (y - o) + As * (t - o) / ((y - s) * (t - s)) +
        Aa * (t - o) / ((y - a) * (t - a))) -
      (A₀ / (y - o) + As * (d - o) / ((y - s) * (d - s)) +
        Aa * (d - o) / ((y - a) * (d - a))) =
      (d - t) * (As * (s - o) / ((y - s) * (t - s) * (d - s)) +
        Aa * (a - o) / ((y - a) * (t - a) * (d - a))) := by
    field_simp [sub_ne_zero.mpr (hsa.trans hay).ne', sub_ne_zero.mpr hay.ne',
      sub_ne_zero.mpr (hsa.trans (hay.trans hyt)).ne', sub_ne_zero.mpr (hay.trans hyt).ne',
      sub_ne_zero.mpr (hsa.trans (hay.trans (hyt.trans htd))).ne',
      sub_ne_zero.mpr (hay.trans (hyt.trans htd)).ne']
    ring
  apply sub_pos.mp
  rw [hdiff]
  exact mul_pos (sub_pos.mpr htd) hpos

end SPR.N7
