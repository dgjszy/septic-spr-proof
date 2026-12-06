import SPR.N7.SinglePoleSquarePricePath

/-!
# The real-square spectral motion reaches an ordinary width face

The original spectrum is the starting point up to a common
positive scale. The two decreasing ordinary coefficients
force the constant or quadratic face, while the strict price
and the positive cubic coefficient are preserved.
-/

namespace SPR.N7

open Polynomial Set

/-- A strict real-square terminal chart reaches the constant
or quadratic width face at the same three reference poles. -/
theorem SinglePoleMotionExit.square_width_face (E : SinglePoleMotionExit) {r : ℝ}
    (hr : r ∈ Ioo 0 E.u) (h₂ : 0 < E.H.coeff 2)
    (hSquare : ∀ t, E.H.eval t = E.H.coeff 2 * (t - r) ^ 2) :
    ∃ x ∈ Ioo (0 : ℝ) 1, (∀ i, 0 ≤ (E.squareWidth x).coeff i) ∧
      0 < (E.squareWidth x).coeff 3 ∧
      ((E.squareWidth x).coeff 0 = 0 ∨ (E.squareWidth x).coeff 2 = 0) ∧
      singlePolePricePass E.u E.l E.m E.v (E.squareLower x) := by
  obtain ⟨x₀, hx₀, k, hk, hH, _, hW⟩ := E.square_start hr h₂ hSquare
  let d (j : Fin 3) (i : Fin 4) := E.squareWidthMagnitude i j
  let J (i : Fin 4) := squareWidthReading (d 0 i) (d 1 i) (d 2 i)
  have hd (j : Fin 3) (i : Fin 4) : 0 < d j i := E.squareWidthMagnitude_pos i j
  have hcoeff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (i : Fin 4) :
      (E.squareWidth x).coeff i.val = (-1 : ℝ) ^ (i.val + 1) * J i x :=
    E.squareWidth_coeff hx.1 hx.2 i
  have hWn (i : ℕ) : 0 ≤ (E.squareWidth x₀).coeff i := by
    rw [hW, coeff_C_mul]
    exact mul_nonneg hk.le (E.U_nonneg i)
  have ht : 0 < (E.squareWidth x₀).coeff 3 := by
    rw [hW, coeff_C_mul]
    exact mul_pos hk E.U_top_pos
  have hneg₀ : J 0 x₀ ≤ 0 := by
    have he : (E.squareWidth x₀).coeff 0 = -J 0 x₀ := by
      have he := hcoeff hx₀ (0 : Fin 4)
      norm_num at he
      exact he
    linarith only [he, hWn 0]
  have hneg₂ : J 2 x₀ ≤ 0 := by
    have he : (E.squareWidth x₀).coeff 2 = -J 2 x₀ := by
      have he := hcoeff hx₀ (2 : Fin 4)
      norm_num at he
      exact he
    linarith only [he, hWn 2]
  obtain ⟨x, hx, hx₁, h₀, h₂', hface, hmono⟩ :=
    singlePole_square_width_terminal hx₀ (hd 0) (hd 1) (hd 2) hneg₀ hneg₂
  change J 0 x = 0 ∨ J 2 x = 0 at hface
  have hi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx₀.1.trans_le hx.1, hx₁⟩
  have hw₀ : (E.squareWidth x).coeff 0 = -J 0 x := by
    have he := hcoeff hi (0 : Fin 4)
    norm_num at he
    exact he
  have hw₁ : (E.squareWidth x).coeff 1 = J 1 x := by
    have he := hcoeff hi (1 : Fin 4)
    norm_num at he
    exact he
  have hw₂ : (E.squareWidth x).coeff 2 = -J 2 x := by
    have he := hcoeff hi (2 : Fin 4)
    norm_num at he
    exact he
  have hw₃ : (E.squareWidth x).coeff 3 = J 3 x := by
    have he := hcoeff hi (3 : Fin 4)
    norm_num at he
    exact he
  have hw₁₀ : (E.squareWidth x₀).coeff 1 = J 1 x₀ := by
    have he := hcoeff hx₀ (1 : Fin 4)
    norm_num at he
    exact he
  have hw₃₀ : (E.squareWidth x₀).coeff 3 = J 3 x₀ := by
    have he := hcoeff hx₀ (3 : Fin 4)
    norm_num at he
    exact he
  have htop : 0 < (E.squareWidth x).coeff 3 := by
    rw [hw₃]
    exact (hw₃₀ ▸ ht).trans_le (hmono 3)
  have hwidth (i : ℕ) : 0 ≤ (E.squareWidth x).coeff i := by
    match i with
    | 0 =>
      rw [hw₀]
      exact neg_nonneg.mpr h₀
    | 1 =>
      rw [hw₁]
      exact (hw₁₀ ▸ hWn 1).trans (hmono 1)
    | 2 =>
      rw [hw₂]
      exact neg_nonneg.mpr h₂'
    | 3 => exact htop.le
    | i + 4 =>
      rw [coeff_eq_zero_of_natDegree_lt ((E.square_spectrum x).2.2.1.trans_lt (by omega))]
  have hzero : (E.squareWidth x).coeff 0 = 0 ∨ (E.squareWidth x).coeff 2 = 0 := by
    rcases hface with he | he
    · exact Or.inl (by rw [hw₀, he, neg_zero])
    · exact Or.inr (by rw [hw₂, he, neg_zero])
  have hPrice₀ : singlePolePricePass E.u E.l E.m E.v (E.squareLower x₀) := by
    rw [hH, singlePolePricePass_scale hk]
    exact E.strict_price
  have hpos (t : ℝ) (ht : t = 0 ∨ t = E.u) : 0 < E.H.eval t := by
    rw [hSquare]
    rcases ht with rfl | rfl
    · exact mul_pos h₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.1.ne))
    · exact mul_pos h₂ (sq_pos_of_pos (sub_pos.mpr hr.2))
  let B := E.toBaseline (hpos 0 (Or.inl rfl)) (hpos E.u (Or.inr rfl))
  let K := singlePoleContactRatio E.l E.m
  obtain ⟨hKv, hK₀, hK₁⟩ := B.contact_ratio_order
  have hKu : 0 < K E.u := div_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr E.u_l) (sub_neg.mpr (E.u_l.trans E.l_m)))
    (sub_pos.mpr (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one))))
  have hmonoPrice := singlePole_square_price_antitone hKu (hK₁.trans hK₀) hKv hx.1
  have hp₀ := (E.square_price_iff hx₀.1 hx₀.2).mp hPrice₀
  have hp := (E.square_price_iff hi.1 hi.2).mpr (hmonoPrice.trans_lt hp₀)
  exact ⟨x, hi, hwidth, htop, hzero, hp⟩

end SPR.N7
