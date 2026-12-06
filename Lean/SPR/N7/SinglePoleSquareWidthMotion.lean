import SPR.N7.SinglePoleSquareReadings

/-!
# The ordinary widths on the real-square amplitude path

The three masses have fixed signed factors. Their contributions
to the four ordinary coefficients combine to one monotone reading
for each power, with alternating ordinary signs.
-/

namespace SPR.N7

open Polynomial Finset SPR.General.RadiusBound

/-- The fixed magnitudes multiplying the three square amplitudes. -/
noncomputable def SinglePoleMotionExit.squareWidthMagnitude (E : SinglePoleMotionExit)
    (i : Fin 4) (j : Fin 3) : ℝ :=
  let p := E.poles j
  let g := (singlePoleContactPair E.l E.m).eval p
  squarePoleMassFactor E.u E.v E.l E.m j *
    singlePoleWidthBasisMagnitude (E.l + E.m) (E.l * E.m) g (1 - p)
      (singlePoleConjugate E.l E.m p) i

/-- All magnitudes in the three-pole expansion are strictly positive. -/
theorem SinglePoleMotionExit.squareWidthMagnitude_pos (E : SinglePoleMotionExit)
    (i : Fin 4) (j : Fin 3) : 0 < E.squareWidthMagnitude i j := by
  have hu := E.x_pos.trans E.x_u
  have hl := hu.trans E.u_l
  have hm := hl.trans E.l_m
  exact mul_pos (squarePoleMassFactor_pos hu E.u_l E.l_m E.m_v E.v_one j)
    (singlePoleWidthBasisMagnitude_pos (add_pos hl hm) (mul_pos hl hm) (E.pole_contact_pos j)
      (sub_pos.mpr (E.pole_lt_one j)) (E.pole_conjugate_pos j) i)

/-- Each ordinary coefficient is the exact signed square reading. -/
theorem SinglePoleMotionExit.squareWidth_coeff (E : SinglePoleMotionExit) {x : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (i : Fin 4) :
    (E.squareWidth x).coeff i.val =
      (-1 : ℝ) ^ (i.val + 1) *
        squareWidthReading (E.squareWidthMagnitude i 0) (E.squareWidthMagnitude i 1)
          (E.squareWidthMagnitude i 2) x := by
  let T := E.poles
  let G := singlePoleContactPair E.l E.m
  let H := E.squareLower x
  let I := E.squareEarly x
  let f (j : Fin 3) := squarePoleMassFactor E.u E.v E.l E.m j
  let b (j : Fin 3) := singlePoleWidthBasisMagnitude (E.l + E.m) (E.l * E.m)
    (G.eval (T j)) (1 - T j) (singlePoleConjugate E.l E.m (T j)) i
  let c (j : Fin 3) := G.eval (T j) * I.eval (T j) / (nodeOmit T j).eval (T j)
  let B (j : Fin 3) := (X - C (singlePoleConjugate E.l E.m (T j))) *
    (C ((G.eval (T j))⁻¹) * G + C ((1 - T j)⁻¹) * (1 - X))
  have hs (t : ℝ) (ht : t = 0 ∨ t = E.u ∨ t = E.v) :
      (1 - t) ^ 2 * H.eval t = (G.eval t) ^ 2 * I.eval t := by
    rcases ht with rfl | rfl | rfl
    · exact E.squareEarly_reading x 0
    · exact E.squareEarly_reading x 1
    · exact E.squareEarly_reading x 2
  obtain ⟨h₀, h₁, h₂⟩ := singlePole_square_masses (E.x_pos.trans E.x_u) E.u_l E.l_m E.m_v E.v_one
    hx hx₁ (E.squareLower_eval x) hs
  change c 0 = f 0 * x ^ 2 at h₀
  change c 1 = -(f 1 * (1 - x) ^ 2) at h₁
  change c 2 = f 2 at h₂
  have hB (j : Fin 3) : (C (c j) * B j).coeff i.val =
      (-1 : ℝ) ^ (i.val + 1) * (c j * b j) := by
    rw [coeff_C_mul]
    unfold B
    rw [singlePoleWidthBasis_coeff i]
    exact mul_left_comm _ _ _
  have hW : E.squareWidth x = ∑ j, C (c j) * B j := by
    unfold SinglePoleMotionExit.squareWidth B
    simp only [mul_assoc]
    rfl
  rw [hW, finsetSum_coeff, Fin.sum_univ_three, hB 0, hB 1, hB 2, h₀, h₁, h₂]
  change _ = _ * squareWidthReading (f 0 * b 0) (f 1 * b 1) (f 2 * b 2) x
  unfold squareWidthReading
  ring

end SPR.N7
