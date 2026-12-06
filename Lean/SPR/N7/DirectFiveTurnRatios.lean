import SPR.N7.DirectFiveReciprocalWidth
import SPR.N7.DirectFiveRealQuadraticBounds

/-!
# Sheet ratios between consecutive reference poles

The positive and negative versions of each linear pole factor
have simple strict bounds on the real parameter axis.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The elementary ratio of a pole factor to its reflected factor. -/
noncomputable def contactTurn (k q : ℝ) : ℝ := (q - k) / (1 + q * k)

/-- For a positive pole, the positive turn is smaller than the
parameter. -/
theorem contactTurn_lt_parameter {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    contactTurn k q < q := by
  apply (div_lt_iff₀ (add_pos zero_lt_one (mul_pos hq hk))).mpr
  nlinarith only [hk, mul_pos hk (sq_pos_of_pos hq)]

/-- The magnitude of a negative turn is smaller than the reciprocal
of the positive parameter. -/
theorem contactTurn_neg_lt_inv {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    -contactTurn k q < q⁻¹ := by
  unfold contactTurn
  rw [← neg_div]
  apply (div_lt_iff₀ (add_pos zero_lt_one (mul_pos hq hk))).mpr
  rw [show q⁻¹ * (1 + q * k) = q⁻¹ + k by field_simp [hq.ne']]
  linarith only [hq, inv_pos.mpr hq]

/-- The turn has the sign of the gap from the pole. -/
theorem contactTurn_pos {k q : ℝ} (hk : 0 < k) (hkq : k < q) :
    0 < contactTurn k q :=
  div_pos (sub_pos.mpr hkq) (add_pos zero_lt_one (mul_pos (hk.trans hkq) hk))

/-- The turn is negative below a positive pole. -/
theorem contactTurn_neg {k q : ℝ} (hq : 0 < q) (hqk : q < k) :
    contactTurn k q < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr hqk) (add_pos zero_lt_one (mul_pos hq (hq.trans hqk)))

/-- Increasing the pole strictly decreases its turn at a fixed
positive parameter. -/
theorem contactTurn_pole_antitone {k l q : ℝ} (hk : 0 < k) (hkl : k < l) (hq : 0 < q) :
    contactTurn l q < contactTurn k q := by
  apply (div_lt_div_iff₀ (add_pos zero_lt_one (mul_pos hq (hk.trans hkl)))
    (add_pos zero_lt_one (mul_pos hq hk))).mpr
  have h := mul_pos (sub_pos.mpr hkl) (add_pos_of_nonneg_of_pos (sq_nonneg q) zero_lt_one)
  nlinarith only [h]

/-- The ratio of the two signed sheet values with a nonvanishing
reciprocal cofactor. -/
theorem direct_contact_sheet_ratio {u v w a b s d : ℝ} {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 < r i)
    (hP : fiveContactPolynomial u v w a b =
      C (-2) * nodeProduct r * (X ^ 2 + C s * X + C d))
    {q : ℝ} (hq : 0 < q) (hQ : 0 < reciprocalCofactor s d q) :
    let t := headCoordinate q
    let U := (sourceTriple u v w).eval t
    let A := (t - a) * (t - b) * (q + q⁻¹)
    (U - A) / (U + A) =
      -q * (contactTurn (r 0) q * contactTurn (r 1) q * contactTurn (r 2) q) *
        (contactCofactor s d q / reciprocalCofactor s d q) := by
  dsimp only
  obtain ⟨hX, hY⟩ := direct_contact_sheet_values hP hq.ne'
  rw [hX, hY]
  have hf (i : Fin 3) : 0 < 1 + q * r i := add_pos zero_lt_one (mul_pos hq (hr i))
  unfold contactTurn contactCofactor reciprocalCofactor
  have hQ' : 0 < 1 - s * q + d * q ^ 2 := hQ
  field_simp [hq.ne', (hf 0).ne', (hf 1).ne', (hf 2).ne', hQ'.ne']

/-- Above the physical origin, the large-cofactor comparison rules
out a unit positive ratio between the second and third poles. -/
theorem contact_ratio_late_lt_one {h r₁ r₂ r₃ q s d : ℝ}
    (hh : 0 < h) (h₁ : h < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ < q) (h₃ : q < r₃)
    (hP : 0 < contactCofactor s d q) (hQ : 0 < reciprocalCofactor s d q)
    (hbound : (q - h) ^ 2 * contactCofactor s d q ≤
      (1 + q * h) ^ 2 * reciprocalCofactor s d q) :
    -q * (contactTurn r₁ q * contactTurn r₂ q * contactTurn r₃ q) *
      (contactCofactor s d q / reciprocalCofactor s d q) < 1 := by
  let x := contactTurn r₁ q
  let y := contactTurn r₂ q
  let z := -contactTurn r₃ q
  let H := contactTurn h q
  let R := contactCofactor s d q / reciprocalCofactor s d q
  have hr₁ := hh.trans h₁
  have hr₂ := hr₁.trans h₁₂
  have hq := hr₂.trans h₂
  have hx : 0 < x := contactTurn_pos hr₁ (h₁₂.trans h₂)
  have hy : 0 < y := contactTurn_pos hr₂ h₂
  have hz : 0 < z := neg_pos.mpr (contactTurn_neg hq h₃)
  have hH : 0 < H := contactTurn_pos hh (h₁.trans (h₁₂.trans h₂))
  have hR : 0 < R := div_pos hP hQ
  have hxH : x < H := contactTurn_pole_antitone hh h₁ hq
  have hyH : y < H := contactTurn_pole_antitone hh (h₁.trans h₁₂) hq
  have hzI : z < q⁻¹ := contactTurn_neg_lt_inv (hq.trans h₃) hq
  have hqz : q * z < 1 := by
    have hm := mul_lt_mul_of_pos_left hzI hq
    rwa [mul_inv_cancel₀ hq.ne'] at hm
  have hg : 0 < 1 + q * h := add_pos zero_lt_one (mul_pos hq hh)
  have hHR : H ^ 2 * R ≤ 1 := by
    unfold H R contactTurn
    rw [div_pow, div_mul_div_comm]
    exact (div_le_one (mul_pos (pow_pos hg 2) hQ)).mpr hbound
  calc
    _ = q * z * (x * y) * R := by unfold x y z R; ring
    _ < 1 * (H * H) * R := by gcongr
    _ ≤ 1 := by simpa only [one_mul, pow_two] using hHR

/-- The small-cofactor comparison bounds the magnitude of the
negative ratio between the first and second poles by the parameter square. -/
theorem contact_ratio_early_abs_lt_square {r₁ r₂ r₃ q s d : ℝ}
    (hr₁ : 0 < r₁) (h₁ : r₁ < q) (h₂ : q < r₂) (h₂₃ : r₂ < r₃)
    (hP : 0 < contactCofactor s d q) (hQ : 0 < reciprocalCofactor s d q)
    (hbound : contactCofactor s d q ≤ q ^ 2 * reciprocalCofactor s d q) :
    q * (contactTurn r₁ q * contactTurn r₂ q * contactTurn r₃ q) *
      (contactCofactor s d q / reciprocalCofactor s d q) < q ^ 2 := by
  let x := contactTurn r₁ q
  let y := -contactTurn r₂ q
  let z := -contactTurn r₃ q
  let R := contactCofactor s d q / reciprocalCofactor s d q
  have hq := hr₁.trans h₁
  have h₃ := h₂.trans h₂₃
  have hx : 0 < x := contactTurn_pos hr₁ h₁
  have hy : 0 < y := neg_pos.mpr (contactTurn_neg hq h₂)
  have hz : 0 < z := neg_pos.mpr (contactTurn_neg hq h₃)
  have hR : 0 < R := div_pos hP hQ
  have hxq : x < q := contactTurn_lt_parameter hr₁ hq
  have hyI : y < q⁻¹ := contactTurn_neg_lt_inv (hq.trans h₂) hq
  have hzI : z < q⁻¹ := contactTurn_neg_lt_inv (hq.trans h₃) hq
  have hRle : R ≤ q ^ 2 := (div_le_iff₀ hQ).mpr hbound
  calc
    _ = q * (x * y * z) * R := by unfold x y z R; ring
    _ < q * (q * q⁻¹ * q⁻¹) * R := by gcongr
    _ = R := by rw [mul_inv_cancel₀ hq.ne', one_mul, mul_inv_cancel₀ hq.ne', one_mul]
    _ ≤ q ^ 2 := hRle

end SPR.N7
