import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Both short-window endpoint prices in the zero constant face

The same two early readings give the middle-pole lower bound and
a product lower bound. The latter permits the smaller middle-pole
branch to retain the actual last reference parameter.
-/

namespace SPR.N7

/-- The shape function is strictly increasing between zero and one. -/
theorem lastWord_short_fee_increases {b B : ℝ} (hb : 0 ≤ b) (hbB : b < B) (hB : B ≤ 1) :
    b / (1 + b) ^ 2 < B / (1 + B) ^ 2 := by
  apply (div_lt_div_iff₀ (sq_pos_of_pos (by linarith only [hb] : 0 < 1 + b))
    (sq_pos_of_pos (by linarith only [hb, hbB] : 0 < 1 + B))).mpr
  have hp : 0 < (B - b) * (1 - b * B) := by
    have h := mul_le_mul_of_nonneg_left hB hb
    rw [mul_one] at h
    exact mul_pos (sub_pos.mpr hbB) (sub_pos.mpr (h.trans_lt (hbB.trans_le hB)))
  nlinarith only [hp]

/-- The true last-pole secant price is smaller than its explicit
bound using the proven first-and-middle pole product. -/
theorem lastWord_short_actual_secant_bound {R p Q : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hQ : 0 < Q) (hQ₁ : Q < 1) (hprod : 2 < p * R) :
    2 * (1 + p) * R * Q / ((Q + p) * (Q + R) * (R + p)) < 2 * R / ((1 + R) * (R + 2 / R)) := by
  have hQp := add_pos hQ hp
  have hQR := add_pos hQ hR
  have hRp := add_pos hR hp
  have hR₁ := add_pos zero_lt_one hR
  have hp₁ := add_pos zero_lt_one hp
  have hprod' : Q < p * R := hQ₁.trans ((by norm_num : (1 : ℝ) < 2).trans hprod)
  have hq : Q / ((Q + p) * (Q + R)) < 1 / ((1 + p) * (1 + R)) := by
    apply (div_lt_div_iff₀ (mul_pos hQp hQR) (mul_pos hp₁ hR₁)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hQ₁) (sub_pos.mpr hprod')]
  have h : 2 / R < p := (div_lt_iff₀ hR).mpr (by simpa only [mul_comm] using hprod)
  calc
    _ = (2 * (1 + p) * R / (R + p)) * (Q / ((Q + p) * (Q + R))) := by
      field_simp [hQp.ne', hQR.ne', hRp.ne']
    _ < (2 * (1 + p) * R / (R + p)) * (1 / ((1 + p) * (1 + R))) :=
      mul_lt_mul_of_pos_left hq (by positivity)
    _ = 2 * R / ((1 + R) * (R + p)) := by
      field_simp [hRp.ne', hp₁.ne', hR₁.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (mul_pos hR₁ (add_pos hR (by positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add_right h.le _) hR₁.le)

/-- The endpoint quartic expression retains a strict positive margin
throughout the small-middle-pole branch. -/
theorem lastWord_short_small_middle_polynomial {Z : ℝ} (hZ : 2 ≤ Z) (hZ₁ : Z ≤ 3) :
    let R := Z ^ 2 - 1
    16 * (Z + 1) ^ 2 * R ^ 2 < (16 * Z ^ 3 - R ^ 2) * (R ^ 2 + 2) := by
  let Y := Z - 2
  have hY : 0 ≤ Y := sub_nonneg.mpr hZ
  have hY₁ : Y ≤ 1 := by unfold Y; linarith only [hZ₁]
  have hp : Y ^ 8 ≤ 1 := pow_le_one₀ hY hY₁
  have hpos :
      0 < 13 + 384 * Y + 1848 * Y ^ 2 + 2864 * Y ^ 3 + 2008 * Y ^ 4 +
        688 * Y ^ 5 + 100 * Y ^ 6 - Y ^ 8 := by
    have hsum : 0 ≤ 384 * Y + 1848 * Y ^ 2 + 2864 * Y ^ 3 + 2008 * Y ^ 4 +
        688 * Y ^ 5 + 100 * Y ^ 6 := by positivity
    linarith only [hp, hsum]
  dsimp only
  unfold Y at hpos
  linarith only [hpos, show (16 * Z ^ 3 - (Z ^ 2 - 1) ^ 2) * ((Z ^ 2 - 1) ^ 2 + 2) -
      16 * (Z + 1) ^ 2 * (Z ^ 2 - 1) ^ 2 =
      13 + 384 * (Z - 2) + 1848 * (Z - 2) ^ 2 + 2864 * (Z - 2) ^ 3 +
        2008 * (Z - 2) ^ 4 + 688 * (Z - 2) ^ 5 + 100 * (Z - 2) ^ 6 - (Z - 2) ^ 8 by ring]

/-- The explicit small-middle-pole endpoint returns the required
charge against the actual secant upper bound. -/
theorem lastWord_short_small_middle_fee {R Z b γ : ℝ}
    (hR : 3 < R) (hR₁ : R ≤ 25 / 4) (hZ : 0 < Z) (hZ₂ : Z ^ 2 = 1 + R)
    (hb : Z⁻¹ < b) (hb₁ : b ≤ 1) (hγ : γ ≤ R ^ 2 / (8 * Z ^ 3)) :
    2 * R / ((1 + R) * (R + 2 / R)) < (2 - γ) * b / (1 + b) ^ 2 := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hZ₀ : 2 ≤ Z := by
    by_contra! h
    nlinarith only [hR, hZ₂, mul_pos (sub_pos.mpr h) (show 0 < 2 + Z by positivity)]
  have hZ₁ : Z ≤ 3 := by
    by_contra! h
    nlinarith only [hR₁, hZ₂, mul_pos (sub_pos.mpr h) (show 0 < Z + 3 by positivity)]
  have hZe : Z ^ 2 - 1 = R := by linarith only [hZ₂]
  have hPoly := lastWord_short_small_middle_polynomial hZ₀ hZ₁
  dsimp only at hPoly
  rw [hZe] at hPoly
  have hZp : 0 < Z + 1 := by positivity
  have hCoeff : 0 < 2 - R ^ 2 / (8 * Z ^ 3) := by
    have hp : 0 < (16 * Z ^ 3 - R ^ 2) * (R ^ 2 + 2) :=
      (by positivity : 0 ≤ 16 * (Z + 1) ^ 2 * R ^ 2).trans_lt hPoly
    have he := pos_of_mul_pos_left hp (by positivity : 0 ≤ R ^ 2 + 2)
    have hi := (div_lt_iff₀ (show 0 < 8 * Z ^ 3 by positivity)).mpr
      (show R ^ 2 < 2 * (8 * Z ^ 3) by linarith only [he])
    exact sub_pos.mpr hi
  have hFirst :
      2 * R / ((1 + R) * (R + 2 / R)) <
        (2 - R ^ 2 / (8 * Z ^ 3)) * Z⁻¹ / (1 + Z⁻¹) ^ 2 := by
    have hhL : 2 * R / ((1 + R) * (R + 2 / R)) = 2 * R ^ 2 / (Z ^ 2 * (R ^ 2 + 2)) := by
      rw [← hZ₂]
      field_simp [hZ.ne', hR₀.ne', (show 0 < R ^ 2 + 2 by positivity).ne',
        (show 0 < R + 2 / R by positivity).ne']
      <;> ring
    rw [hhL]
    have hhR : (2 - R ^ 2 / (8 * Z ^ 3)) * Z⁻¹ / (1 + Z⁻¹) ^ 2 =
        (16 * Z ^ 3 - R ^ 2) / (8 * Z ^ 2 * (Z + 1) ^ 2) := by
      field_simp [hZ.ne', hZp.ne', (show 0 < 1 + Z⁻¹ by positivity).ne']
      <;> ring
    rw [hhR]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_lt_mul_of_pos_left hPoly (sq_pos_of_pos hZ)
    nlinarith only [h]
  have hfee := lastWord_short_fee_increases (inv_nonneg.mpr hZ.le) hb hb₁
  have hB : 0 < b := (inv_pos.mpr hZ).trans hb
  rw [mul_div_assoc, mul_div_assoc] at hFirst ⊢
  exact (hFirst.trans (mul_lt_mul_of_pos_left hfee hCoeff)).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hγ _) (div_nonneg hB.le (sq_nonneg _)))

end SPR.N7
