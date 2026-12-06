import Mathlib.Tactic

/-!
# The algebraic half-distance tests of the single-pole chart

The cubic ordinary-width vertex has a positive lower bound when
the first pole lies at or beyond the midpoint. The second
candidate price bound is then incompatible with the late root
lying before the outer contact.
-/

namespace SPR.N7

private theorem halfDistance_fourth_power_bound {k x : ℝ} (hk : 2 ≤ k) (hx : k ≤ x) :
    (3 - x) * (x + k) ^ 4 ≤ (3 - k) * (2 * k) ^ 4 := by
  let y := x - k
  let w := 2 * k
  let L := 3 - k
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hw : 0 ≤ w := by unfold w; linarith
  have hc₁ : 0 ≤ w - 4 * L := by unfold w L; linarith
  have hc₂ : 0 ≤ 4 * w - 6 * L := by unfold w L; linarith
  have hc₃ : 0 ≤ 6 * w - 4 * L := by unfold w L; linarith
  have hc₄ : 0 ≤ 4 * w - L := by unfold w L; linarith
  apply sub_nonneg.mp
  calc
    _ = w ^ 3 * (w - 4 * L) * y + w ^ 2 * (4 * w - 6 * L) * y ^ 2 +
        w * (6 * w - 4 * L) * y ^ 3 + (4 * w - L) * y ^ 4 + y ^ 5 := by
      unfold w L y
      ring
    _ ≥ 0 := add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hw _) hc₁) hy)
      (mul_nonneg (mul_nonneg (sq_nonneg w) hc₂) (sq_nonneg y)))
      (mul_nonneg (mul_nonneg hw hc₃) (pow_nonneg hy _)))
      (mul_nonneg hc₄ (pow_nonneg hy _))) (pow_nonneg hy _)

/-- At the cubic ordinary-width vertex, the exact quantity of A33 is
strictly positive whenever (2 ≤ k < a,b). -/
theorem singlePole_cubic_vertex_pos {a b k : ℝ}
    (hk : 2 ≤ k) (hka : k < a) (hkb : k < b) :
    0 < a ^ 2 * b ^ 2 * (a + b - k - 3) + k +
      (a + b - 1) * (4 * k + 1 - 2 * k / a - 2 * k / b) := by
  let x := a + b - k
  let P := a ^ 2 * b ^ 2
  have hk₀ : 0 < k := by linarith only [hk]
  have ha := hk₀.trans hka
  have hb := hk₀.trans hkb
  have hkx : k < x := by unfold x; linarith only [hka, hkb]
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hdiva : 2 * k / a ≤ 2 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [hka]
  have hdivb : 2 * k / b ≤ 2 := by
    apply (div_le_iff₀ hb).mpr
    linarith only [hkb]
  have hC : 4 * k - 3 ≤ 4 * k + 1 - 2 * k / a - 2 * k / b := by linarith only [hdiva, hdivb]
  have hCd : 0 ≤ 4 * k - 3 := by linarith only [hk]
  have hS : 2 * k - 1 ≤ a + b - 1 := by linarith only [hka, hkb]
  have hSd : 0 ≤ 2 * k - 1 := by linarith only [hk]
  have hp := mul_le_mul hS hC hCd (hSd.trans hS)
  change 0 < P * (x - 3) + k + (a + b - 1) * (4 * k + 1 - 2 * k / a - 2 * k / b)
  by_cases hx : 3 ≤ x
  · have hPx := mul_nonneg hP (sub_nonneg.mpr hx)
    have hrg := mul_nonneg hSd hCd
    linarith only [hPx, hrg, hp, hk₀]
  · have hxp : 0 < 3 - x := sub_pos.mpr (lt_of_not_ge hx)
    have hAM : a * b ≤ ((x + k) / 2) ^ 2 := by
      unfold x
      nlinarith only [sq_nonneg (a - b)]
    have hPbound : P ≤ ((x + k) / 2) ^ 4 := by
      have h := (sq_le_sq₀ (mul_nonneg ha.le hb.le) (sq_nonneg _)).mpr hAM
      unfold P
      convert h using 1 <;> ring
    have hcost : P * (3 - x) ≤ (3 - k) * k ^ 4 := by
      calc
        _ ≤ ((x + k) / 2) ^ 4 * (3 - x) := mul_le_mul_of_nonneg_right hPbound hxp.le
        _ = (3 - x) * (x + k) ^ 4 / 16 := by ring
        _ ≤ ((3 - k) * (2 * k) ^ 4) / 16 :=
          div_le_div_of_nonneg_right (halfDistance_fourth_power_bound hk hkx.le) (by norm_num)
        _ = _ := by ring
    have hstrict : 0 < k + (2 * k - 1) * (4 * k - 3) - (3 - k) * k ^ 4 := by
      have hs : 0 < k ^ 2 - 3 := by
        have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hk₀.le).mpr hk
        linarith only [h]
      have h := mul_pos (pow_pos (show 0 < k - 1 by linarith only [hk]) 3) hs
      nlinarith only [h]
    nlinarith only [hcost, hstrict, hp]

/-- The alternative lower bound for the strict baseline forces the
first pole below one half. -/
theorem singlePole_half_distance_of_alternative {u m τ : ℝ}
    (hu : 0 < u) (hum : u < m) (hm : m < 1)
    (hτ : τ < u)
    (h : (1 - τ) * u ^ 3 < (1 - u) ^ 2 * τ * (m - u)) :
    u < 1 / 2 := by
  by_contra! ht
  have hu₁ := sub_pos.mpr (hum.trans hm)
  have hmu := sub_pos.mpr hum
  have hmul₁ : τ * (m - u) < u * (1 - u) :=
    (mul_lt_mul_of_pos_right hτ hmu).trans (mul_lt_mul_of_pos_left (by linarith only [hm]) hu)
  have hmul₂ := mul_lt_mul_of_pos_left hmul₁ (sq_pos_of_pos hu₁)
  have hsq : (1 - u) ^ 2 ≤ u ^ 2 :=
    (sq_le_sq₀ hu₁.le hu.le).mpr (by linarith only [ht])
  have hmul₃ := mul_le_mul_of_nonneg_right hsq (mul_nonneg hu.le hu₁.le)
  have hmul₄ := mul_lt_mul_of_pos_right (show 1 - u < 1 - τ by linarith only [hτ]) (pow_pos hu 3)
  nlinarith only [h, hmul₂, hmul₃, hmul₄]

/-- The same four ordinary width weights in the moment equation
force the late reciprocal gap past (a+b-1) at the midpoint. -/
theorem singlePole_moment_forces_gamma {a b k γ w₀ w₁ w₂ w₃ : ℝ}
    (hk : 2 ≤ k) (ha : k < a) (hb : k < b) (hγ : 0 < γ)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1)
    (hEq : let P := a ^ 2 * b ^ 2
      let μ := w₁ + 2 * w₂ + 3 * w₃
      γ * (P - (k * w₂ + (4 * k + 1 - 2 * k / a - 2 * k / b) * w₃)) =
        P * (2 * (a + b) - 1 - k - μ) + k * w₃) :
    a + b - 1 < γ := by
  let P := a ^ 2 * b ^ 2
  let μ := w₁ + 2 * w₂ + 3 * w₃
  let C := k * w₂ + (4 * k + 1 - 2 * k / a - 2 * k / b) * w₃
  let x := a + b - k
  let S := a + b - 1
  have hk₀ : 0 < k := by linarith only [hk]
  have hP : 0 < P := mul_pos (sq_pos_of_pos (hk₀.trans ha)) (sq_pos_of_pos (hk₀.trans hb))
  have hx : k < x := by unfold x; linarith only [ha, hb]
  have hS : 0 < S := by unfold S; linarith only [hk, ha, hb]
  have hμ : μ ≤ 3 := by unfold μ; linarith only [hsum, hw₀, hw₁, hw₂]
  have hW : 0 < 2 * (a + b) - 1 - k - μ := by linarith only [hk, ha, hb, hμ]
  change γ * (P - C) = P * (2 * (a + b) - 1 - k - μ) + k * w₃ at hEq
  have hPC : 0 < P - C := by
    have hp : 0 < γ * (P - C) := by
      rw [hEq]
      exact add_pos_of_pos_of_nonneg (mul_pos hP hW) (mul_nonneg hk₀.le hw₃)
    exact pos_of_mul_pos_right hp hγ.le
  let p₀ := P * x
  let p₁ := P * (x - 1)
  let p₂ := P * (x - 2) + S * k
  let p₃ := P * (x - 3) + k + S * (4 * k + 1 - 2 * k / a - 2 * k / b)
  have hp₀ : 0 < p₀ := mul_pos hP (hk₀.trans hx)
  have hp₁ : 0 < p₁ := mul_pos hP (by linarith only [hk, hx])
  have hp₂ : 0 < p₂ := add_pos (mul_pos hP (by linarith only [hk, hx])) (mul_pos hS hk₀)
  have hp₃ : 0 < p₃ := singlePole_cubic_vertex_pos hk ha hb
  let N := min p₀ (min p₁ (min p₂ p₃))
  have hN : 0 < N := lt_min hp₀ (lt_min hp₁ (lt_min hp₂ hp₃))
  have hn₀ : N ≤ p₀ := min_le_left _ _
  have hn₁ : N ≤ p₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hn₂ : N ≤ p₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hn₃ : N ≤ p₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmix : 0 < w₀ * p₀ + w₁ * p₁ + w₂ * p₂ + w₃ * p₃ := by
    have h₀ := mul_le_mul_of_nonneg_left hn₀ hw₀
    have h₁ := mul_le_mul_of_nonneg_left hn₁ hw₁
    have h₂ := mul_le_mul_of_nonneg_left hn₂ hw₂
    have h₃ := mul_le_mul_of_nonneg_left hn₃ hw₃
    have he := congrArg (fun z : ℝ ↦ z * N) hsum
    nlinarith only [hN, h₀, h₁, h₂, h₃, he]
  change S < γ
  apply lt_of_mul_lt_mul_right _ hPC.le
  apply sub_pos.mp
  rw [hEq]
  calc
    _ = w₀ * p₀ + w₁ * p₁ + w₂ * p₂ + w₃ * p₃ := by
      have he := congrArg (fun z : ℝ ↦ z * (P * x)) hsum
      unfold p₀ p₁ p₂ p₃
      dsimp only at he
      unfold S μ C
      unfold x at he ⊢
      linear_combination -he
    _ > 0 := hmix

end SPR.N7
