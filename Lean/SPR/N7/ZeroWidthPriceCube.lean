import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# An open cube covering all strict prices of the zero width face

The cube coordinates preserve every genuine strict price.
The first coordinate is the positive square root of the
normalized early amplitude. The others encode the second
amplitude and the strict price slack.
-/

namespace SPR.N7

/-- The second amplitude reconstructed from the first two open
cube coordinates. -/
noncomputable def zeroWidthCubeD (X Y : ℝ) : ℝ :=
  (1 + X) / ((1 - Y) * (1 + X + (1 - X) * Y))

/-- The strict baseline boundary for the third raw price. -/
noncomputable def zeroWidthMaxPrice (a d : ℝ) : ℝ :=
  (1 - a) ^ 2 / (Real.sqrt (a * d) + Real.sqrt (a + d - 1)) ^ 2

/-- The true early amplitude and positive square-root price
give one exact bound on the remaining amplitude. -/
theorem zeroWidth_price_open {a d m : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hd : 1 < d) (hm : 0 < m)
    (hprice : Real.sqrt a + Real.sqrt (d * m) < Real.sqrt (1 + m)) :
    m < zeroWidthMaxPrice a d := by
  have hd₀ : 0 < d := zero_lt_one.trans hd
  let A := Real.sqrt (a * d)
  let L := Real.sqrt (a + d - 1)
  let W := Real.sqrt m
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos ha hd₀)
  have hL : 0 < L := Real.sqrt_pos.mpr (by linarith only [ha, hd])
  have hW : 0 < W := Real.sqrt_pos.mpr hm
  have hdA : A ^ 2 = a * d := Real.sq_sqrt (mul_pos ha hd₀).le
  have hdL : L ^ 2 = a + d - 1 := Real.sq_sqrt (by linarith only [ha, hd])
  have hdW : W ^ 2 = m := Real.sq_sqrt hm.le
  have hmul : A = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha.le d
  have hraw := (sq_lt_sq₀
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mpr hprice
  rw [Real.sqrt_mul hd₀.le, Real.sq_sqrt (by linarith only [hm] : 0 ≤ 1 + m)] at hraw
  have htrue : (Real.sqrt a + Real.sqrt d * W) ^ 2 = a + d * m + 2 * A * W := by
    calc
      _ = (Real.sqrt a) ^ 2 + (Real.sqrt d * W) ^ 2 +
          2 * (Real.sqrt a * Real.sqrt d) * W := by ring
      _ = _ := by rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hd₀.le, hdW, ← hmul]
  change (Real.sqrt a + Real.sqrt d * W) ^ 2 < 1 + m at hraw
  rw [htrue] at hraw
  have hraw' : (d - 1) * W ^ 2 + 2 * A * W < 1 - a := by
    rw [hdW]
    nlinarith only [hraw]
  let w := (1 - a) / (A + L)
  have hw : 0 < w := div_pos (sub_pos.mpr ha₁) (add_pos hA hL)
  have hwprod : w * (A + L) = 1 - a := div_mul_cancel₀ _ (add_pos hA hL).ne'
  have hwother : (d - 1) * w = L - A := by
    apply mul_right_cancel₀ (add_pos hA hL).ne'
    linear_combination (d - 1) * hwprod - hdL + hdA
  have hweq : (d - 1) * w ^ 2 + 2 * A * w = 1 - a := by
    linear_combination w * hwother + hwprod
  have hy : W < w := by
    by_contra! hc
    have he := mul_nonneg (sub_nonneg.mpr hc)
      (add_nonneg (mul_nonneg (sub_pos.mpr hd).le (add_nonneg hW.le hw.le))
        (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA.le))
    nlinarith only [he, hraw', hweq]
  have hh := (sq_lt_sq₀ hW.le hw.le).mpr hy
  rw [hdW] at hh
  simpa only [w, div_pow, zeroWidthMaxPrice, A, L] using hh

/-- The explicit three rational coordinate functions cover
every strict-price triple (a,d,m) of the zero-width chart. -/
theorem zeroWidth_price_cube {a d m : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hd : 1 < d) (hm : 0 < m) (hmax : m < zeroWidthMaxPrice a d) :
    ∃ X Y Z : ℝ, X ∈ Set.Ioo 0 1 ∧ Y ∈ Set.Ioo 0 1 ∧ Z ∈ Set.Ioo 0 1 ∧
      a = X ^ 2 ∧ d = zeroWidthCubeD X Y ∧
      m = Z * ((1 - X) ^ 2 * (1 + X) * (1 - Y) * (1 + X + (1 - X) * Y)) /
        (2 * X + (1 - X) * Y) ^ 2 := by
  let X := Real.sqrt a
  let k := Real.sqrt ((a + d - 1) / (a * d))
  let Y := X * (k - 1) / (1 - X)
  let Z := m / zeroWidthMaxPrice a d
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have haD : 0 < a * d := mul_pos ha hd₀
  have hQ : 0 < a + d - 1 := by linarith only [ha, hd]
  have hX : 0 < X := Real.sqrt_pos.mpr ha
  have hX₁ : X < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt ha.le ha₁
  have hX₂ : X ^ 2 = a := Real.sq_sqrt ha.le
  have hkm : 0 < k := Real.sqrt_pos.mpr (div_pos hQ haD)
  have hk₂ : k ^ 2 = (a + d - 1) / (a * d) := Real.sq_sqrt (div_pos hQ haD).le
  have hkprod : k ^ 2 * a * d = a + d - 1 := by
    apply (eq_div_iff haD.ne').mp at hk₂
    linear_combination hk₂
  have hk₁ : 1 < k := by
    apply (sq_lt_sq₀ zero_le_one hkm.le).mp
    rw [hk₂]
    apply (lt_div_iff₀ haD).mpr
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr hd)]
  have hXk : X * k < 1 := by
    apply (sq_lt_sq₀ (mul_nonneg hX.le hkm.le) zero_le_one).mp
    rw [mul_pow, hX₂, hk₂, ← mul_div_assoc]
    apply (div_lt_iff₀ haD).mpr
    nlinarith only [mul_pos ha (sub_pos.mpr ha₁)]
  have hY : 0 < Y := div_pos (mul_pos hX (sub_pos.mpr hk₁)) (sub_pos.mpr hX₁)
  have hY₁ : Y < 1 := (div_lt_one (sub_pos.mpr hX₁)).mpr (by nlinarith only [hXk])
  have hYeq : X * k = X + (1 - X) * Y := by
    have h := div_mul_cancel₀ (X * (k - 1)) (sub_pos.mpr hX₁).ne'
    change Y * (1 - X) = _ at h
    linear_combination -h
  have hfact : (1 - Y) * (1 + X + (1 - X) * Y) * (1 - X) =
      1 - a * k ^ 2 := by
    rw [← hX₂]
    linear_combination (X * k + X + (1 - X) * Y) * hYeq
  have hden : 0 < (1 - Y) * (1 + X + (1 - X) * Y) := by positivity
  have hd' : d = zeroWidthCubeD X Y := by
    unfold zeroWidthCubeD
    apply (eq_div_iff hden.ne').mpr
    apply mul_right_cancel₀ (sub_pos.mpr hX₁).ne'
    linear_combination d * hfact - hkprod + hX₂
  have hroot : Real.sqrt (a + d - 1) = Real.sqrt (a * d) * k := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hkm.le)).mp
    rw [mul_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt haD.le, hk₂]
    field_simp [haD.ne']
  have hm₀ : 0 < zeroWidthMaxPrice a d := by
    unfold zeroWidthMaxPrice
    exact div_pos (sq_pos_of_pos (sub_pos.mpr ha₁))
      (sq_pos_of_pos (add_pos (Real.sqrt_pos.mpr haD) (Real.sqrt_pos.mpr hQ)))
  have hZ : 0 < Z := div_pos hm hm₀
  have hZ₁ : Z < 1 := (div_lt_one hm₀).mpr hmax
  have hp : 0 < 2 * X + (1 - X) * Y := by positivity
  have hprice : zeroWidthMaxPrice a d =
      ((1 - X) ^ 2 * (1 + X) * (1 - Y) * (1 + X + (1 - X) * Y)) /
        (2 * X + (1 - X) * Y) ^ 2 := by
    unfold zeroWidthMaxPrice
    rw [hroot, show Real.sqrt (a * d) + Real.sqrt (a * d) * k =
      Real.sqrt (a * d) * (1 + k) by ring, mul_pow, Real.sq_sqrt haD.le]
    have hpk : 2 * X + (1 - X) * Y = X * (1 + k) := by linear_combination -hYeq
    rw [hpk, mul_pow, hX₂]
    have hdiff : 1 - a = (1 - X) * (1 + X) := by rw [← hX₂]; ring
    rw [hdiff]
    have hdk : d * ((1 - Y) * (1 + X + (1 - X) * Y)) = 1 + X :=
      (eq_div_iff hden.ne').mp hd'
    have hbase : 0 < a * (1 + k) ^ 2 := mul_pos ha (sq_pos_of_pos (by positivity))
    rw [show a * d * (1 + k) ^ 2 = d * (a * (1 + k) ^ 2) by ring, div_mul_eq_div_div]
    congr 1
    apply (div_eq_iff hd₀.ne').mpr
    linear_combination -(1 - X) ^ 2 * (1 + X) * hdk
  refine ⟨X, Y, Z, ⟨hX, hX₁⟩, ⟨hY, hY₁⟩, ⟨hZ, hZ₁⟩, hX₂.symm, hd', ?_⟩
  rw [mul_div_assoc, ← hprice]
  exact (div_mul_cancel₀ _ hm₀.ne').symm

end SPR.N7
