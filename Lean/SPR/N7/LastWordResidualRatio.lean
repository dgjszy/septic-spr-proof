import Mathlib.Tactic

/-!
# The physical latter-pole comparison for the residual amplitude

The three true source roots bound three positive ratios.
The exact upper and lower spectral readings then cancel
the same factors, giving the strict amplitude comparison.
-/

namespace SPR.N7

/-- A ratio of distances before both poles decreases toward the
first pole. -/
theorem lastWord_left_ratio_lt {q w a g : ℝ} (hag : a < g) (hgq : g < q) (hqw : q < w) :
    (q - g) / (w - g) < (q - a) / (w - a) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hgq.trans hqw))
    (sub_pos.mpr (hag.trans (hgq.trans hqw)))).mpr
  nlinarith only [mul_pos (sub_pos.mpr hqw) (sub_pos.mpr hag)]

/-- A ratio of distances between the poles increases toward the
second pole. -/
theorem lastWord_middle_ratio_lt {q w z d : ℝ} (hqz : q < z) (hzd : z < d) (hdw : d < w) :
    (z - q) / (w - z) < (d - q) / (w - d) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hzd.trans hdw)) (sub_pos.mpr hdw)).mpr
  nlinarith only [mul_pos (sub_pos.mpr (hqz.trans (hzd.trans hdw))) (sub_pos.mpr hzd)]

/-- The last source root decreases its ratio on the ray
to the right of both reference poles. -/
theorem lastWord_right_ratio_lt {q w e f : ℝ} (hqw : q < w) (hwe : w < e) (hef : e < f) :
    (f - q) / (f - w) < (e - q) / (e - w) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hwe.trans hef)) (sub_pos.mpr hwe)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hqw) (sub_pos.mpr hef)]

/-- The reference first odd root gives the reverse ratio,
with exactly the same two reference poles. -/
theorem lastWord_reference_left_ratio_lt {q w b u : ℝ} (hbu : b < u) (huq : u < q)
    (hqw : q < w) : (w - b) / (q - b) < (w - u) / (q - u) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hbu.trans huq)) (sub_pos.mpr huq)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hqw) (sub_pos.mpr hbu)]

/-- The reference second odd root gives the reverse ratio in
its actual gap before the first lower contact. -/
theorem lastWord_reference_middle_ratio_lt {q w v c : ℝ} (hqv : q < v) (hvc : v < c)
    (hcw : c < w) : (w - c) / (c - q) < (w - v) / (v - q) := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (hqv.trans hvc)) (sub_pos.mpr hqv)).mpr
  nlinarith only [mul_pos (sub_pos.mpr (hqv.trans (hvc.trans hcw))) (sub_pos.mpr hvc)]

/-- The shared strict reference price, bounded by the three
actual source factors, gives the signed pole-amplitude ratio. -/
theorem lastWord_ratio_from_products {q w A B C D E S : ℝ}
    (hq : 0 < q) (hw : 0 < w) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E)
    (hS : S ≤ 1 / (A * D * E))
    (hprice : B * C < q / w * (A * B * E) ^ 2 * S) :
    w * (C * D) < q * (A * B * E) := by
  have hs := hprice.trans_le (mul_le_mul_of_nonneg_left hS
    (mul_nonneg (div_nonneg hq.le hw.le) (sq_nonneg (A * B * E))))
  have hprod := mul_pos (mul_pos hA hD) hE
  have hnew : B * C * (w * (A * D * E)) < q * (A * B * E) ^ 2 := by
    have h := (lt_div_iff₀ (mul_pos hw hprod)).mp (by
      calc
        B * C < q / w * (A * B * E) ^ 2 * (1 / (A * D * E)) := hs
        _ = (q * (A * B * E) ^ 2) / (w * (A * D * E)) := by
          field_simp [hw.ne', hA.ne', hD.ne', hE.ne'] <;> ring)
    exact h
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (mul_pos hA hB).le hE.le)
  nlinarith only [hnew]

/-- Normalizing the same positive spectral readings gives the
strict residual ratio at the last two reference poles. -/
theorem lastWord_residual_ratio_from_amplitudes {q w P₀ P₁ D₀ D₁ H₀ H₁ γ : ℝ}
    (hq : 0 < q) (hw : 0 < w) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hγ : 0 < γ)
    (he₀ : γ * P₀ ^ 2 = D₀ ^ 2 * H₀) (he₁ : γ * P₁ ^ 2 = D₁ ^ 2 * H₁)
    (hamp : w * (D₁ / D₀) < q * (P₁ / P₀)) :
    H₀ / q ^ 2 < H₁ / w ^ 2 := by
  have h₀ : 0 < w * (D₁ / D₀) := mul_pos hw (div_pos hD₁ hD₀)
  have h₁ : 0 < q * (P₁ / P₀) := mul_pos hq (div_pos hP₁ hP₀)
  have hs := (sq_lt_sq₀ h₀.le h₁.le).mpr hamp
  have hs' : P₀ ^ 2 * D₁ ^ 2 * w ^ 2 < P₁ ^ 2 * D₀ ^ 2 * q ^ 2 := by
    simp only [mul_pow, div_pow] at hs
    have ht := (div_lt_div_iff₀ (sq_pos_of_pos hD₀) (sq_pos_of_pos hP₀)).mp
      (by simpa only [← mul_div_assoc] using hs)
    nlinarith only [ht]
  have ht := mul_lt_mul_of_pos_left hs' hγ
  apply (div_lt_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hw)).mpr
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (sq_nonneg D₀) (sq_nonneg D₁))
  have h₀' := congrArg (fun s : ℝ ↦ D₁ ^ 2 * w ^ 2 * s) he₀
  have h₁' := congrArg (fun s : ℝ ↦ D₀ ^ 2 * q ^ 2 * s) he₁
  nlinarith only [ht, h₀', h₁']

end SPR.N7
