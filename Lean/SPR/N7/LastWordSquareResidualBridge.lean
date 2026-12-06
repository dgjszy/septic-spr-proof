import SPR.N7.LastWordRealResidualExclusion
import SPR.N7.LastWordStrictResidualShape

/-!
# A degenerate discriminant triggers the exact real-root exclusion

The residual top coefficient and the true ordinary width
fix the common normalization. The two actual price signs
are preserved by the same positive multiplier.
-/

namespace SPR.N7

open Polynomial

/-- A degree-at-most-two residual with zero discriminant is
the actual leading coefficient times the square at its vertex. -/
theorem lastWord_residual_square {H : ℝ[X]} (hH : H.natDegree ≤ 2)
    (hc : 0 < H.coeff 2) (hdisc : H.coeff 1 ^ 2 = 4 * H.coeff 0 * H.coeff 2) :
    let r := -H.coeff 1 / (2 * H.coeff 2)
    H = C (H.coeff 2) * (X - C r) ^ 2 := by
  let r := -H.coeff 1 / (2 * H.coeff 2)
  apply Polynomial.funext
  intro t
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X]
  rw [motionQuadratic_eval hH]
  field_simp [hc.ne']
  linear_combination -hdisc

/-- On either actual ordinary width face the residual discriminant
is strict when the two lower-source divided differences are strict. -/
theorem lastWord_residual_discriminant_strict {p q w a b c d e γ σ : ℝ} {W H : ℝ[X]}
    (hp : 0 < p) (hpa : p < a) (hab : a < b) (hbq : b < q) (hqc : q < c)
    (hcd : c < d) (hdw : d < w) (hwe : w < e)
    (hγ : 0 < γ) (hσ : 0 < σ) (hW : ∀ t > 0, 0 < W.eval t)
    (hWn : ∀ i, 0 ≤ W.coeff i) (hzero : W.coeff 0 = 0 ∨ W.coeff 2 = 0)
    (hH : H.natDegree ≤ 2) (hH₂ : H.coeff 2 = γ + σ * W.coeff 3)
    (hlin : H.coeff 1 < 0) (hdisc : H.coeff 1 ^ 2 ≤ 4 * H.coeff 0 * H.coeff 2)
    (hHp : 0 < H.eval p) (hHq : 0 < H.eval q) (hHw : 0 < H.eval w)
    (hS : C γ * ((X - C a) * (X - C b) * (X - C e)) ^ 2 -
      ((X - C c) * (X - C d)) ^ 2 * H = C σ * sourceTriple p q w * W)
    (hfirst : 0 < lastWordDD p q w (fun t ↦ (t - a) * Real.sqrt (H.eval t / γ) / t))
    (hsecond : 0 < lastWordDD p q w (fun t ↦ (e - t) * Real.sqrt (H.eval t / γ) / t)) :
    H.coeff 1 ^ 2 < 4 * H.coeff 0 * H.coeff 2 := by
  apply hdisc.lt_of_ne
  intro he
  let r := -H.coeff 1 / (2 * H.coeff 2)
  let k := Real.sqrt (H.coeff 2 / γ)
  let V := C (σ / γ) * W
  have hc : 0 < H.coeff 2 := by
    rw [hH₂]
    exact add_pos_of_pos_of_nonneg hγ (mul_nonneg hσ.le (hWn 3))
  have hr : 0 < r := div_pos (neg_pos.mpr hlin) (mul_pos (by norm_num) hc)
  have hk₂ : k ^ 2 = H.coeff 2 / γ := Real.sq_sqrt (div_pos hc hγ).le
  have hk : 1 ≤ k := by
    apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [one_pow, hk₂]
    apply (one_le_div hγ).mpr
    rw [hH₂]
    exact le_add_of_nonneg_right (mul_nonneg hσ.le (hWn 3))
  have hHform : H = C (H.coeff 2) * (X - C r) ^ 2 :=
    lastWord_residual_square hH hc he
  have hrne (t : ℝ) (ht : 0 < H.eval t) : r ≠ t := by
    intro h
    rw [hHform, h] at ht
    simp at ht
  have hV (t : ℝ) (ht : 0 < t) : 0 < V.eval t := by
    unfold V
    rw [eval_mul, eval_C]
    exact mul_pos (div_pos hσ hγ) (hW t ht)
  have hVn (i : ℕ) : 0 ≤ V.coeff i := by
    unfold V
    rw [coeff_C_mul]
    exact mul_nonneg (div_nonneg hσ.le hγ.le) (hWn i)
  have hVzero : V.coeff 0 = 0 ∨ V.coeff 2 = 0 := by
    unfold V
    rcases hzero with h | h
    · left; rw [coeff_C_mul, h, mul_zero]
    · right; rw [coeff_C_mul, h, mul_zero]
  have hkγ : γ * k ^ 2 = H.coeff 2 := by rw [hk₂, mul_div_cancel₀ _ hγ.ne']
  have hscale : γ * (σ / γ) = σ := mul_div_cancel₀ _ hγ.ne'
  have hnorm : ((X - C a) * (X - C b) * (X - C e)) ^ 2 -
      (C k * ((X - C c) * (X - C d) * (X - C r))) ^ 2 =
        sourceTriple p q w * V := by
    apply mul_left_cancel₀ (show C γ ≠ (0 : ℝ[X]) by simpa using hγ.ne')
    rw [hHform] at hS
    have he₁ : C γ * C k ^ 2 = C (H.coeff 2) := by rw [← map_pow, ← map_mul, hkγ]
    have he₂ : C γ * C (σ / γ) = C σ := by rw [← map_mul, hscale]
    unfold V
    rw [mul_sub]
    calc
      _ = C γ * ((X - C a) * (X - C b) * (X - C e)) ^ 2 -
          (C γ * C k ^ 2) * (((X - C c) * (X - C d)) ^ 2 * (X - C r) ^ 2) := by ring
      _ = C σ * sourceTriple p q w * W := by rw [he₁]; linear_combination hS
      _ = _ := by rw [← he₂]; ring
  have hphi (t : ℝ) : Real.sqrt (H.eval t / γ) = k * |t - r| := by
    rw [hHform, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, mul_comm, mul_div_assoc,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_comm _ _
  have hdd (F : ℝ → ℝ) :
      lastWordDD p q w (fun t ↦ F t * Real.sqrt (H.eval t / γ) / t) =
        k * lastWordDD p q w (fun t ↦ F t * |t - r| / t) := by
    simp only [lastWordDD, hphi]
    ring
  rw [hdd] at hfirst hsecond
  exact lastWord_real_residual_excluded hp hpa hab hbq hqc hcd hdw hwe hr
    (hrne p hHp) (hrne q hHq) (hrne w hHw) hk hV hVn hVzero hnorm
    (pos_of_mul_pos_right hfirst (zero_lt_one.trans_le hk).le)
    (pos_of_mul_pos_right hsecond (zero_lt_one.trans_le hk).le)

end SPR.N7
