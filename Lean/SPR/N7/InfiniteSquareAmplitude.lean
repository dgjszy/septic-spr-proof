import SPR.N7.SinglePoleMotionChart

/-!
# Rational amplitudes at the infinite exterior endpoint

The missing quadratic width fixes the linear coefficient
of the early spectrum. Its three genuine values then lie
on one positive conic, parameterized by an open cube.
-/

namespace SPR.N7

open Polynomial Set

/-- The conic of the first two early amplitudes and the exact
lower bound on its fixed parameter. -/
theorem infiniteSquare_early_conic {t g : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hg : 0 < g) {I : ℝ[X]} (hI : I.natDegree ≤ 2)
    (h₀ : 0 < I.coeff 0) (h₂ : 0 < I.coeff 2)
    (h₁ : I.coeff 1 = (1 + 2 * g - t) * I.coeff 2) (hI₁ : I.eval 1 = 1) :
    let a := Real.sqrt (I.coeff 0)
    let B := Real.sqrt (I.eval t)
    let d := 2 + 2 * g - t
    let b := t * (1 + 2 * g) / d
    a ∈ Ioo 0 1 ∧ 0 < B ∧ t ^ 2 < b ∧ b < 1 ∧
      B ^ 2 = b + (1 - b) * a ^ 2 ∧ I.coeff 2 = (1 - a ^ 2) / d := by
  let a := Real.sqrt (I.coeff 0)
  let B := Real.sqrt (I.eval t)
  let d := 2 + 2 * g - t
  let b := t * (1 + 2 * g) / d
  have hd : 0 < d := by unfold d; linarith only [ht₁, hg]
  have hi := motionQuadratic_eval hI 1
  rw [h₁, hI₁] at hi
  norm_num at hi
  have hz : I.coeff 0 + d * I.coeff 2 = 1 := by unfold d; linear_combination -hi
  have ha0 : 0 < a := Real.sqrt_pos.mpr h₀
  have ha2 : a ^ 2 = I.coeff 0 := Real.sq_sqrt h₀.le
  have ha1 : a < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h₀.le (by linarith only [hz, mul_pos hd h₂])
  have h1' : 0 < I.coeff 1 := by
    rw [h₁]
    exact mul_pos (by linarith only [hg, ht₁]) h₂
  have hval := motionQuadratic_eval hI t
  have hIp : 0 < I.eval t := by
    rw [hval]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg h₂.le (sq_nonneg t)) (mul_nonneg h1'.le ht.le)) h₀
  have hB : 0 < B := Real.sqrt_pos.mpr hIp
  have hB2 : B ^ 2 = I.eval t := Real.sq_sqrt hIp.le
  have hb : b * d = t * (1 + 2 * g) := div_mul_cancel₀ _ hd.ne'
  have hbt : t ^ 2 < b := by
    apply (lt_div_iff₀ hd).mpr
    have h := mul_pos (mul_pos ht (sub_pos.mpr ht₁)) (by linarith only [ht₁, hg] :
      0 < 1 - t + 2 * g)
    unfold d
    nlinarith only [h]
  have hb₁ : b < 1 := by
    apply (div_lt_one hd).mpr
    have h := mul_pos (sub_pos.mpr ht₁) (by linarith only [hg] : 0 < 2 + 2 * g)
    unfold d
    nlinarith only [h]
  have hshape : B ^ 2 = b + (1 - b) * a ^ 2 := by
    rw [hB2, hval, h₁, ha2]
    have hprod : b * (1 - I.coeff 0) = (I.coeff 2) * (t * (1 + 2 * g)) := by
      linear_combination -b * hz + I.coeff 2 * hb
    linear_combination -hprod
  have htop : I.coeff 2 = (1 - a ^ 2) / d := by
    rw [ha2]
    apply (eq_div_iff hd.ne').mpr
    linear_combination hz
  exact ⟨⟨ha0, ha1⟩, hB, hbt, hb₁, hshape, htop⟩

/-- Every positive conic point with early amplitude less than
one has its exact rational coordinate in the open unit interval. -/
theorem infiniteSquare_conic_param {a B k : ℝ} (ha : a ∈ Ioo 0 1)
    (hB : 0 < B) (hk : k ∈ Ioo 0 1) (hconic : B ^ 2 = k ^ 2 + (1 - k ^ 2) * a ^ 2) :
    ∃ y ∈ Ioo (0 : ℝ) 1,
      let d := 1 + k - (1 - k) * y ^ 2
      0 < d ∧ a = 2 * k * y / d ∧
        B = k * (1 + k + (1 - k) * y ^ 2) / d := by
  let y := (1 + k) * a / (B + k)
  have hkplus : 0 < 1 + k := add_pos zero_lt_one hk.1
  have hb := add_pos hB hk.1
  have hy : 0 < y := div_pos (mul_pos hkplus ha.1) hb
  have hr : (1 + k) * a - k < B := by
    by_cases hc : 0 ≤ (1 + k) * a - k
    · apply (sq_lt_sq₀ hc hB.le).mp
      have hg := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk.1) hkplus)
        (mul_pos ha.1 (sub_pos.mpr ha.2))
      nlinarith only [hg, hconic]
    · exact (lt_of_not_ge hc).trans hB
  have hy₁ : y < 1 := (div_lt_one hb).mpr (by linarith only [hr])
  let d := 1 + k - (1 - k) * y ^ 2
  have hy₂ : y ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hy.le zero_le_one).mpr hy₁
  have hd : 0 < d := by
    have hmul := mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr hy₂)
    unfold d
    linarith only [hmul, hk.1]
  have he : y * (B + k) = (1 + k) * a := div_mul_cancel₀ _ hb.ne'
  have hsym : (B - k) * (B + k) = (1 - k) * (1 + k) * a ^ 2 := by
    linear_combination hconic
  have hbk : B - k = (1 - k) * a * y := by
    apply mul_right_cancel₀ hb.ne'
    linear_combination hsym - (1 - k) * a * he
  have haform : a * d = 2 * k * y := by
    unfold d
    linear_combination -he + y * hbk
  have hBform : B * d = k * (1 + k + (1 - k) * y ^ 2) := by
    unfold d at haform ⊢
    linear_combination d * hbk + (1 - k) * y * haform
  exact ⟨y, ⟨hy, hy₁⟩, hd, (eq_div_iff hd.ne').mpr haform, (eq_div_iff hd.ne').mpr hBform⟩

end SPR.N7
