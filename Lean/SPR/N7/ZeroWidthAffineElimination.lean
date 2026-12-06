import Mathlib.Tactic

/-!
# Eliminating the remaining exterior variable on the zero-width face

The common reciprocal contact sum has one upper endpoint.
The second affine price has negative slope there, since any
nonnegative-slope alternative has negative endpoint value.
The first price then gives the determinant and half-distance
necessary inequalities on the three genuine prices.
-/

namespace SPR.N7

/-- The two affine budgets imply the determinant and the
remaining half-distance test after eliminating the reciprocal sum. -/
theorem zeroWidth_eliminate_affine
    {a k j m P z η W S : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) (hP : P < 1)
    (hz : 0 < z) (hz₂ : z < 1 / 2) (hη : 1 < η)
    (hW : W / η = (k + m + z) / (1 - z))
    (hS : S < W / η)
    (hhalf : 2 * S ^ 2 + (9 * η - 1) * S - 1 - 9 * W ≤ 0)
    (hD₂ : 0 ≤ (k + (1 + m) + (1 - P) * η) * S + (j - k * (k + (1 + m)) - (1 - P) * W))
    (hD₃ : 0 ≤ (j - (1 + m) * (1 + a * k) * η) * S +
      (-(2 * k + (1 + m)) * j + (1 + m) * (1 + a * k) * W) -
        m * ((k + (1 + m) + (1 - P) * η) * S + (j - k * (k + (1 + m)) - (1 - P) * W))) :
    let n := 1 + m
    let M₂ := k + n + (1 - P) * η
    let C₂ := j - k * (k + n) - (1 - P) * W
    let M₃ := j - n * (1 + a * k) * η
    let C₃ := -(2 * k + n) * j + n * (1 + a * k) * W
    let S₀ := -C₂ / M₂
    0 ≤ M₂ * C₃ - M₃ * C₂ ∧
      (0 ≤ C₂ ∨ 2 * S₀ ^ 2 + (9 * η - 1) * S₀ - 1 - 9 * W ≤ 0) := by
  let n := 1 + m
  let M₂ := k + n + (1 - P) * η
  let C₂ := j - k * (k + n) - (1 - P) * W
  let M₃ := j - n * (1 + a * k) * η
  let C₃ := -(2 * k + n) * j + n * (1 + a * k) * W
  let S₀ := -C₂ / M₂
  let g := M₃ - m * M₂
  let h := C₃ - m * C₂
  let U := W / η
  let δ := U - k
  have hn : 0 < n := add_pos zero_lt_one hm
  have hη₀ : 0 < η := zero_lt_one.trans hη
  have hz₀ : 0 < 1 - z := sub_pos.mpr (hz₂.trans (by norm_num))
  have hδeq : δ = (m + z * (1 + k)) / (1 - z) := by
    unfold δ U
    rw [hW]
    field_simp [hz₀.ne']
    ring
  have hδ : 0 < δ := by
    rw [hδeq]
    exact div_pos (add_pos hm (mul_pos hz (add_pos zero_lt_one hk))) hz₀
  have hfactor : k + 2 * n - 1 - δ = (1 - 2 * z) * (k + n) / (1 - z) := by
    rw [hδeq]
    unfold n
    field_simp [hz₀.ne']
    ring
  have hfac : 0 < k + 2 * n - 1 - δ := by
    rw [hfactor]
    exact div_pos (mul_pos (by linarith only [hz₂]) (add_pos hk hn)) hz₀
  have hM : 0 < M₂ := add_pos (add_pos hk hn)
    (mul_pos (sub_pos.mpr hP) hη₀)
  change 0 ≤ M₂ * S + C₂ at hD₂
  have hdom : 0 ≤ g * S + h := by
    change 0 ≤ (M₃ * S + C₃) - m * (M₂ * S + C₂) at hD₃
    unfold g h
    nlinarith only [hD₃]
  have hEq : η * U = W := mul_div_cancel₀ _ hη₀.ne'
  have hTop : g * U + h = -(k + 2 * n - 1 - δ) * j - m * (k + n) * δ := by
    unfold g h M₂ M₃ C₂ C₃ δ
    rw [show m = n - 1 by unfold n; ring]
    linear_combination -((1 - P) * (n - 1) + n * (1 + a * k)) * hEq
  have hg : g < 0 := by
    by_contra! hg₀
    have hj : 0 < j := by
      change 0 ≤ j - n * (1 + a * k) * η - m * M₂ at hg₀
      have hp := mul_pos (mul_pos hn (add_pos zero_lt_one (mul_pos ha hk))) hη₀
      nlinarith only [hg₀, hp, mul_pos hm hM]
    have ht : g * U + h < 0 := by
      rw [hTop]
      have hleft := mul_neg_of_neg_of_pos (neg_neg_of_pos hfac) hj
      exact (sub_le_self _ (mul_nonneg (mul_pos hm (add_pos hk hn)).le hδ.le)).trans_lt hleft
    have hmono := mul_le_mul_of_nonneg_left hS.le hg₀
    linarith only [hdom, ht, hmono]
  have hS₀ : S₀ ≤ S := by
    apply (div_le_iff₀ hM).mpr
    linarith only [hD₂]
  have hbound : 0 ≤ g * S₀ + h :=
    hdom.trans (add_le_add (mul_le_mul_of_nonpos_left hS₀ hg.le) le_rfl)
  have hdelta : 0 ≤ M₂ * C₃ - M₃ * C₂ := by
    have hb := mul_nonneg hM.le hbound
    have hs : M₂ * S₀ = -C₂ := mul_div_cancel₀ _ hM.ne'
    have he : M₂ * (g * S₀ + h) = M₂ * C₃ - M₃ * C₂ := by
      calc
        _ = g * (M₂ * S₀) + M₂ * h := by ring
        _ = _ := by rw [hs]; unfold g h; ring
    rwa [he] at hb
  refine ⟨hdelta, ?_⟩
  by_cases hC : 0 ≤ C₂
  · exact Or.inl hC
  right
  have hs : 0 < S₀ := div_pos (neg_pos.mpr (lt_of_not_ge hC)) hM
  have hpos : 0 ≤ 2 * (S + S₀) + 9 * η - 1 := by
    linarith only [hη, hs, hS₀]
  nlinarith only [hhalf, mul_nonneg (sub_nonneg.mpr hS₀) hpos]

end SPR.N7
