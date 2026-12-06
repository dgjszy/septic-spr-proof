import SPR.N7.LastWordEarlyRootDistance

/-!
# The same early roots control every short late window

When the first late root lies below the sum of the first two
positive parameters, the exact squared residual distance gains
less than the strict two-early-root product. The comparison uses
the complete positive range of the two parameters.
-/

namespace SPR.N7

/-- The distance term left over after the two leading contributions
is bounded above by the same early square root. -/
theorem lastWord_short_late_excess {a k l : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hk : 0 < k) (hl : 0 < l)
    (hL : l ≤ a / (1 - a)) :
    let r := (a + k / a) / (1 + k)
    (a + k) * (1 - a ^ 2 - 2 * a - 2 * k) / (a * (1 + k) ^ 2) ≤
      √(r * (1 + 1 / l)) := by
  let r := (a + k / a) / (1 + k)
  let Z := (a + k) / (a * (1 + k))
  have hr : 0 < r := by unfold r; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hL' := (le_div_iff₀ (sub_pos.mpr ha₁)).mp hL
  have hInv : a⁻¹ ≤ 1 + 1 / l := by
    field_simp [ha.ne', hl.ne']
    nlinarith only [hL']
  have hSq : Z ^ 2 ≤ r * a⁻¹ := by
    unfold Z r
    field_simp [ha.ne', (add_pos zero_lt_one hk).ne']
    nlinarith only [mul_nonneg hk.le (sq_nonneg (a - 1))]
  have hZ' : Z ≤ √(r * (1 + 1 / l)) := by
    apply (sq_le_sq₀ hZ.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hSq.trans (mul_le_mul_of_nonneg_left hInv hr.le)
  change _ ≤ √(r * (1 + 1 / l))
  apply le_trans _ hZ'
  unfold Z
  have hcoef : 1 - a ^ 2 - 2 * a - 2 * k ≤ 1 + k := by
    linarith only [ha, hk, sq_nonneg a]
  have hpos : 0 < a * (1 + k) ^ 2 := by positivity
  apply (div_le_iff₀ hpos).mpr
  have he : ((a + k) / (a * (1 + k))) * (a * (1 + k) ^ 2) = (a + k) * (1 + k) := by
    field_simp [ha.ne', (add_pos zero_lt_one hk).ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left hcoef (add_pos ha hk).le

/-- An upper bound on the exact squared late distance and the same
strict early product force the late height ratio below one. -/
theorem lastWord_short_late_ratio {l r b T U R : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hb₂ : b ^ 2 = r * l / (1 + l)) (hT₂ : T ^ 2 = r * (1 + 1 / l))
    (hU : (1 + l) * (1 + b) ^ 2 < U)
    (hR : R ≤ 1 + l * (1 + r + T)) :
    R < U := by
  have hT₀ : 0 < T := by
    by_contra! hle
    have he := le_antisymm hle hT
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hT₂
    have h : 0 < r * (1 + 1 / l) := by positivity
    exact h.ne' hT₂.symm
  have he : (1 + l) * b = l * T := by
    apply (sq_eq_sq₀ (mul_nonneg (by positivity) hb) (mul_pos hl hT₀).le).mp
    rw [mul_pow, mul_pow, hb₂, hT₂]
    field_simp [hl.ne', (add_pos zero_lt_one hl).ne']
    ring
  have hb₃ : (1 + l) * b ^ 2 = r * l := by
    rw [hb₂, mul_div_cancel₀ _ (add_pos zero_lt_one hl).ne']
  have h := mul_pos hl hT₀
  exact (hR.trans_lt (by nlinarith only [he, hb₃, h])).trans hU

end SPR.N7
