import SPR.N7.LastWordShortLateDistance
import SPR.N7.LastWordTerminalEarlyBound

/-!
# The actual short-window distance leaves a quantitative deficit

The true early product pays a strict amount above the exact late
squared distance. The coefficient in the bound comes from the same
two hyperbolic parameters and works throughout the short window.
-/

namespace SPR.N7

/-- The excess coefficient from both short distance factors. -/
noncomputable def lastWordShortGamma (a k : ℝ) : ℝ :=
  (a + k) * (1 - a ^ 2 - 2 * a - 2 * k) / (√(a ^ 2 + k) * (1 + k) * √(1 + k))

/-- The dimensional distance excess reads exactly this coefficient. -/
theorem lastWord_short_excess_exact {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    let r := (a + k / a) / (1 + k)
    (a + k) * (1 - a ^ 2 - 2 * a - 2 * k) / (a * (1 + k) ^ 2) =
      lastWordShortGamma a k * √(r / a) := by
  let r := (a + k / a) / (1 + k)
  let p := √(a ^ 2 + k)
  let q := √(1 + k)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hp₂ : p ^ 2 = a ^ 2 + k := Real.sq_sqrt (by positivity)
  have hq₂ : q ^ 2 = 1 + k := Real.sq_sqrt (by positivity)
  have hr : √(r / a) = p / (a * q) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hp (mul_pos ha hq)).le).mp
    have hr : 0 < r := by unfold r; positivity
    rw [Real.sq_sqrt (div_nonneg hr.le ha.le), div_pow, mul_pow, hp₂, hq₂]
    unfold r
    field_simp [ha.ne', (show 0 < 1 + k by positivity).ne']
  change _ = lastWordShortGamma a k * √(r / a)
  rw [hr]
  unfold lastWordShortGamma
  change _ = ((a + k) * (1 - a ^ 2 - 2 * a - 2 * k) / (p * (1 + k) * q)) * (p / (a * q))
  let C := (a + k) * (1 - a ^ 2 - 2 * a - 2 * k)
  change C / (a * (1 + k) ^ 2) = (C / (p * (1 + k) * q)) * (p / (a * q))
  have he : (C / (p * (1 + k) * q)) * (p / (a * q)) = C / (a * (1 + k) * q ^ 2) := by
    field_simp [ha.ne', hp.ne', hq.ne', (show 0 < 1 + k by positivity).ne'] <;> ring
  rw [he, hq₂, pow_two, mul_assoc]


/-- The geometric excess is below one and below its sharper bound
from only the middle-pole parameter. -/
theorem lastWord_short_gamma_bounds {a k : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hk : 0 < k) :
    max 0 (lastWordShortGamma a k) ≤ 1 ∧
    max 0 (lastWordShortGamma a k) ≤ 1 / (8 * √k * (1 + k) * √(1 + k)) := by
  let l := a / (1 - a)
  let r := (a + k / a) / (1 + k)
  let p := √(a ^ 2 + k)
  let q := √(1 + k)
  have hl : 0 < l := div_pos ha (sub_pos.mpr ha₁)
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hkR : 0 < √k := Real.sqrt_pos.mpr hk
  have hkP : √k ≤ p := Real.sqrt_le_sqrt (by linarith only [sq_nonneg a])
  have hL : 1 + 1 / l = 1 / a := by
    unfold l
    field_simp [ha.ne', (sub_pos.mpr ha₁).ne']
    ring
  have hBound := lastWord_short_late_excess ha ha₁ hk hl (le_refl l)
  dsimp only at hBound
  rw [lastWord_short_excess_exact ha hk, show 1 + 1 / l = 1 / a from hL, ← div_eq_mul_one_div] at hBound
  have hB₁ : lastWordShortGamma a k ≤ 1 := by
    have h := Real.sqrt_pos.mpr (div_pos hr ha)
    apply le_of_mul_le_mul_right _ h
    simpa only [one_mul, r] using hBound
  have hB₂ : lastWordShortGamma a k ≤ 1 / (8 * √k * (1 + k) * q) := by
    have hN : (a + k) * (1 - a ^ 2 - 2 * a - 2 * k) ≤ 1 / 8 := by
      nlinarith only [mul_nonneg (add_pos ha hk).le (sq_nonneg a), sq_nonneg (a + k - 1 / 4)]
    change (a + k) * (1 - a ^ 2 - 2 * a - 2 * k) / (p * (1 + k) * q) ≤ _
    have hDen : √k * (1 + k) * q ≤ p * (1 + k) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkP (by positivity)) hq.le
    calc
      _ ≤ (1 / 8) / (p * (1 + k) * q) := div_le_div_of_nonneg_right hN (by positivity)
      _ ≤ (1 / 8) / (√k * (1 + k) * q) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDen
      _ = _ := by rw [div_div]; congr 1; ring
  exact ⟨max_le zero_le_one hB₁, max_le (by positivity) hB₂⟩

/-- A bound on the exact short distance with its full coefficient
is strictly paid by the same two actual early roots. -/
theorem lastWord_short_deficit {l r b T U R G : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hb : 0 ≤ b) (hT : 0 ≤ T) (hR₀ : 0 < R)
    (hb₂ : b ^ 2 = r * l / (1 + l)) (hT₂ : T ^ 2 = r * (1 + 1 / l))
    (hU : (1 + l) * (1 + b) ^ 2 < U)
    (hR : R ≤ 1 + l * (1 + r + G * T)) :
    (2 - G) * b / (1 + b) ^ 2 < 1 - R / U := by
  have hL := add_pos zero_lt_one hl
  have he : (1 + l) * b = l * T := by
    apply (sq_eq_sq₀ (mul_nonneg hL.le hb) (mul_nonneg hl.le hT)).mp
    rw [mul_pow, mul_pow, hb₂, hT₂]
    field_simp [hl.ne', hL.ne']
    ring
  have hb₃ : (1 + l) * b ^ 2 = r * l := by
    rw [hb₂, mul_div_cancel₀ _ hL.ne']
  have hB := sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hb)
  have hUt := (mul_pos hL hB).trans hU
  have hRt : R / (1 + l) ≤ 1 + b ^ 2 + G * b := by
    apply (div_le_iff₀ hL).mpr
    have h := congrArg (fun x ↦ G * x) he
    nlinarith only [hR, h, hb₃]
  have hComp : R / U * (1 + b) ^ 2 < R / (1 + l) := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff₀ hUt hL).mpr
    have h := mul_lt_mul_of_pos_left hU hR₀
    linarith only [h, show R * (1 + b) ^ 2 * (1 + l) = R * ((1 + l) * (1 + b) ^ 2) by ring]
  apply (div_lt_iff₀ hB).mpr
  nlinarith only [hComp.trans_le hRt]

end SPR.N7
