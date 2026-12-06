import SPR.N7.DirectEndTerminalComparison
import SPR.N7.LastWordTerminalSecant

/-!
# The direct terminal comparison uses the original two early roots

Both signed pole readings use the same two lower-factor spectra.
The exact distance expansion supplies the two real expressions
required by the certified terminal polynomial.
-/

namespace SPR.N7

/-- The two early roots and exact normalized distances give the
strict late ratio and its complementary deficit. -/
theorem directEnd_early_comparison {c k H s a e f : ℝ}
    (hc : 0 < c) (hc₁ : c < 1) (hk : 0 < k) (hk₁ : k < 1) (hH : 0 < H)
    (hsa : s < a) (hef : e < f) :
    let h := 1 - c
    let x := c * k - h / (c * k)
    let y := k⁻¹ - h / k⁻¹
    let d := k⁻¹ + c * k + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
    let X := k * (k + H)
    let Dc := 1 + c * H * k
    let Dh := 1 + h * k ^ 2
    let Db := Dc * Dh
    let B := √((h + c ^ 2 * k ^ 2) * X / Db)
    let E := 1 + H * k - 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
    x < s → a < y → d < e →
    (∃ r > 0, (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x ∧
      (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y) →
    L₀ < ((1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2) * (1 - c * k ^ 2) /
      ((Dh ^ 2 * Dc) * (1 + B) ^ 2) ∧
    2 * B - X * E / (Dh * Db) < (1 - L₀) * (1 + B) ^ 2 := by
  let h := 1 - c
  let x := c * k - h / (c * k)
  let y := k⁻¹ - h / k⁻¹
  let d := k⁻¹ + c * k + H
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let U (t : ℝ) := (t - s) * (t - a) / (t - x)
  let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
  let X := k * (k + H)
  let Dc := 1 + c * H * k
  let Dh := 1 + h * k ^ 2
  let Db := Dc * Dh
  let B₀ := h + c ^ 2 * k ^ 2
  let B := √(B₀ * X / Db)
  let E := 1 + H * k - 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
  let L := (d - y) / (y - x)
  change x < s → a < y → d < e →
    (∃ r : ℝ, 0 < r ∧ (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x ∧
      (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y) →
    L₀ < ((1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2) * (1 - c * k ^ 2) /
      ((Dh ^ 2 * Dc) * (1 + B) ^ 2) ∧
    2 * B - X * E / (Dh * Db) < (1 - L₀) * (1 + B) ^ 2
  intro hxs hay hde hr
  obtain ⟨r, hr, hp₁, hp₂⟩ := hr
  have hh : 0 < h := sub_pos.mpr hc₁
  have hxy := hxs.trans (hsa.trans hay)
  have hdy : d - y = k + H := by
    unfold d y h
    rw [div_inv_eq_mul]
    ring
  have hdx : d - x = Dc / (c * k) := by
    unfold d x Dc h
    field_simp [hc.ne', hk.ne']
    ring
  have hyd : y < d := sub_pos.mp (hdy.symm ▸ add_pos hk hH)
  have hL : 0 < L := div_pos (sub_pos.mpr hyd) (sub_pos.mpr hxy)
  have hL₁ : 0 < 1 + L := add_pos zero_lt_one hL
  have hDc : 0 < Dc := by unfold Dc; positivity
  have hDh : 0 < Dh := by unfold Dh; positivity
  have hDb : 0 < Db := mul_pos hDc hDh
  have hS (t : ℝ) : 0 < S t := Real.sqrt_pos.mpr (by positivity)
  have hS₂ (t : ℝ) : S t ^ 2 = t ^ 2 + 4 * h := Real.sq_sqrt (by positivity)
  have hxS : S x = B₀ / (c * k) := by
    change √((c * k - h / (c * k)) ^ 2 + 4 * h) = _
    rw [lastWordScaled_distance hh (mul_pos hc hk)]
    unfold B₀
    field_simp [hc.ne', hk.ne']
    ring
  have hyS : S y = Dh / k := by
    change √((k⁻¹ - h / k⁻¹) ^ 2 + 4 * h) = _
    rw [lastWordScaled_distance hh (inv_pos.mpr hk), div_inv_eq_mul]
    unfold Dh
    field_simp [hk.ne']
  have hgap : L / (1 + L) = c * X / Dc := by
    have he : L / (1 + L) = (d - y) / (d - x) := by
      unfold L
      field_simp [(sub_pos.mpr hxy).ne', hL₁.ne', (sub_pos.mpr (hxy.trans hyd)).ne'] <;> ring
    rw [he, hdy, hdx]
    unfold X
    field_simp [hc.ne', hk.ne', hDc.ne'] <;> ring
  have hB : √(S x / S y * L / (1 + L)) = B := by
    congr 1
    rw [mul_div_assoc, hgap, hxS, hyS]
    unfold Db
    field_simp [hc.ne', hk.ne', hDc.ne', hDh.ne'] <;> ring
  have hAM := lastWord_early_root_distance_gt hxs hsa hay hyd hde hef (hS x) (hS y) hr hp₁ hp₂
  change (1 + L) * (1 + √(S x / S y * L / (1 + L))) ^ 2 < U d / U y at hAM
  rw [hB] at hAM
  have hX : 0 < X := by unfold X; positivity
  have hB₀ : 0 < B₀ := by unfold B₀; positivity
  have hB₂ : B ^ 2 = B₀ * X / Db := Real.sq_sqrt (div_pos (mul_pos hB₀ hX) hDb).le
  have hLen : (1 + L)⁻¹ = 1 - c * X / Dc := by
    rw [← hgap]
    field_simp [hL₁.ne']
    ring
  let Δ := (1 + c * k ^ 2 + H * k) ^ 2 + 4 * h * k ^ 2
  have hAmp : S d ^ 2 / S y ^ 2 = Δ / Dh ^ 2 := by
    rw [hS₂ d, hyS, div_pow]
    unfold Δ d
    field_simp [hk.ne', hDh.ne'] <;> ring
  have hExpand : (S d ^ 2 / S y ^ 2) / (1 + L) = 1 + B ^ 2 + X * E / (Dh * Db) := by
    rw [hAmp, div_eq_mul_inv, hLen, hB₂]
    apply mul_right_cancel₀ (mul_ne_zero hDc.ne' (pow_ne_zero _ hDh.ne'))
    calc
      Δ / Dh ^ 2 * (1 - c * X / Dc) * (Dc * Dh ^ 2) = Δ * (Dc - c * X) := by
        field_simp [hDc.ne', hDh.ne'] <;> ring
      _ = Dc * Dh ^ 2 + B₀ * X * Dh + X * E := by
        unfold Δ E X B₀ Dc Dh h
        ring
      _ = (1 + B₀ * X / Db + X * E / (Dh * Db)) * (Dc * Dh ^ 2) := by
        unfold Db
        field_simp [hDc.ne', hDh.ne'] <;> ring
  constructor
  · change L₀ < Δ * (1 - c * k ^ 2) / ((Dh ^ 2 * Dc) * (1 + B) ^ 2)
    have hBadd : 0 < 1 + B := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
    have hprod : 0 < (1 + L) * (1 + B) ^ 2 := mul_pos hL₁ (sq_pos_of_pos hBadd)
    have hA := div_lt_div_of_pos_left (div_pos (sq_pos_of_pos (hS d)) (sq_pos_of_pos (hS y)))
      hprod hAM
    change L₀ < (S d ^ 2 / S y ^ 2) / ((1 + L) * (1 + B) ^ 2) at hA
    have hL' : (1 + L)⁻¹ = (1 - c * k ^ 2) / Dc := by
      rw [hLen]
      apply (eq_div_iff hDc.ne').mpr
      have he : (c * X / Dc) * Dc = c * X := div_mul_cancel₀ _ hDc.ne'
      rw [sub_mul, one_mul, he]
      unfold Dc X
      ring
    calc
      L₀ < (S d ^ 2 / S y ^ 2) / ((1 + L) * (1 + B) ^ 2) := hA
      _ = _ := by
        rw [hAmp, ← div_div, div_eq_mul_inv (Δ / Dh ^ 2), hL']
        field_simp [hDc.ne', hDh.ne', hBadd.ne'] <;> ring
  · exact lastWordTerminal_early_numerator hL (Real.sqrt_nonneg _)
      (div_pos (sq_pos_of_pos (hS d)) (sq_pos_of_pos (hS y))) hAM rfl hExpand

/-- The two early roots and exact normalized distances provide the
actual lower bound on the deficit of the late quotient. -/
theorem directEnd_early_deficit {c k H s a e f : ℝ}
    (hc : 0 < c) (hc₁ : c < 1) (hk : 0 < k) (hk₁ : k < 1) (hH : 0 < H)
    (hsa : s < a) (hef : e < f) :
    let h := 1 - c
    let x := c * k - h / (c * k)
    let y := k⁻¹ - h / k⁻¹
    let d := k⁻¹ + c * k + H
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let U (t : ℝ) := (t - s) * (t - a) / (t - x)
    let L₀ := (S d ^ 2 / S y ^ 2) / (U d / U y)
    let X := k * (k + H)
    let Dc := 1 + c * H * k
    let Dh := 1 + h * k ^ 2
    let Db := Dc * Dh
    let B := √((h + c ^ 2 * k ^ 2) * X / Db)
    let E := 1 + H * k - 2 * k ^ 2 - c * H * k ^ 3 - c ^ 2 * k ^ 4
    x < s → a < y → d < e →
    (∃ r > 0, (s - x) * (a - x) * (f - x) = r * (d - x) * (e - x) * S x ∧
      (y - s) * (y - a) * (f - y) = r * (d - y) * (e - y) * S y) →
    2 * B - X * E / (Dh * Db) < (1 - L₀) * (1 + B) ^ 2 := by
  dsimp only
  intro hxs hay hde hread
  exact (directEnd_early_comparison hc hc₁ hk hk₁ hH hsa hef hxs hay hde hread).2

/-- The first late root and its frozen companion give the two strict
late gap inequalities, on the same normalized physical scale. -/
theorem directEnd_late_gaps {c h k H w M : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hh₁ : h ≤ 1) (hk : 0 < k) (hH : 0 < H) (hw : 0 < w)
    (hM : H ^ 2 < M) (hM₁ : M ≤ 1)
    (hwEq : w = k⁻¹ + c * k + H + M / H + h * (1 - M) / w) :
    let U := 1 + c * k ^ 2 + 2 * H * k
    let Z := H * (1 - h * H * k / U)
    let d := k⁻¹ + c * k + H
    let z := w - h / w
    k⁻¹ + c * k + 2 * H < w ∧ Z < z - d := by
  let U := 1 + c * k ^ 2 + 2 * H * k
  let Z := H * (1 - h * H * k / U)
  let d := k⁻¹ + c * k + H
  let z := w - h / w
  let N := k⁻¹ + c * k
  have hM' : H < M / H := (lt_div_iff₀ hH).mpr (by simpa [pow_two] using hM)
  have hw' : N + 2 * H < w := by
    change w = N + H + M / H + h * (1 - M) / w at hwEq
    linarith only [hwEq, hM', div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hM₁)) hw.le]
  have hU : 0 < U := by unfold U; positivity
  have hEq : U / k = N + 2 * H := by
    unfold U N
    field_simp [hk.ne'] <;> ring
  have hK : h * H / w < h * H * k / U := by
    rw [show h * H * k / U = h * H / (U / k) by field_simp [hk.ne', hU.ne']]
    exact div_lt_div_of_pos_left (mul_pos hh hH) (div_pos hU hk) (by rwa [hEq])
  have hread : z - d = M / H * (1 - h * H / w) := by
    unfold z d
    have he : h * (1 - M) / w - h / w = -(M / H * (h * H / w)) := by
      field_simp [hH.ne', hw.ne']
      ring
    linarith only [hwEq, he]
  refine ⟨hw', ?_⟩
  change Z < z - d
  rw [hread]
  unfold Z
  have hK₀ : 0 < 1 - h * H / w := by
    apply sub_pos.mpr
    apply (div_lt_one hw).mpr
    have hN : 0 < N := add_pos (inv_pos.mpr hk) (mul_pos hc hk)
    have hH' := mul_le_mul_of_nonneg_right hh₁ hH.le
    linarith only [hH', hN, hH, hw']
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hK 1) hH).trans
    (mul_lt_mul_of_pos_right hM' hK₀)

end SPR.N7
