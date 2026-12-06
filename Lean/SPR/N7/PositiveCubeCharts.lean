import Mathlib.Tactic
import Mathlib.Order.Interval.Set.Basic

/-!
# The closed local cube charts for the two real-square certificates

The zero-width prices use seven triangles or rectangular cells.
The infinite exterior chart divides through by the largest
positive original amplitude. All interfaces retain edges and seams.
-/

namespace SPR.N7

open Set

/-- One of the seven small square charts for the first two prices. -/
inductive ZeroPriceChart
  | lowerLeftFirst | lowerLeftSecond | upperLeft
  | lowerRightFirst | lowerRightSecond | upperRightFirst | upperRightSecond

/-- The first amplitude coordinate on each chart. -/
noncomputable def ZeroPriceChart.first : ZeroPriceChart → ℝ → ℝ → ℝ
  | .lowerLeftFirst, i, _ => i / 2
  | .lowerLeftSecond, i, j => i * j / 2
  | .upperLeft, i, _ => i / 2
  | .lowerRightFirst, i, _ => (2 - i) / 2
  | .lowerRightSecond, i, j => (2 - i * j) / 2
  | .upperRightFirst, i, _ => (2 - i) / 2
  | .upperRightSecond, i, j => (2 - i * j) / 2

/-- The second amplitude coordinate on each chart. -/
noncomputable def ZeroPriceChart.second : ZeroPriceChart → ℝ → ℝ → ℝ
  | .lowerLeftFirst, i, j => i * j / 2
  | .lowerLeftSecond, i, _ => i / 2
  | .upperLeft, _, j => (1 + j) / 2
  | .lowerRightFirst, i, j => (1 - i * j) / 2
  | .lowerRightSecond, i, _ => (1 - i) / 2
  | .upperRightFirst, i, j => (1 + i * j) / 2
  | .upperRightSecond, i, _ => (1 + i) / 2

private theorem triangleCoverage {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (h : 0 < u ∨ 0 < v) :
    ∃ i ∈ Ioc (0 : ℝ) 1, ∃ j ∈ Icc (0 : ℝ) 1,
      (u = i ∧ v = i * j) ∨ (u = i * j ∧ v = i) := by
  rcases le_total v u with hvu | huv
  · have hx : 0 < u := h.elim id (fun hp ↦ hp.trans_le hvu)
    exact ⟨u, ⟨hx, hu.2⟩, v / u,
      ⟨div_nonneg hv.1 hx.le, (div_le_one hx).mpr hvu⟩,
      Or.inl ⟨rfl, (mul_div_cancel₀ _ hx.ne').symm⟩⟩
  · have hy : 0 < v := h.elim (fun hp ↦ hp.trans_le huv) id
    exact ⟨v, ⟨hy, hv.2⟩, u / v,
      ⟨div_nonneg hu.1 hy.le, (div_le_one hy).mpr huv⟩,
      Or.inr ⟨(mul_div_cancel₀ _ hy.ne').symm, rfl⟩⟩

/-- The seven zero-width charts cover both interior combinations
and their common seams, with the factored coordinate always positive. -/
theorem zeroWidth_chart_cover {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    ∃ (chart : ZeroPriceChart) (i j : ℝ), i ∈ Ioc 0 1 ∧ j ∈ Icc 0 1 ∧
      x = chart.first i j ∧ y = chart.second i j := by
  by_cases hX : x ≤ 1 / 2
  · have hV : 2 * x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hx.1], by linarith only [hX]⟩
    by_cases hY : y ≤ 1 / 2
    · have hW : 2 * y ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hy.1], by linarith only [hY]⟩
      obtain ⟨i, hi, j, hj, hr | hr⟩ :=
        triangleCoverage hV hW (Or.inl (by linarith only [hx.1]))
      · exact ⟨.lowerLeftFirst, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩
      · exact ⟨.lowerLeftSecond, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩
    · refine ⟨.upperLeft, 2 * x, 2 * y - 1, ⟨by linarith only [hx.1], hV.2⟩, ?_, ?_, ?_⟩
      · exact ⟨by linarith only [lt_of_not_ge hY], by linarith only [hy.2]⟩
      · dsimp [ZeroPriceChart.first]
        ring
      · dsimp [ZeroPriceChart.second]
        ring
  · have hV : 2 - 2 * x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hx.2], by linarith only [lt_of_not_ge hX]⟩
    by_cases hY : y ≤ 1 / 2
    · have hW : 1 - 2 * y ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hY], by linarith only [hy.1]⟩
      obtain ⟨i, hi, j, hj, hr | hr⟩ :=
        triangleCoverage hV hW (Or.inl (by linarith only [hx.2]))
      · exact ⟨.lowerRightFirst, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩
      · exact ⟨.lowerRightSecond, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩
    · have hW : 2 * y - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [lt_of_not_ge hY], by linarith only [hy.2]⟩
      obtain ⟨i, hi, j, hj, hr | hr⟩ :=
        triangleCoverage hV hW (Or.inl (by linarith only [hx.2]))
      · exact ⟨.upperRightFirst, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩
      · exact ⟨.upperRightSecond, i, j, hi, hj,
          by dsimp [ZeroPriceChart.first]; linarith only [hr.1],
          by dsimp [ZeroPriceChart.second]; linarith only [hr.2]⟩

/-- Among three positive original amplitudes at least one can
be used as the common radius, leaving two closed unit ratios. -/
theorem positive_cube_maxCharts {x y z : ℝ} (hx : x ∈ Ioo 0 1)
    (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    ∃ r s t : ℝ, r ∈ Ioo 0 1 ∧ s ∈ Ioc 0 1 ∧ t ∈ Ioc 0 1 ∧
      ((x, y, z) = (r, r * s, r * t) ∨ (x, y, z) = (r * s, r, r * t) ∨
        (x, y, z) = (r * s, r * t, r)) := by
  have ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a / b ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ha (ha.trans_le hab), (div_le_one (ha.trans_le hab)).mpr hab⟩
  rcases le_total x y with hxy | hyx
  · rcases le_total z y with hzy | hyz
    · exact ⟨y, x / y, z / y, hy, ratio hx.1 hxy, ratio hz.1 hzy,
        Or.inr (Or.inl (by rw [mul_div_cancel₀ _ hy.1.ne', mul_div_cancel₀ _ hy.1.ne']))⟩
    · exact ⟨z, x / z, y / z, hz, ratio hx.1 (hxy.trans hyz), ratio hy.1 hyz,
        Or.inr (Or.inr (by rw [mul_div_cancel₀ _ hz.1.ne', mul_div_cancel₀ _ hz.1.ne']))⟩
  · rcases le_total z x with hzx | hxz
    · exact ⟨x, y / x, z / x, hx, ratio hy.1 hyx, ratio hz.1 hzx,
        Or.inl (by rw [mul_div_cancel₀ _ hx.1.ne', mul_div_cancel₀ _ hx.1.ne'])⟩
    · exact ⟨z, x / z, y / z, hz, ratio hx.1 hxz, ratio hy.1 (hyx.trans hxz),
        Or.inr (Or.inr (by rw [mul_div_cancel₀ _ hz.1.ne', mul_div_cancel₀ _ hz.1.ne']))⟩

end SPR.N7
