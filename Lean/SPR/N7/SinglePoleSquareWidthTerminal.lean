import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# The closed width boundary of a moving real square

As the normalized early real root increases, both odd ordinary
coefficients increase strictly and both even ordinary
coefficients decrease strictly. Keeping the two even
coefficients nonnegative therefore reaches a zero even face.
-/

namespace SPR.N7

open Set

/-- The positive-parenthesis expression of one ordinary coefficient
on the single-pole real-square path. -/
noncomputable def squareWidthReading (d₀ d₁ d₂ x : ℝ) : ℝ :=
  d₀ * x ^ 2 - d₁ * (1 - x) ^ 2 + d₂

/-- Each parenthesis is strictly increasing on the closed unit
interval as long as its two varying weights are positive. -/
theorem squareWidthReading_strictMono {d₀ d₁ d₂ : ℝ}
    (h₀ : 0 < d₀) (h₁ : 0 < d₁) :
    StrictMonoOn (squareWidthReading d₀ d₁ d₂) (Icc 0 1) := by
  intro x hx y hy hxy
  have hfirst := (sq_lt_sq₀ hx.1 hy.1).mpr hxy
  have hsecond := (sq_lt_sq₀ (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hx.2)).mpr
    (sub_lt_sub_left hxy 1)
  unfold squareWidthReading
  linarith only [mul_lt_mul_of_pos_left hfirst h₀, mul_lt_mul_of_pos_left hsecond h₁]

/-- Two decreasing ordinary coefficients reach a zero face while
the two increasing coefficients retain their original lower bounds. -/
theorem singlePole_square_width_terminal {x₀ : ℝ} {d₀ d₁ d₂ : Fin 4 → ℝ}
    (hx₀ : x₀ ∈ Ioo 0 1)
    (h₀ : ∀ i, 0 < d₀ i) (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i)
    (hstart₀ : squareWidthReading (d₀ 0) (d₁ 0) (d₂ 0) x₀ ≤ 0)
    (hstart₂ : squareWidthReading (d₀ 2) (d₁ 2) (d₂ 2) x₀ ≤ 0) :
    let J (i : Fin 4) := squareWidthReading (d₀ i) (d₁ i) (d₂ i)
    ∃ x ∈ Icc x₀ 1, x < 1 ∧ J 0 x ≤ 0 ∧ J 2 x ≤ 0 ∧
      (J 0 x = 0 ∨ J 2 x = 0) ∧ (∀ i, J i x₀ ≤ J i x) := by
  let J (i : Fin 4) := squareWidthReading (d₀ i) (d₁ i) (d₂ i)
  let F := Icc x₀ 1 ∩ {x | J 0 x ≤ 0} ∩ {x | J 2 x ≤ 0}
  have hC (i : Fin 4) : Continuous (J i) := by
    unfold J squareWidthReading
    fun_prop
  have hF : IsCompact F := (isCompact_Icc.inter_right (isClosed_le (hC 0) continuous_const)).inter_right
    (isClosed_le (hC 2) continuous_const)
  have hxF : x₀ ∈ F := ⟨⟨⟨le_rfl, hx₀.2.le⟩, hstart₀⟩, hstart₂⟩
  obtain ⟨x, hx, hp⟩ := hF.exists_isMaxOn ⟨x₀, hxF⟩ continuous_id.continuousOn
  have hx₁ : x < 1 := by
    refine lt_of_le_of_ne hx.1.1.2 ?_
    intro he
    have h : J 0 1 ≤ 0 := he ▸ hx.1.2
    change squareWidthReading (d₀ 0) (d₁ 0) (d₂ 0) 1 ≤ 0 at h
    unfold squareWidthReading at h
    norm_num at h
    exact (add_pos (h₀ 0) (h₂ 0)).not_ge h
  have hface : J 0 x = 0 ∨ J 2 x = 0 := by
    by_contra! h
    let O := {y : ℝ | J 0 y < 0} ∩ {y | J 2 y < 0}
    have hO : IsOpen O := (isOpen_lt (hC 0) continuous_const).inter
      (isOpen_lt (hC 2) continuous_const)
    have hxO : x ∈ O := ⟨lt_of_le_of_ne hx.1.2 h.1, lt_of_le_of_ne hx.2 h.2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
    let δ := min (ε / 2) ((1 - x) / 2)
    let y := x + δ
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hyx : x < y := lt_add_of_pos_right _ hδ
    have hy₁ : y ≤ 1 := by
      have he : δ ≤ (1 - x) / 2 := min_le_right _ _
      unfold y
      linarith only [he, hx₁]
    have hdy : dist y x = δ := by
      rw [Real.dist_eq, show y - x = δ by unfold y; ring, abs_of_pos hδ]
    have hyO := hball (show y ∈ Metric.ball x ε by
      rw [Metric.mem_ball, hdy]
      exact (min_le_left _ _).trans_lt (by linarith only [hε]))
    have hy₀ : J 0 y < 0 := hyO.1
    have hy₂ : J 2 y < 0 := hyO.2
    have hyF : y ∈ F := ⟨⟨⟨(hp hxF).trans hyx.le, hy₁⟩, hy₀.le⟩, hy₂.le⟩
    exact hyx.not_ge (hp hyF)
  refine ⟨x, hx.1.1, hx₁, hx.1.2, hx.2, hface, ?_⟩
  intro i
  have hmono := (squareWidthReading_strictMono (d₂ := d₂ i) (h₀ i) (h₁ i)).monotoneOn
  exact hmono ⟨hx₀.1.le, hx₀.2.le⟩ ⟨hx₀.1.le.trans hx.1.1.1, hx₁.le⟩ hx.1.1.1

end SPR.N7
