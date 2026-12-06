import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# The endpoint of the nonnegative-quadratic region

Along a continuous coefficient path, an open neighborhood of each
positive definite quadratic stays globally nonnegative. A monotone
price therefore reaches a strict terminal reading at either an
interval endpoint or a quadratic with zero or degenerate discriminant.
-/

namespace SPR.N7

open Set

private theorem quadratic_of_strict_discriminant {a b c t : ℝ}
    (ha : 0 < a) (h : b ^ 2 < 4 * a * c) : 0 < a * t ^ 2 + b * t + c := by
  apply pos_of_mul_pos_right (a := 4 * a) _ (by positivity)
  nlinarith only [sq_nonneg (2 * a * t + b), h]

/-- A continuous path of real quadratics carrying a monotone price
has a terminal nonnegative quadratic with the same strict charge.
The terminal point is an interval endpoint or fails strict positive
definiteness. -/
theorem singlePole_terminal_of_monotone_price {x y u₀ : ℝ} {a b c price : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hprice : MonotoneOn price (Icc x y) ∨ AntitoneOn price (Icc x y))
    (hu₀ : u₀ ∈ Icc x y) (hQ₀ : ∀ t, 0 ≤ a u₀ * t ^ 2 + b u₀ * t + c u₀)
    (hpaid : price u₀ < 0) :
    ∃ u ∈ Icc x y, (∀ t, 0 ≤ a u * t ^ 2 + b u * t + c u) ∧
      price u < 0 ∧ (u = x ∨ u = y ∨ ¬ (0 < a u ∧ b u ^ 2 < 4 * a u * c u)) := by
  let Q (u t : ℝ) := a u * t ^ 2 + b u * t + c u
  let F := {u : ℝ | ∀ t, 0 ≤ Q u t}
  let O := {u : ℝ | 0 < a u ∧ b u ^ 2 < 4 * a u * c u}
  let S := Icc x y ∩ F
  have hF : IsClosed F := by
    have he : F = ⋂ t : ℝ, {u | 0 ≤ Q u t} := by ext u; simp [F]
    rw [he]
    apply isClosed_iInter
    intro t
    exact isClosed_le continuous_const (((ha.mul continuous_const).add
      (hb.mul continuous_const)).add hc)
  have hS : IsCompact S := isCompact_Icc.inter_right hF
  have hsu₀ : u₀ ∈ S := ⟨hu₀, hQ₀⟩
  have hne : S.Nonempty := ⟨u₀, hsu₀⟩
  have hO : IsOpen O :=
    (isOpen_lt continuous_const ha).inter (isOpen_lt (hb.pow 2)
      ((continuous_const.mul ha).mul hc))
  have hOF : O ⊆ F := by
    intro u hu t
    exact (quadratic_of_strict_discriminant hu.1 hu.2).le
  rcases hprice with hinc | hdec
  · obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
    have hmin₀ : u ≤ u₀ := hmin hsu₀
    have hpay := (hinc hu.1 hu₀ hmin₀).trans_lt hpaid
    refine ⟨u, hu.1, hu.2, hpay, ?_⟩
    by_cases hx : u = x
    · exact Or.inl hx
    right
    right
    intro hdef
    have huO : u ∈ O := hdef
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO u huO
    let δ := min (ε / 2) ((u - x) / 2)
    let w := u - δ
    have hδ : 0 < δ := lt_min (by positivity) (by
      have hxu := lt_of_le_of_ne hu.1.1 (Ne.symm hx)
      positivity)
    have hw : w < u := sub_lt_self u hδ
    have hdiff : dist w u = δ := by
      rw [Real.dist_eq, show w - u = -δ by unfold w; ring, abs_neg, abs_of_pos hδ]
    have hwO := hball (show w ∈ Metric.ball u ε by
      rw [Metric.mem_ball, hdiff]
      exact (min_le_left _ _).trans_lt (by linarith only [hε]))
    have hwI : w ∈ Icc x y := ⟨by
      have hl : δ ≤ (u - x) / 2 := min_le_right _ _
      change x ≤ u - δ
      linarith only [hl, hu.1.1], hw.le.trans hu.1.2⟩
    exact hw.not_ge (hmin (show w ∈ S from ⟨hwI, hOF hwO⟩))
  · obtain ⟨u, hu, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
    have hmax₀ : u₀ ≤ u := hmax hsu₀
    have hpay := (hdec hu₀ hu.1 hmax₀).trans_lt hpaid
    refine ⟨u, hu.1, hu.2, hpay, ?_⟩
    by_cases hy : u = y
    · exact Or.inr (Or.inl hy)
    right
    right
    intro hdef
    have huO : u ∈ O := hdef
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO u huO
    let δ := min (ε / 2) ((y - u) / 2)
    let w := u + δ
    have hδ : 0 < δ := lt_min (by positivity) (by
      have huy := lt_of_le_of_ne hu.1.2 hy
      positivity)
    have hw : u < w := lt_add_of_pos_right u hδ
    have hdiff : dist w u = δ := by
      rw [Real.dist_eq, show w - u = δ by unfold w; ring, abs_of_pos hδ]
    have hwO := hball (show w ∈ Metric.ball u ε by
      rw [Metric.mem_ball, hdiff]
      exact (min_le_left _ _).trans_lt (by linarith only [hε]))
    have hwI : w ∈ Icc x y := ⟨hu.1.1.trans hw.le, by
      have hl : δ ≤ (y - u) / 2 := min_le_right _ _
      change u + δ ≤ y
      linarith only [hl, hu.1.2]⟩
    exact hw.not_ge (hmax (show w ∈ S from ⟨hwI, hOF hwO⟩))

end SPR.N7
