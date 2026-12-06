import SPR.N7.SinglePoleStrictResidual

/-!
# The right endpoint of a nonnegative width path

A continuous path of quadratics with nonnegative start has a
rightmost nonnegative point. Before the terminal parameter,
the discriminant cannot remain strictly negative there.
-/

namespace SPR.N7

open Set

/-- A continuous quadratic path reaches a real quadratic boundary
or the end of its closed unit parameter interval. -/
theorem singlePole_width_path_terminal {a b c : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h₀ : ∀ t : ℝ, 0 ≤ a 0 * t ^ 2 + b 0 * t + c 0) :
    ∃ r ∈ Icc (0 : ℝ) 1, (∀ t, 0 ≤ a r * t ^ 2 + b r * t + c r) ∧
      (r = 1 ∨ ¬ (0 < a r ∧ b r ^ 2 < 4 * a r * c r)) := by
  let Q (r t : ℝ) := a r * t ^ 2 + b r * t + c r
  let S := {r | ∀ t, 0 ≤ Q r t}
  let O := {r | 0 < a r ∧ b r ^ 2 < 4 * a r * c r}
  have hS : IsClosed S := by
    have he : S = ⋂ t : ℝ, {r | 0 ≤ Q r t} := by ext r; simp [S]
    rw [he]
    exact isClosed_iInter fun t ↦ isClosed_le continuous_const
      (((ha.mul continuous_const).add (hb.mul continuous_const)).add hc)
  have hA : IsCompact (Icc (0 : ℝ) 1 ∩ S) := isCompact_Icc.inter_right hS
  have hne : (Icc (0 : ℝ) 1 ∩ S).Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, h₀⟩
  obtain ⟨r, hr, hmax⟩ := hA.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨r, hr.1, hr.2, ?_⟩
  by_cases he : r = 1
  · exact Or.inl he
  right
  intro hd
  have hO : IsOpen O := (isOpen_lt continuous_const ha).inter
    (isOpen_lt (hb.pow 2) ((continuous_const.mul ha).mul hc))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO r hd
  let δ := min (ε / 2) ((1 - r) / 2)
  let r' := r + δ
  have hr₁ := lt_of_le_of_ne hr.1.2 he
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hr' : r < r' := lt_add_of_pos_right r hδ
  have hdist : dist r' r = δ := by
    rw [Real.dist_eq, show r' - r = δ by unfold r'; ring, abs_of_pos hδ]
  have hdef : r' ∈ O := hball (show r' ∈ Metric.ball r ε by
    rw [Metric.mem_ball, hdist]
    exact (min_le_left _ _).trans_lt (by linarith only [hε]))
  have hmem : r' ∈ Icc (0 : ℝ) 1 ∩ S := by
    refine ⟨⟨hr.1.1.trans hr'.le, ?_⟩, ?_⟩
    · have hδ₁ : δ ≤ (1 - r) / 2 := min_le_right _ _
      change r + δ ≤ 1
      linarith only [hr₁, hδ₁]
    · intro t
      change 0 ≤ Q r' t
      have hp : 0 < Q r' t := by
        apply pos_of_mul_pos_right (a := 4 * a r') _ (by have := hdef.1; positivity)
        unfold Q
        nlinarith only [sq_nonneg (2 * a r' * t + b r'), hdef.2]
      exact hp.le
  exact hr'.not_ge (hmax hmem)

end SPR.N7
