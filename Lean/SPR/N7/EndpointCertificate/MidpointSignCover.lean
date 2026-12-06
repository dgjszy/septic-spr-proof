import SPR.N7.EndpointCertificate.MidpointDyadicResult

/-!
# The common sign exclusion on the actual midpoint triangle

Its two positive contact gaps lie in the canonical square
after the exact scaling of both gaps.
-/

namespace SPR.N7.EndpointCertificate

/-- A checked subdivision of the published leaf choices
forbids the three strict signs on the free midpoint triangle. -/
theorem midpointSigns_impossible
    {L M : ℝ} (hM : 0 < M) (hML : M < L) (hL : L < 1 / 2) :
    let q := midpointSigns (fun z : ℤ ↦ (z : ℝ)) L M
    ¬ (0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) := by
  let r := 2 * L
  let s := M / L
  have hL₀ := hM.trans hML
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold r; positivity, by unfold r; linarith only [hL]⟩
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hM.le hL₀.le, (div_le_one hL₀).mpr hML.le⟩
  have hp : InCube (r, s, 0) := by intro a; cases a; exact hr; exact hs; norm_num [Axis.coord]
  have he := midpointCubeExpansion_eval r s 0
  have hrL : r / 2 = L := by unfold r; ring
  have hsM : r * s / 2 = M := by
    unfold r s
    field_simp [hL₀.ne']
  rw [hrL, hsM] at he
  let q := midpointSigns (fun z : ℤ ↦ (z : ℝ)) L M
  have he₀ : midpointCubeExpansion.1.eval r s 0 = q.1 := congrArg Prod.fst he
  have he₁ : midpointCubeExpansion.2.1.eval r s 0 = q.2.1 :=
    congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) he
  have he₂ : midpointCubeExpansion.2.2.eval r s 0 = q.2.2 :=
    congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) he
  change ¬ (0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2)
  intro hp'
  have h₀ : 0 < midpointCubeExpansion.1.eval r s 0 := he₀ ▸ hp'.1
  have h₁ : 0 < midpointCubeExpansion.2.1.eval r s 0 := he₁ ▸ hp'.2.1
  have h₂ : 0 < midpointCubeExpansion.2.2.eval r s 0 := he₂ ▸ hp'.2.2
  have hq (i : Fin 5) : 0 < (midpointComparisons i).eval r s 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact (PowerBasis.eval_add _ _ _ _ _).symm ▸ add_pos h₀ h₁
    · change 0 < (2 * midpointCubeExpansion.1 + midpointCubeExpansion.2.1).eval r s 0
      rw [PowerBasis.eval_add, PowerBasis.eval_mul,
        show (2 : PowerBasis) = PowerBasis.constant 2 from rfl, PowerBasis.eval_constant]
      exact add_pos (mul_pos (by norm_num) h₀) h₁
  obtain ⟨i, hn⟩ := midpointComparisons_nonpos_at_cube hp
  exact (hq i).not_ge hn

end SPR.N7.EndpointCertificate
