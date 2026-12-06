import SPR.N7.DirectLastCayleyReadouts
import SPR.N7.DirectPhysicalWidthStationary

/-!
# Strict decrease for the actual positive constant width branch

The flat coordinate is computed from the same physical origin,
negative width root, and conjugate pair as the retained septic box.
The same normalized ordinary polynomial supplies the missing
quadratic coefficient.
-/

namespace SPR.N7

open Set Polynomial SPR.General

/-- The positive cubic-width branch of the actual direct word has
a strictly positive and strictly decreasing joint residual. -/
theorem DirectLastCayleyData.flat_residual_decreasing {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} {N : DirectLastNormalizedChart Q}
    (D : DirectLastCayleyData N) (h₃ : 0 < N.width.coeff 3) :
    let h := lastWordCayleyCoordinate N.center 0
    let r := lastWordCayleyCoordinate N.center (-D.T)
    let A := directPhysicalSymmetric h r D.σ D.δ
    StrictAntiOn (directResidualG A.1 A.2.1 A.2.2) (Iic N.center) ∧
      ∀ t ≤ N.center, 0 < directResidualG A.1 A.2.1 A.2.2 t := by
  let h := lastWordCayleyCoordinate N.center 0
  let r := lastWordCayleyCoordinate N.center (-D.T)
  let u := fun i ↦ lastWordCayleyCoordinate N.center (Q.p i / N.scale)
  let μ := (1 + N.amp) ^ 2 * u 0 * u 1 * u 2 * r
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hr : 0 < r := lastWordCayleyCoordinate_pos _ _
  have hrh : r < h := lastWordCayleyCoordinate_strictMono _ (neg_lt_zero.mpr D.T_pos)
  have hA : N.center = directPhysicalEndpoint h := by
    have hf : lastWordCayleyFrequency N.center h = 0 := lastWordCayleyFrequency_coordinate _ _
    unfold lastWordCayleyFrequency at hf
    unfold directPhysicalEndpoint
    linarith only [hf]
  have h₁ : h < 1 := by
    have hi' : 0 < directPhysicalEndpoint h := hA ▸ N.center_pos
    have hi : h < h⁻¹ := sub_pos.mp hi'
    by_contra! hlarge
    exact (hlarge.trans_lt hi).not_ge ((inv_le_one₀ hh).mpr hlarge)
  have hμ : 0 < μ := by
    have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
    have hamp := N.amp_pos
    exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (hu 0)) (hu 1)) (hu 2)) hr
  have hprod : r * D.δ < h ^ 3 := D.root_bounds.2.2
  have hW := D.width
  change N.width = C μ * directResidualWidthShape N.center (r⁻¹ - r) D.δ D.σ at hW
  rw [hA] at hW
  have he := directPhysical_residual_decreasing hr hrh h₁ D.δ_pos D.discriminant hμ hprod
    hW N.width_degree N.width_quadratic h₃
  dsimp only at he
  rw [← hA] at he
  exact he

end SPR.N7
