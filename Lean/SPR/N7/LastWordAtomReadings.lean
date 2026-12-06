import SPR.N7.LastWordUpperChord
import SPR.N7.LastWordActualQuadrature

/-!
# Exact sizes of the three atom costs in the two-contact chord

At the middle reference root the lower spectra agree.
At either upper contact, its genuine value cancels against
that row's ordered Lagrange denominator. All three costs
share the same positive normalization factor.
-/

namespace SPR.N7

/-- The actual middle reference residue divided by its seven-node
polynomial has precisely the normalized middle amplitude. -/
theorem lastWord_middle_atom {γ ρ y q X Δ₁ Δ₂ P D S n Z : ℝ}
    (hρ : 0 < ρ) (hy : 0 < y) (hq : 0 < q) (hX : 0 < X)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (_hP : 0 < P) (hD : 0 < D)
    (hS : P = D * S)
    (hn : n = γ * P ^ 2 / (y * ρ * q * X))
    (hZ : Z = P * D * Δ₁ * Δ₂) :
    n / Z = (γ / ρ) * (S / (y * q * X * Δ₁ * Δ₂)) := by
  rw [hn, hZ]
  field_simp [hρ.ne', hy.ne', hq.ne', hX.ne', hΔ₁.ne', hΔ₂.ne', _hP.ne', hD.ne']
  rw [hS]
  ring

/-- The physical early upper zero gives the early two-contact atom. -/
theorem lastWord_early_atom {γ ρ b q X Δ₁ Δ₂ P D U B Z : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hq : 0 < q) (hX : 0 < X)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hP : 0 < P) (hD : 0 < D)
    (hU : b * ρ * q * U = γ * P ^ 2)
    (hB : B = -X * Δ₁) (hZ : Z = P * D * Δ₂) :
    -(U / B / Z) = (γ / ρ) * ((P / D) / (b * q * X * Δ₁ * Δ₂)) := by
  rw [hB, hZ]
  field_simp [hρ.ne', hb.ne', hq.ne', hX.ne', hΔ₁.ne', hΔ₂.ne', hP.ne', hD.ne']
  linear_combination hU

/-- The physical late upper zero gives the late atom from the
same lower residual and the genuinely shifted contact width. -/
theorem lastWord_late_atom {γ ρ c q X Δ₁ Δ₂ P D H U B Z : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hc : 0 < c) (hq : 0 < q) (hX : 0 < X)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂) (hP : 0 < P) (hD : 0 < D)
    (hU : c * ρ * q * U = D ^ 2 * H)
    (hB : B = X * Δ₁) (hZ : Z = -P * D * Δ₂) :
    -(U / B / Z) = (γ / ρ) * ((H / γ / (P / D)) / (c * q * X * Δ₁ * Δ₂)) := by
  rw [hB, hZ]
  field_simp [hγ.ne', hρ.ne', hc.ne', hq.ne', hX.ne', hΔ₁.ne', hΔ₂.ne', hP.ne', hD.ne']
  linear_combination hU

/-- Multiplying all three atom prices by the single same
normalization factor leaves the strict comparison unchanged. -/
theorem lastWord_schur_common_scale {r η A B α β : ℝ} (hr : 0 < r) (hA : 0 < A) (hB : 0 < B)
    (h : r * η * (α ^ 2 / (r * A) + β ^ 2 / (r * B)) < 1) :
    η * (α ^ 2 / A + β ^ 2 / B) < 1 := by
  have he : r * η * (α ^ 2 / (r * A) + β ^ 2 / (r * B)) =
      η * (α ^ 2 / A + β ^ 2 / B) := by
    field_simp [hr.ne', hA.ne', hB.ne']
  rwa [he] at h

end SPR.N7
