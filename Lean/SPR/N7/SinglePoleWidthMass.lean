import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Moving a fixed width moment to its endpoint monomials

The new masses are the sums of the original barycentric
contributions. They preserve the total and the first moment.
Every reading below the same endpoint chord increases.
-/

namespace SPR.N7

open Finset

/-- The endpoint mass preserving the total and the late moment. -/
noncomputable def singlePole_leftMass (x μ : Fin 4 → ℝ) : ℝ :=
  ∑ j, μ j * ((x 3 - x j) / (x 3 - x 0))

/-- The late endpoint mass preserving the total and the late moment. -/
noncomputable def singlePole_rightMass (x μ : Fin 4 → ℝ) : ℝ :=
  ∑ j, μ j * ((x j - x 0) / (x 3 - x 0))

/-- The endpoint transport preserves both moments and does not
decrease the last original mass or any common lower chord reading. -/
theorem singlePole_endpoint_mass {x μ : Fin 4 → ℝ}
    (hx : x 0 < x 3) (hIx : ∀ j, x 0 ≤ x j ∧ x j ≤ x 3) (hμ : ∀ j, 0 ≤ μ j) :
    let L := singlePole_leftMass x μ
    let R := singlePole_rightMass x μ
    0 ≤ L ∧ μ 3 ≤ R ∧ L + R = ∑ j, μ j ∧ L * x 0 + R * x 3 = ∑ j, μ j * x j ∧
      ∀ y : Fin 4 → ℝ,
        (∀ j, y j ≤ y 0 + ((x j - x 0) / (x 3 - x 0)) * (y 3 - y 0)) →
        (∑ j, μ j * y j) ≤ L * y 0 + R * y 3 := by
  let a (j : Fin 4) := (x 3 - x j) / (x 3 - x 0)
  let b (j : Fin 4) := (x j - x 0) / (x 3 - x 0)
  let L := singlePole_leftMass x μ
  let R := singlePole_rightMass x μ
  have hD := sub_pos.mpr hx
  have ha (j : Fin 4) : 0 ≤ a j := div_nonneg (sub_nonneg.mpr (hIx j).2) hD.le
  have hb (j : Fin 4) : 0 ≤ b j := div_nonneg (sub_nonneg.mpr (hIx j).1) hD.le
  have hsum (j : Fin 4) : a j + b j = 1 := by
    unfold a b
    rw [← add_div, show (x 3 - x j) + (x j - x 0) = x 3 - x 0 by ring, div_self hD.ne']
  have hcoef (j : Fin 4) (p q : ℝ) :
      a j * p + b j * q = p + b j * (q - p) := by
    have h := hsum j
    nlinarith only [congrArg (fun t : ℝ ↦ t * p) h]
  have hmoment (j : Fin 4) : a j * x 0 + b j * x 3 = x j := by
    unfold a b
    field_simp [hD.ne']
    ring
  have hsumMap (p q : ℝ) : L * p + R * q = ∑ j, μ j * (a j * p + b j * q) := by
    change (∑ j, μ j * a j) * p + (∑ j, μ j * b j) * q = _
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hL : 0 ≤ L := sum_nonneg fun j _ ↦ mul_nonneg (hμ j) (ha j)
  have hR : μ 3 ≤ R := by
    have h := single_le_sum (f := fun j : Fin 4 ↦ μ j * b j)
      (fun j _ ↦ mul_nonneg (hμ j) (hb j)) (mem_univ (3 : Fin 4))
    change μ 3 * b 3 ≤ R at h
    have hlast : b 3 = 1 := div_self hD.ne'
    simpa only [hlast, mul_one] using h
  change 0 ≤ L ∧ μ 3 ≤ R ∧ L + R = ∑ j, μ j ∧
    L * x 0 + R * x 3 = ∑ j, μ j * x j ∧ _
  refine ⟨hL, hR, ?_, ?_, ?_⟩
  · simpa only [mul_one, ← add_mul, hsum] using hsumMap 1 1
  · simpa only [hmoment] using hsumMap (x 0) (x 3)
  · intro y hy
    rw [hsumMap]
    apply sum_le_sum
    intro j _
    rw [hcoef]
    exact mul_le_mul_of_nonneg_left (hy j) (hμ j)

end SPR.N7
