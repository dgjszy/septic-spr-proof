import SPR.N7.SinglePoleMidpointMomentMass

/-!
# Moving the midpoint width to its first and last monomials

The two endpoint masses preserve the late denominator and
its moment. Every early reading below their chord increases
in the same mass coordinates. The raw width is rescaled
only after these comparisons.
-/

namespace SPR.N7

open Finset

/-- The raw two-monomial target with its weighted shape fixed. -/
noncomputable def midpointEndpointWidth (L M : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let f := midpointWidthDen L M
  let x (j : Fin 4) := midpointWidthLateNum L M j / f j
  let μ (j : Fin 4) := w j * f j
  ![singlePole_leftMass x μ / f 0, 0, 0, singlePole_rightMass x μ / f 3]

/-- The raw width preserves the late denominator and first moment
and strengthens the two early chord readings. -/
theorem midpointEndpointWidth_transport {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hL₂ : L < 1 / 2) (hM₂ : M < 1 / 2) {w : Fin 4 → ℝ} (hw : ∀ j, 0 ≤ w j) :
    let W := midpointEndpointWidth L M w
    let f := midpointWidthDen L M
    let n := midpointWidthLateNum L M
    (∀ j, 0 ≤ W j) ∧ W 1 = 0 ∧ W 2 = 0 ∧ w 3 ≤ W 3 ∧
      (∑ j, W j * f j) = ∑ j, w j * f j ∧
      (∑ j, W j * n j) = ∑ j, w j * n j ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∑ j, w j * midpointWidthEarlyNum L M r j) ≤
          ∑ j, W j * midpointWidthEarlyNum L M r j := by
  let f := midpointWidthDen L M
  let n := midpointWidthLateNum L M
  let x (j : Fin 4) := n j / f j
  let μ (j : Fin 4) := w j * f j
  let a := singlePole_leftMass x μ
  let b := singlePole_rightMass x μ
  let W := midpointEndpointWidth L M w
  obtain ⟨hf, hx₁, hx₂, hx₃, _⟩ :=
    midpointWidth_chord hL hM hL₂ hM₂ (show (0 : ℝ) ≤ 0 by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num)
  change x 0 < x 1 at hx₁
  change x 1 < x 2 at hx₂
  change x 2 < x 3 at hx₃
  have hIx (j : Fin 4) : x 0 ≤ x j ∧ x j ≤ x 3 := by
    fin_cases j
    · exact ⟨le_rfl, (hx₁.trans (hx₂.trans hx₃)).le⟩
    · exact ⟨hx₁.le, (hx₂.trans hx₃).le⟩
    · exact ⟨(hx₁.trans hx₂).le, hx₃.le⟩
    · exact ⟨(hx₁.trans (hx₂.trans hx₃)).le, le_rfl⟩
  have hμ (j : Fin 4) : 0 ≤ μ j := mul_nonneg (hw j) (hf j).le
  obtain ⟨ha, hb, htotal, hmoment, hchord⟩ :=
    singlePole_endpoint_mass (hx₁.trans (hx₂.trans hx₃)) hIx hμ
  have hb₀ : 0 ≤ b := (hμ 3).trans hb
  have h0 : W 0 = a / f 0 := rfl
  have h1 : W 1 = 0 := rfl
  have h2 : W 2 = 0 := rfl
  have h3 : W 3 = b / f 3 := rfl
  have hμh (p : Fin 4 → ℝ) : (∑ j, μ j * (p j / f j)) = ∑ j, w j * p j := by
    apply sum_congr rfl
    intro j _
    change w j * f j * (p j / f j) = w j * p j
    rw [← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ (hf j).ne']
  have hW (p : Fin 4 → ℝ) :
      (∑ j, W j * p j) = a * (p 0 / f 0) + b * (p 3 / f 3) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  change (∀ j, 0 ≤ W j) ∧ W 1 = 0 ∧ W 2 = 0 ∧ w 3 ≤ W 3 ∧ _ ∧ _ ∧ _
  refine ⟨?_, h1, h2, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · change 0 ≤ W 0
      rw [h0]
      exact div_nonneg ha (hf 0).le
    · change 0 ≤ W 1
      rw [h1]
    · change 0 ≤ W 2
      rw [h2]
    · change 0 ≤ W 3
      rw [h3]
      exact div_nonneg hb₀ (hf 3).le
  · rw [h3]
    exact (le_div_iff₀ (hf 3)).mpr hb
  · rw [hW f, div_self (hf 0).ne', div_self (hf 3).ne', mul_one, mul_one]
    exact htotal
  · rw [hW n]
    change a * x 0 + b * x 3 = _
    rw [hmoment]
    exact hμh n
  · intro r hr hr₁
    let p := midpointWidthEarlyNum L M r
    have hc := (midpointWidth_chord hL hM hL₂ hM₂ hr hr₁).2.2.2.2
    have h := hchord (fun j ↦ p j / f j) hc
    rw [hμh p] at h
    rw [hW p]
    exact h

end SPR.N7
