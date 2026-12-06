import SPR.General.ResidueMonotonicity

/-!
# Two source-root exchanges with positive pole weights

Multiplying the weights by the ratio of the old and new root factors
preserves their positivity when the two roots lie in one pole gap.
The pointwise identity for the modified sum locates its sign after
two such exchanges. These are auxiliary rational sums of the original
pole values.
-/

namespace SPR.N7

open scoped BigOperators

/-- A finite sum of simple pole terms. -/
noncomputable def poleSum {ι : Type*} [Fintype ι] (p n : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, n i / (t - p i)

/-- Weights obtained by replacing the source factor with root `f`
by the factor with root `g`. -/
noncomputable def exchangePoleWeights {ι : Type*} (p n : ι → ℝ) (f g : ℝ) : ι → ℝ :=
  fun i ↦ n i * ((f - p i) / (g - p i))

private theorem poleSum_decreases {ι : Type*} [Fintype ι] [Nonempty ι]
    {p n : ι → ℝ} (hn : ∀ i, 0 < n i) {a b : ℝ} (hab : a < b)
    (hgap : ∀ i, 0 < (a - p i) * (b - p i)) : poleSum p n b < poleSum p n a := by
  unfold poleSum
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  obtain ⟨ha, hb⟩ : a - p i ≠ 0 ∧ b - p i ≠ 0 := by
    exact ⟨left_ne_zero_of_mul (hgap i).ne', right_ne_zero_of_mul (hgap i).ne'⟩
  have hidentity : n i / (a - p i) - n i / (b - p i) =
      n i * (b - a) / ((a - p i) * (b - p i)) := by
    field_simp [ha, hb]
    ring
  apply sub_pos.mp
  rw [hidentity]
  exact div_pos (mul_pos (hn i) (sub_pos.mpr hab)) (hgap i)

private theorem exchange_weights_pos {ι : Type*} {p n : ι → ℝ} (hn : ∀ i, 0 < n i)
    {f g : ℝ} (hgap : ∀ i, 0 < (f - p i) * (g - p i)) :
    ∀ i, 0 < exchangePoleWeights p n f g i := by
  intro i
  unfold exchangePoleWeights
  apply mul_pos (hn i)
  rcases mul_pos_iff.mp (hgap i) with h | h
  · exact div_pos h.1 h.2
  · exact div_pos_of_neg_of_neg h.1 h.2

/-- Exact pointwise identity for the weighted pole sum after a single exchange. -/
theorem poleSum_exchange {ι : Type*} [Fintype ι] {p n : ι → ℝ} {f g t : ℝ}
    (hgt : g ≠ t) (hg : ∀ i, g ≠ p i) (ht : ∀ i, t ≠ p i) :
    poleSum p (exchangePoleWeights p n f g) t =
      poleSum p n t + (g - f) / (g - t) * (poleSum p n g - poleSum p n t) := by
  unfold poleSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold exchangePoleWeights
  field_simp [sub_ne_zero.mpr hgt, sub_ne_zero.mpr (hg i), sub_ne_zero.mpr (ht i)]
  ring

private theorem gap_right_ne_poles {ι : Type*} {p : ι → ℝ} {x y : ℝ}
    (h : ∀ i, 0 < (x - p i) * (y - p i)) (i : ι) : y ≠ p i :=
  sub_ne_zero.mp (right_ne_zero_of_mul (h i).ne')

private theorem gap_left_ne_poles {ι : Type*} {p : ι → ℝ} {x y : ℝ}
    (h : ∀ i, 0 < (x - p i) * (y - p i)) (i : ι) : x ≠ p i :=
  sub_ne_zero.mp (left_ne_zero_of_mul (h i).ne')

/-- Exchanging the first root to the right and the second to the left
produces a positive quotient at the later contact. The polynomial part
at infinity is held fixed through the two changes of finite residues. -/
theorem poleSum_two_exchanges_with_constant_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {p n : ι → ℝ} {c : ℝ}
    (hn : ∀ i, 0 < n i) {r₁ r₂ f₁ f₂ b u v : ℝ}
    (h₁ : r₁ < b) (h₂ : f₁ < b) (h₃ : b < r₂)
    (h₄ : u < f₂) (h₅ : u < v) (h₆ : v < r₂)
    (hr₁ : c + poleSum p n r₁ = 0) (hr₂ : c + poleSum p n r₂ = 0)
    (hgap₁ : ∀ i, 0 < (r₁ - p i) * (b - p i))
    (hgap₂ : ∀ i, 0 < (f₁ - p i) * (b - p i))
    (hgap₃ : ∀ i, 0 < (v - p i) * (r₂ - p i))
    (hgap₄ : ∀ i, 0 < (u - p i) * (v - p i)) :
    0 < c + poleSum p (exchangePoleWeights p (exchangePoleWeights p n f₁ b) f₂ u) v := by
  let n₁ := exchangePoleWeights p n f₁ b
  have hn₁ : ∀ i, 0 < n₁ i := exchange_weights_pos hn hgap₂
  have hneg : c + poleSum p n b < 0 := by
    linarith only [poleSum_decreases hn h₁ hgap₁, hr₁]
  have heq₁ : c + poleSum p n₁ r₂ = (b - f₁) / (b - r₂) * (c + poleSum p n b) := by
    unfold n₁
    rw [poleSum_exchange h₃.ne (gap_right_ne_poles hgap₁) (gap_right_ne_poles hgap₃),
      ← add_assoc, hr₂, zero_add, show poleSum p n r₂ = -c by linarith only [hr₂], sub_neg_eq_add]
    rw [add_comm c]
  have hmid : 0 < c + poleSum p n₁ r₂ := by
    rw [heq₁]
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (sub_pos.mpr h₂) (sub_neg.mpr h₃)) hneg
  have hlate : 0 < c + poleSum p n₁ v := by
    linarith only [hmid, poleSum_decreases hn₁ h₆ hgap₃]
  have hdrop := poleSum_decreases hn₁ h₅ hgap₄
  change 0 < c + poleSum p (exchangePoleWeights p n₁ f₂ u) v
  rw [poleSum_exchange h₅.ne (gap_left_ne_poles hgap₄) (gap_right_ne_poles hgap₄), ← add_assoc]
  exact add_pos hlate (mul_pos (div_pos_of_neg_of_neg (sub_neg.mpr h₄) (sub_neg.mpr h₅))
    (sub_pos.mpr hdrop))

/-- Exchanging the first root to the right and the second to the left
produces a positive auxiliary pole sum at the later contact `v`.
The gap hypotheses specify exactly which comparisons share a pole gap. -/
theorem poleSum_two_exchanges_pos {ι : Type*} [Fintype ι] [Nonempty ι] {p n : ι → ℝ}
    (hn : ∀ i, 0 < n i) {r₁ r₂ f₁ f₂ b u v : ℝ}
    (h₁ : r₁ < b) (h₂ : f₁ < b) (h₃ : b < r₂)
    (h₄ : u < f₂) (h₅ : u < v) (h₆ : v < r₂)
    (hr₁ : poleSum p n r₁ = 0) (hr₂ : poleSum p n r₂ = 0)
    (hgap₁ : ∀ i, 0 < (r₁ - p i) * (b - p i))
    (hgap₂ : ∀ i, 0 < (f₁ - p i) * (b - p i))
    (hgap₃ : ∀ i, 0 < (v - p i) * (r₂ - p i))
    (hgap₄ : ∀ i, 0 < (u - p i) * (v - p i)) :
    0 < poleSum p (exchangePoleWeights p (exchangePoleWeights p n f₁ b) f₂ u) v := by
  simpa only [zero_add] using poleSum_two_exchanges_with_constant_pos (c := 0)
    hn h₁ h₂ h₃ h₄ h₅ h₆ (by simpa only [zero_add] using hr₁)
    (by simpa only [zero_add] using hr₂) hgap₁ hgap₂ hgap₃ hgap₄

end SPR.N7
