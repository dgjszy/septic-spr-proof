import SPR.N7.PhysicalLayouts

/-!
# Replacing the ordinary even width at a fixed upper axis

The odd intervals and upper even axis stay fixed. Each
new even interval is reconstructed in the ordinary monomial
coordinates with its appropriate alternating endpoint.
-/

namespace SPR.N7

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis coeff_evenAxis coeff_oddAxis)

noncomputable section

/-- The ordinary box having a prescribed even width and the
original upper even axis and both original odd endpoints. -/
def replaceEvenWidth (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) : Box 7 where
  lower j := if (j : ℕ) % 2 = 0 ∧ (j : ℕ) / 2 % 2 = 0
    then K.upper j - W.coeff ((j : ℕ) / 2) else K.lower j
  upper j := if (j : ℕ) % 2 = 0 ∧ (j : ℕ) / 2 % 2 ≠ 0
    then K.lower j + W.coeff ((j : ℕ) / 2) else K.upper j
  ordered j := by
    split_ifs with h₀ h₁ h₁
    · exact (h₁.2 h₀.2).elim
    · exact sub_le_self _ (hW _)
    · exact le_add_of_nonneg_right (hW _)
    · exact K.ordered j

/-- The ordinary odd intervals stay fixed. -/
theorem replaceEvenWidth_odd_bounds (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (j : Fin 7) (hj : (j : ℕ) % 2 ≠ 0) :
    (replaceEvenWidth K W hW).lower j = K.lower j ∧
      (replaceEvenWidth K W hW).upper j = K.upper j := by
  simp [replaceEvenWidth, hj]

/-- The new ordinary even interval has exactly the prescribed width. -/
theorem replaceEvenWidth_width (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (j : Fin 7) (hj : (j : ℕ) % 2 = 0) :
    width (replaceEvenWidth K W hW) j = W.coeff ((j : ℕ) / 2) := by
  have hmod : (j : ℕ) / 2 % 2 = 0 ∨ (j : ℕ) / 2 % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [width, replaceEvenWidth, hj, h]

/-- The actual even width is exactly the prescribed cubic. -/
theorem replaceEvenWidth_evenWidth (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i)
    (hdeg : W.natDegree ≤ 3) : evenWidth (replaceEvenWidth K W hW) = W := by
  have h₀ : width (replaceEvenWidth K W hW) 0 = W.coeff 0 :=
    replaceEvenWidth_width K W hW 0 (by decide)
  have h₁ : width (replaceEvenWidth K W hW) 2 = W.coeff 1 :=
    replaceEvenWidth_width K W hW 2 (by decide)
  have h₂ : width (replaceEvenWidth K W hW) 4 = W.coeff 2 :=
    replaceEvenWidth_width K W hW 4 (by decide)
  have h₃ : width (replaceEvenWidth K W hW) 6 = W.coeff 3 :=
    replaceEvenWidth_width K W hW 6 (by decide)
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  simp [evenWidth, h₀, h₁, h₂, h₃, Finset.sum_range_succ]

/-- The upper even axis preserves the alternating original
ordinary endpoint at every coefficient. -/
theorem replaceEvenWidth_evenEnd (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) :
    evenEnd (replaceEvenWidth K W hW) true = evenEnd K true := by
  let J := replaceEvenWidth K W hW
  ext i
  simp only [evenEnd, coeff_evenAxis]
  congr 1

/-- Both odd axes remain genuine original per-coefficient vertices. -/
theorem replaceEvenWidth_oddEnd (K : Box 7) (W : ℝ[X]) (hW : ∀ i, 0 ≤ W.coeff i) (o : Bool) :
    oddEnd (replaceEvenWidth K W hW) o = oddEnd K o := by
  let J := replaceEvenWidth K W hW
  ext i
  simp only [oddEnd, coeff_oddAxis]
  congr 1
  rcases lt_trichotomy (2 * i + 1) 7 with h | h | h
  · let j : Fin 7 := ⟨2 * i + 1, h⟩
    change (parityCorner J false o).coeff j = (parityCorner K false o).coeff j
    have hj : (j : ℕ) % 2 ≠ 0 := by dsimp [j]; omega
    obtain ⟨hl, hu⟩ := replaceEvenWidth_odd_bounds K W hW j hj
    rw [parityCorner_coeff, parityCorner_coeff, hl, hu]
  · rw [h]
    have htop (A : Box 7) : (parityCorner A false o).coeff 7 = 1 := by
      have ha := parityCorner_mem A false o
      rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
    rw [htop J, htop K]
  · rw [coeff_eq_zero_of_natDegree_lt ((parityCorner_mem J false o).2.1 ▸ h),
      coeff_eq_zero_of_natDegree_lt ((parityCorner_mem K false o).2.1 ▸ h)]

/-- The new lower even axis is the same upper axis minus the
prescribed ordinary width at every finite real point. -/
theorem replaceEvenWidth_lower_reading (K : Box 7) (W : ℝ[X])
    (hW : ∀ i, 0 ≤ W.coeff i) (hdeg : W.natDegree ≤ 3) (t : ℝ) :
    (evenEnd (replaceEvenWidth K W hW) false).eval t = (evenEnd K true).eval t - W.eval t := by
  have h := eval_evenEnd_sub_evenEnd (replaceEvenWidth K W hW) t
  rw [replaceEvenWidth_evenEnd, replaceEvenWidth_evenWidth K W hW hdeg] at h
  linarith only [h]

end

end SPR.N7
