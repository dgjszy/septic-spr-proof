import SPR.N7.FixedAxis

/-!
# Ordinary seventh-order parity widths

The leading coefficient is fixed at one, so the even width is cubic
and the odd width is quadratic at most. The sign of each coefficient
comes from one original closed interval. These are the actual widths
used in the first-loss classification.
-/

namespace SPR.N7

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis coeff_evenAxis coeff_oddAxis)

noncomputable section

/-- Whole width of one original coefficient interval. -/
def width (K : Box 7) (j : Fin 7) : ℝ := K.upper j - K.lower j

theorem width_nonneg (K : Box 7) (j : Fin 7) : 0 ≤ width K j :=
  sub_nonneg.mpr (K.ordered j)

/-- Unsigned ordinary width of the real axis. -/
def evenWidth (K : Box 7) : ℝ[X] :=
  C (width K 0) + C (width K 2)*X + C (width K 4)*X^2 + C (width K 6)*X^3

/-- Unsigned ordinary width of the imaginary axis after removing the frequency factor. -/
def oddWidth (K : Box 7) : ℝ[X] :=
  C (width K 1) + C (width K 3)*X + C (width K 5)*X^2

/-- The monic leading odd coefficient contributes no width. -/
theorem oddWidth_degree (K : Box 7) : (oddWidth K).natDegree ≤ 2 := by
  unfold oddWidth
  compute_degree

/-- The odd width has nonnegative ordinary coefficients. -/
theorem oddWidth_coeff_nonneg (K : Box 7) (i : ℕ) : 0 ≤ (oddWidth K).coeff i := by
  simp only [oddWidth, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have h₁ := width_nonneg K 1
  have h₃ := width_nonneg K 3
  have h₅ := width_nonneg K 5
  split_ifs <;> positivity

/-- The leading odd-axis term has no ordinary width at seventh order.
Consequently its width divided by the squared-frequency coordinate squared
is antitone on the whole positive half-line. -/
theorem oddWidth_div_sq_antitone (K : Box 7) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (oddWidth K).eval y/y^2 ≤ (oddWidth K).eval x/x^2 := by
  have hy := hx.trans_le hxy
  have expand (z : ℝ) (hz : 0 < z) :
      (oddWidth K).eval z/z^2 = width K 1/z^2 + width K 3/z + width K 5 := by
    simp only [oddWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    field_simp [hz.ne']
  rw [expand y hy,expand x hx]
  have hsq : x^2 ≤ y^2 := pow_le_pow_left₀ hx.le hxy _
  exact add_le_add_left (add_le_add
    (div_le_div_of_nonneg_left (width_nonneg K 1) (sq_pos_of_pos hx) hsq)
    (div_le_div_of_nonneg_left (width_nonneg K 3) hx hxy)) _

private theorem coefficient_eq_of_zero_width {K : Box 7} {a : ℝ[X]}
    (ha : K.Contains a) (j : Fin 7) (h : width K j = 0) :
    a.coeff j = K.lower j :=
  ((ha.2.2 j).2.trans_eq (sub_eq_zero.mp h)).antisymm (ha.2.2 j).1

private theorem even_fixed_of_zero_widths {K : Box 7}
    (h : ∀ j : Fin 7, (j : ℕ)%2 = 0 → width K j = 0) :
    ∀ a, K.Contains a → evenAxis a = evenAxis (monicPoly K.lower) := by
  intro a ha
  ext k
  rw [coeff_evenAxis,coeff_evenAxis]
  congr 1
  by_cases hk : 2*k < 7
  · let j : Fin 7 := ⟨2*k,hk⟩
    exact (coefficient_eq_of_zero_width ha j (h j (by change (2*k)%2=0; omega))).trans
      (coeff_monicPoly K.lower j).symm
  · have hk' : 7 < 2*k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (ha.2.1 ▸ hk'),
      coeff_eq_zero_of_natDegree_lt (show (monicPoly K.lower).natDegree < 2*k by rw [(monicPoly_degree K.lower).2]; exact hk')]

private theorem odd_fixed_of_zero_widths {K : Box 7}
    (h : ∀ j : Fin 7, (j : ℕ)%2 = 1 → width K j = 0) :
    ∀ a, K.Contains a → oddAxis a = oddAxis (monicPoly K.lower) := by
  intro a ha
  ext k
  rw [coeff_oddAxis,coeff_oddAxis]
  congr 1
  rcases lt_trichotomy (2*k+1) 7 with hk | hk | hk
  · let j : Fin 7 := ⟨2*k+1,hk⟩
    exact (coefficient_eq_of_zero_width ha j (h j (by change (2*k+1)%2=1; omega))).trans
      (coeff_monicPoly K.lower j).symm
  · rw [hk]
    exact ((congrArg a.coeff ha.2.1.symm).trans ha.1.leadingCoeff).trans
      (((congrArg (monicPoly K.lower).coeff (monicPoly_degree K.lower).2.symm).trans
        (monicPoly_degree K.lower).1.leadingCoeff).symm)
  · rw [coeff_eq_zero_of_natDegree_lt (ha.2.1 ▸ hk),
      coeff_eq_zero_of_natDegree_lt (show (monicPoly K.lower).natDegree < 2*k+1 by rw [(monicPoly_degree K.lower).2]; exact hk)]

/-- In an actual failed stable seventh-order box each parity has some positive width. -/
theorem active_parity_widths_of_failure {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) :
    (∃ j : Fin 7, (j : ℕ)%2 = 0 ∧ 0 < width K j) ∧
      ∃ j : Fin 7, (j : ℕ)%2 = 1 ∧ 0 < width K j := by
  constructor
  · by_contra! h
    have hfix := even_fixed_of_zero_widths
      (fun j hj ↦ (h j hj).antisymm (width_nonneg K j))
    exact hf (hasSPR_of_fixed_axis hs (Or.inl hfix))
  · by_contra! h
    have hfix := odd_fixed_of_zero_widths
      (fun j hj ↦ (h j hj).antisymm (width_nonneg K j))
    exact hf (hasSPR_of_fixed_axis hs (Or.inr hfix))

/-- Each active ordinary width polynomial is strictly positive at every positive point. -/
theorem parity_widths_pos {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    {x : ℝ} (hx : 0 < x) : 0 < (evenWidth K).eval x ∧ 0 < (oddWidth K).eval x := by
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := active_parity_widths_of_failure hs hf
  have h₀ := width_nonneg K 0
  have h₁ := width_nonneg K 1
  have h₂ := width_nonneg K 2
  have h₃ := width_nonneg K 3
  have h₄ := width_nonneg K 4
  have h₅ := width_nonneg K 5
  have h₆ := width_nonneg K 6
  simp only [evenWidth, oddWidth, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  constructor
  · fin_cases i <;> norm_num at hi
    all_goals positivity
  · fin_cases j <;> norm_num at hj
    all_goals positivity


/-- First loss for the unrestricted seventh-order statement, with the same
minimal box supplying both active parity widths and all contact rows. -/
theorem firstLoss_active_axes (hf : ¬ RobustSPRStatement) :
    ∃ K : Box 7, K.Stable ∧ ¬ K.HasSPR ∧
      (∀ J : Box 7, J.Stable → ¬ J.HasSPR → widthScore K ≤ widthScore J) ∧
      (∃ j : Fin 7, (j : ℕ)%2 = 0 ∧ 0 < width K j) ∧
      (∃ j : Fin 7, (j : ℕ)%2 = 1 ∧ 0 < width K j) ∧
      Nonempty K.ContactCertificate := by
  obtain ⟨K,hs,hk,hm,hd⟩ := firstLoss_minimal_width hf
  obtain ⟨he,ho⟩ := active_parity_widths_of_failure hs hk
  exact ⟨K,hs,hk,hm,he,ho,hd⟩

end

end SPR.N7
