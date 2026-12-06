import SPR.N7.ComparisonAxes

/-!
# Signs of the comparison polynomials at zero

In the origin-contact branch the first comparison axis is negative and the
second positive at zero. Weakness on the actual corner with largest even
and smallest odd values supplies the initial comparison signs. The
symmetric comparison may vanish there if intervals degenerate.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

private theorem evenEnd_eval_zero (K : Box 7) (e : Bool) :
    (evenEnd K e).eval 0 = (parityCorner K e false).coeff 0 := by
  rw [← coeff_zero_eq_eval_zero, evenEnd, coeff_evenAxis]
  simp

private theorem oddEnd_eval_zero (K : Box 7) (o : Bool) :
    (oddEnd K o).eval 0 = (parityCorner K false o).coeff 1 := by
  rw [← coeff_zero_eq_eval_zero, oddEnd, coeff_oddAxis]
  simp

/-- Both even ends have positive constant term in a stable box. -/
theorem evenEnd_at_zero_pos {K : Box 7} (hs : K.Stable) (e : Bool) :
    0 < (evenEnd K e).eval 0 := by
  rw [evenEnd_eval_zero]
  have h := parityCorner_mem K e false
  exact Hurwitz.hurwitz_coeff_pos (hs _ h) (by rw [h.1.leadingCoeff]; norm_num)
    0 (Nat.zero_le _)

/-- Both odd ends have positive value at the zero-frequency limit. -/
theorem oddEnd_at_zero_pos {K : Box 7} (hs : K.Stable) (o : Bool) :
    0 < (oddEnd K o).eval 0 := by
  rw [oddEnd_eval_zero]
  have h := parityCorner_mem K false o
  exact Hurwitz.hurwitz_coeff_pos (hs _ h) (by rw [h.1.leadingCoeff]; norm_num)
    1 (by rw [h.2.1]; decide)

private theorem comparison_corner_at_zero_nonneg {K : Box 7} {b : ℝ[X]}
    (hs : K.Stable) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) (e o : Bool) :
    0 ≤ (comparisonEven b).eval 0 * (evenEnd K e).eval 0 +
      (comparisonOdd b).eval 0 * (oddEnd K o).eval 0 := by
  let S : Set ℝ := {x | 0 ≤ (comparisonEven b).eval x * (evenEnd K e).eval x +
    (comparisonOdd b).eval x * (oddEnd K o).eval x}
  have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hpos : Ioi (0 : ℝ) ⊆ S := by
    intro x hx
    simpa only [S, Set.mem_setOf_eq, evenAxis_parityCorner, oddAxis_parityCorner] using
      comparison_axes_nonneg hs (parityCorner_mem K e o) hw hx
  have hcl := hS.closure_subset_iff.mpr hpos
  rw [closure_Ioi] at hcl
  exact hcl (show (0 : ℝ) ∈ Ici 0 from left_mem_Ici)

private theorem origin_comparison_axes {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hzero : (numeratorPoly D.weak).coeff 0 = 0) :
    (comparisonEven (numeratorPoly D.weak)).eval 0 < 0 ∧
      0 < (comparisonOdd (numeratorPoly D.weak)).eval 0 := by
  let b := numeratorPoly D.weak
  have htypes := weakReference_remaining_types hs hf D
  rcases htypes with ht | ht | ⟨_, _, c, k, hm, hd, hH, hk, hbc⟩
  · exact (ht.2.1 hzero).elim
  · exact (ht.2.1 hzero).elim
  · have hc1 : 0 < c.coeff 1 :=
      Hurwitz.hurwitz_coeff_pos hH (by rw [hm.leadingCoeff]; norm_num) 1 (by rw [hd]; decide)
    have hp : (comparisonEven b).eval 0 = -b.coeff 2 := by
      rw [comparisonEven, if_pos hzero, ← coeff_zero_eq_eval_zero, coeff_divX, coeff_evenAxis]
      norm_num
    have hb2 : b.coeff 2 = k * c.coeff 1 := by
      change b = C k * (X * c) at hbc
      rw [hbc, coeff_C_mul, coeff_X_mul]
    have hq : (comparisonOdd b).eval 0 = b.coeff 1 := by
      rw [comparisonOdd, if_pos hzero, ← coeff_zero_eq_eval_zero, coeff_oddAxis]
      norm_num
    rw [hp, hq, hb2]
    exact ⟨neg_neg_of_pos (mul_pos hk hc1), (weakReference_coeff_six_one_pos hs hf D).2⟩

/-- For a nonzero constant coefficient all four P01 comparisons and
the P02 symmetric one are strictly positive at zero. -/
theorem comparison_signs_at_zero_of_nonzero {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hzero : (numeratorPoly D.weak).coeff 0 ≠ 0) :
    let P := comparisonEven (numeratorPoly D.weak)
    let Q := comparisonOdd (numeratorPoly D.weak)
    (∀ o, 0 < (evenComparison K P Q o).eval 0) ∧
      (∀ e, 0 < (oddComparison K P Q e).eval 0) ∧
      0 < (symmetricComparison K P Q).eval 0 := by
  let b := numeratorPoly D.weak
  have htypes := weakReference_remaining_types hs hf D
  have hb : IsHurwitz b := htypes.elim (fun h ↦ h.2.2)
    (fun h ↦ h.elim (fun h ↦ h.2.2) (fun h ↦ (hzero h.2.1).elim))
  have hp : 0 < (comparisonEven b).eval 0 := by
    rw [comparisonEven, if_neg hzero, ← coeff_zero_eq_eval_zero, coeff_evenAxis]
    simp only [pow_zero, one_mul, mul_zero]
    exact Hurwitz.hurwitz_coeff_pos hb (weakReference_properties hs D).2.2.1 0 (Nat.zero_le _)
  have hq : (comparisonOdd b).eval 0 = 0 := by
    rw [comparisonOdd, if_neg hzero, eval_mul, eval_X, zero_mul]
  have hE := evenEnd_at_zero_pos hs
  have hO := oddEnd_at_zero_pos hs
  change (∀ o, 0 < (evenComparison K (comparisonEven b) (comparisonOdd b) o).eval 0) ∧
    (∀ e, 0 < (oddComparison K (comparisonEven b) (comparisonOdd b) e).eval 0) ∧
    0 < (symmetricComparison K (comparisonEven b) (comparisonOdd b)).eval 0
  simp only [evenComparison, oddComparison, symmetricComparison, eval_add, eval_mul, hq,
    zero_mul, add_zero, zero_add]
  exact ⟨fun _ ↦ mul_pos (mul_pos hp (hE true)) (hE false),
    fun e ↦ mul_pos (mul_pos hp (hE e)) (add_pos (hO true) (hO false)),
    mul_pos (mul_pos (mul_pos hp (hE true)) (hE false)) (add_pos (hO true) (hO false))⟩

/-- At an origin contact the even P01 comparisons start strictly positive.
The P02 comparison starts nonnegative, allowing a root at zero. -/
theorem comparison_signs_at_zero_of_origin {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (hzero : (numeratorPoly D.weak).coeff 0 = 0) :
    let P := comparisonEven (numeratorPoly D.weak)
    let Q := comparisonOdd (numeratorPoly D.weak)
    (∀ o, 0 < (evenComparison K P Q o).eval 0) ∧
      0 ≤ (symmetricComparison K P Q).eval 0 := by
  let b := numeratorPoly D.weak
  let P := comparisonEven b
  let Q := comparisonOdd b
  obtain ⟨hp, _⟩ := origin_comparison_axes hs hf D hzero
  let F (e : Bool) := (evenEnd K e).eval 0
  let S (o : Bool) := (oddEnd K o).eval 0
  have hF (e : Bool) : 0 < F e := evenEnd_at_zero_pos hs e
  have hS (o : Bool) : 0 < S o := oddEnd_at_zero_pos hs o
  have hend := parityEnd_bounds (parityCorner_mem K false false) (x := 0) le_rfl
  have hFle : F false ≤ F true := hend.2.1
  have hSle : S false ≤ S true := hend.2.2.2
  obtain ⟨_, _, _, hw, _⟩ := weakReference_properties hs D
  have hc (o : Bool) : 0 ≤ P.eval 0 * F true + Q.eval 0 * S o :=
    comparison_corner_at_zero_nonneg hs hw true o
  change (∀ o, 0 < (evenComparison K P Q o).eval 0) ∧
    0 ≤ (symmetricComparison K P Q).eval 0
  constructor
  · intro o
    simp only [evenComparison, eval_add, eval_mul]
    change 0 < P.eval 0 * F true * F false + Q.eval 0 * S o * (F true + F false)
    have hh := mul_nonneg (hc o) (add_pos (hF true) (hF false)).le
    have hp' : P.eval 0 < 0 := hp
    have hz := mul_pos (neg_pos.mpr hp') (sq_pos_of_pos (hF true))
    linear_combination hh + hz
  · simp only [symmetricComparison, eval_add, eval_mul]
    change 0 ≤ P.eval 0 * F true * F false * (S true + S false) +
      Q.eval 0 * S true * S false * (F true + F false)
    have hh := mul_nonneg (hc false) (mul_pos (hS true) (add_pos (hF true) (hF false))).le
    have hj : S false * F false ≤ S true * F true :=
      mul_le_mul hSle hFle (hF false).le (hS true).le
    have hp' : P.eval 0 < 0 := hp
    have hk := mul_nonneg (mul_pos (neg_pos.mpr hp') (hF true)).le (sub_nonneg.mpr hj)
    linear_combination hh + hk

end

end SPR.N7
