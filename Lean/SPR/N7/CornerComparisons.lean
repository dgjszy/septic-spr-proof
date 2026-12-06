import SPR.N7.RemainingContactGeometry

/-!
# Polynomial comparisons at a selected seventh-order contact

The two parity ends are the genuine ordinary coefficient endpoints.
The P01 and P02 comparisons evaluate there using both components of
one contact height. The identities work with either the original
numerator axes or the axes after dividing an origin factor.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The gap between the two even ends is the full ordinary even width. -/
theorem eval_evenEnd_sub_evenEnd (K : Box 7) (x : ℝ) :
    (evenEnd K true).eval x - (evenEnd K false).eval x = (evenWidth K).eval x := by
  unfold evenEnd
  rw [eval_evenAxis_seven (parityCorner_mem K true false).2.1.le,
    eval_evenAxis_seven (parityCorner_mem K false false).2.1.le]
  change (parityCorner K true false).coeff (0 : Fin 7) -
        (parityCorner K true false).coeff (2 : Fin 7) * x +
        (parityCorner K true false).coeff (4 : Fin 7) * x ^ 2 -
        (parityCorner K true false).coeff (6 : Fin 7) * x ^ 3 -
      ((parityCorner K false false).coeff (0 : Fin 7) -
        (parityCorner K false false).coeff (2 : Fin 7) * x +
        (parityCorner K false false).coeff (4 : Fin 7) * x ^ 2 -
        (parityCorner K false false).coeff (6 : Fin 7) * x ^ 3) = _
  simp only [parityCorner_coeff]
  norm_num [evenWidth, width]
  ring

/-- The gap between the two odd ends is the full ordinary odd width. -/
theorem eval_oddEnd_sub_oddEnd (K : Box 7) (x : ℝ) :
    (oddEnd K true).eval x - (oddEnd K false).eval x = (oddWidth K).eval x := by
  have top (o : Bool) : (parityCorner K false o).coeff 7 = 1 := by
    have h := parityCorner_mem K false o
    rw [← h.2.1, coeff_natDegree, h.1.leadingCoeff]
  unfold oddEnd
  rw [eval_oddAxis_seven (parityCorner_mem K false true).2.1.le,
    eval_oddAxis_seven (parityCorner_mem K false false).2.1.le, top, top]
  change (parityCorner K false true).coeff (1 : Fin 7) -
        (parityCorner K false true).coeff (3 : Fin 7) * x +
        (parityCorner K false true).coeff (5 : Fin 7) * x ^ 2 - 1 * x ^ 3 -
      ((parityCorner K false false).coeff (1 : Fin 7) -
        (parityCorner K false false).coeff (3 : Fin 7) * x +
        (parityCorner K false false).coeff (5 : Fin 7) * x ^ 2 - 1 * x ^ 3) = _
  simp only [parityCorner_coeff]
  norm_num [oddWidth, width]
  ring

/-- Even-axis P01 comparison indexed by the chosen odd end. -/
def evenComparison (K : Box 7) (P Q : ℝ[X]) (o : Bool) : ℝ[X] :=
  P * evenEnd K true * evenEnd K false + Q * oddEnd K o * (evenEnd K true + evenEnd K false)

/-- Odd-axis P01 comparison indexed by the chosen even end. -/
def oddComparison (K : Box 7) (P Q : ℝ[X]) (e : Bool) : ℝ[X] :=
  Q * oddEnd K true * oddEnd K false + P * evenEnd K e * (oddEnd K true + oddEnd K false)

/-- P02 symmetric comparison of both sets of genuine ends. -/
def symmetricComparison (K : Box 7) (P Q : ℝ[X]) : ℝ[X] :=
  P * evenEnd K true * evenEnd K false * (oddEnd K true + oddEnd K false) +
    Q * oddEnd K true * oddEnd K false * (evenEnd K true + evenEnd K false)

/-- The actual source even midpoint axis. -/
def evenCenter (K : Box 7) : ℝ[X] := C (1 / 2) * (evenEnd K true + evenEnd K false)

/-- The actual source odd midpoint axis. -/
def oddCenter (K : Box 7) : ℝ[X] := C (1 / 2) * (oddEnd K true + oddEnd K false)

/-- The two P02 differences of the ordinary widths times the opposite midpoint.
Using full widths scales the comparisons by the same positive factor. -/
def widthComparison (K : Box 7) (add : Bool) : ℝ[X] :=
  evenWidth K * oddCenter K + C (if add then 1 else -1) * oddWidth K * evenCenter K

/-- On the selected corner each comparison is a negative reference
axis value times a square of one source axis value. -/
theorem eval_compare_at_selected_corner (K : Box 7) (P Q : ℝ[X]) {x k : ℝ}
    {e o : Bool}
    (he : (evenEnd K e).eval x = -Q.eval x * k)
    (ho : (oddEnd K o).eval x = P.eval x * k) :
    (evenComparison K P Q o).eval x = -P.eval x * (evenEnd K e).eval x ^ 2 ∧
    (oddComparison K P Q e).eval x = -Q.eval x * (oddEnd K o).eval x ^ 2 := by
  cases e <;> cases o <;>
    simp only [evenComparison, oddComparison, eval_add, eval_mul, he, ho] <;>
    constructor <;> ring

/-- Switching one end adds exactly its full displacement times the opposite
midpoint sum to the selected P01 comparison. -/
theorem opposite_comparison_eval (K : Box 7) (P Q : ℝ[X]) {x k : ℝ} {e o : Bool}
    (he : (evenEnd K e).eval x = -Q.eval x * k)
    (ho : (oddEnd K o).eval x = P.eval x * k) :
    (evenComparison K P Q (!o)).eval x = -P.eval x * (evenEnd K e).eval x ^ 2 +
        Q.eval x * ((oddEnd K (!o)).eval x - (oddEnd K o).eval x) *
          ((evenEnd K true).eval x + (evenEnd K false).eval x) ∧
      (oddComparison K P Q (!e)).eval x = -Q.eval x * (oddEnd K o).eval x ^ 2 +
        P.eval x * ((evenEnd K (!e)).eval x - (evenEnd K e).eval x) *
          ((oddEnd K true).eval x + (oddEnd K false).eval x) := by
  obtain ⟨hE, hO⟩ := eval_compare_at_selected_corner K P Q he ho
  constructor
  · rw [← hE]
    simp only [evenComparison, eval_add, eval_mul]
    ring
  · rw [← hO]
    simp only [oddComparison, eval_add, eval_mul]
    ring

/-- At the two selected ends, each comparison has the strict opposite
sign to the corresponding nonzero reference axis. -/
theorem selected_comparison_signs (K : Box 7) (P Q : ℝ[X]) {x k : ℝ} {e o : Bool}
    (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0) (hk : k ≠ 0)
    (he : (evenEnd K e).eval x = -Q.eval x * k)
    (ho : (oddEnd K o).eval x = P.eval x * k) :
    P.eval x * (evenComparison K P Q o).eval x < 0 ∧
    Q.eval x * (oddComparison K P Q e).eval x < 0 := by
  obtain ⟨hE, hO⟩ := eval_compare_at_selected_corner K P Q he ho
  rw [hE, hO]
  have h₁ : 0 < P.eval x ^ 2 * (evenEnd K e).eval x ^ 2 := by
    rw [he]
    exact mul_pos (sq_pos_of_ne_zero hP)
      (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hQ) hk))
  have h₂ : 0 < Q.eval x ^ 2 * (oddEnd K o).eval x ^ 2 := by
    rw [ho]
    exact mul_pos (sq_pos_of_ne_zero hQ) (sq_pos_of_ne_zero (mul_ne_zero hP hk))
  exact ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

private theorem opposite_end_gap (A : Bool → ℝ) {u : ℝ} (h : A true - A false = u)
    (e : Bool) : A (!e) = A e + (if e then -u else u) := by
  cases e <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    if_false, if_true] <;> linarith

/-- Equal selected ends fix the minus comparison, and unequal selected
ends fix the plus comparison, using the same height for the two axes. -/
theorem width_comparison_eval (K : Box 7) (P Q : ℝ[X]) {x k : ℝ} {e o : Bool}
    (he : (evenEnd K e).eval x = -Q.eval x * k)
    (ho : (oddEnd K o).eval x = P.eval x * k) :
    (widthComparison K (e != o)).eval x =
      k * ((evenWidth K).eval x * P.eval x +
        (if e = o then 1 else -1) * (oddWidth K).eval x * Q.eval x) := by
  have hE := eval_evenEnd_sub_evenEnd K x
  have hO := eval_oddEnd_sub_oddEnd K x
  conv_rhs => rw [← hE, ← hO]
  simp only [widthComparison, eval_add, eval_mul, eval_C, evenCenter, oddCenter, ← hE, ← hO]
  cases e <;> cases o <;> norm_num [he, ho] <;> ring

/-- The symmetric comparison has the strict opposite sign to the product
of the reference axes at every selected positive contact. Both ordinary
widths are taken at that one contact. -/
theorem symmetric_comparison_sign {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (P Q : ℝ[X]) {x k : ℝ} (hx : 0 < x) (hk : k ≠ 0)
    (hP : P.eval x ≠ 0) (hQ : Q.eval x ≠ 0)
    (he : (evenEnd K (decide (P.eval x < 0))).eval x = -Q.eval x * k)
    (ho : (oddEnd K (decide (Q.eval x < 0))).eval x = P.eval x * k) :
    P.eval x * Q.eval x * (symmetricComparison K P Q).eval x < 0 := by
  let E (e : Bool) := (evenEnd K e).eval x
  let O (o : Bool) := (oddEnd K o).eval x
  let u := (evenWidth K).eval x
  let v := (oddWidth K).eval x
  let p := P.eval x
  let q := Q.eval x
  have hE : E true - E false = u := eval_evenEnd_sub_evenEnd K x
  have hO : O true - O false = v := eval_oddEnd_sub_oddEnd K x
  have hsgnP : p < 0 ∨ 0 < p := lt_or_gt_of_ne hP
  have hsgnQ : q < 0 ∨ 0 < q := lt_or_gt_of_ne hQ
  obtain ⟨hu, hv⟩ := parity_widths_pos hs hf hx
  have hformula : (symmetricComparison K P Q).eval x =
      -(p * q * k ^ 2) * (u * |p| + v * |q|) := by
    change E (decide (p < 0)) = -q * k at he
    change O (decide (q < 0)) = p * k at ho
    simp only [symmetricComparison, eval_add, eval_mul]
    change p * E true * E false * (O true + O false) +
      q * O true * O false * (E true + E false) = _
    rcases hsgnP with hpn | hpp <;> rcases hsgnQ with hqn | hqp
    · simp only [decide_eq_true hpn, decide_eq_true hqn] at he ho
      have hEt := (opposite_end_gap E hE true)
      have hOt := (opposite_end_gap O hO true)
      change E false = E true + (-u) at hEt
      change O false = O true + (-v) at hOt
      rw [abs_of_neg hpn, abs_of_neg hqn, hEt, hOt, he, ho]
      ring
    · simp only [decide_eq_true hpn, decide_eq_false_iff_not.mpr hqp.not_gt] at he ho
      have hEt := (opposite_end_gap E hE true)
      have hOt := (opposite_end_gap O hO false)
      change E false = E true + (-u) at hEt
      change O true = O false + v at hOt
      rw [abs_of_neg hpn, abs_of_pos hqp, hEt, hOt, he, ho]
      ring
    · simp only [decide_eq_false_iff_not.mpr hpp.not_gt, decide_eq_true hqn] at he ho
      have hEt := (opposite_end_gap E hE false)
      have hOt := (opposite_end_gap O hO true)
      change E true = E false + u at hEt
      change O false = O true + (-v) at hOt
      rw [abs_of_pos hpp, abs_of_neg hqn, hEt, hOt, he, ho]
      ring
    · simp only [decide_eq_false_iff_not.mpr hpp.not_gt,
        decide_eq_false_iff_not.mpr hqp.not_gt] at he ho
      have hEt := (opposite_end_gap E hE false)
      have hOt := (opposite_end_gap O hO false)
      change E true = E false + u at hEt
      change O true = O false + v at hOt
      rw [abs_of_pos hpp, abs_of_pos hqp, hEt, hOt, he, ho]
      ring
  rw [hformula]
  change p * q * (-(p * q * k ^ 2) * (u * |p| + v * |q|)) < 0
  have hcost : 0 < u * |p| + v * |q| :=
    add_pos (mul_pos hu (abs_pos.mpr hP)) (mul_pos hv (abs_pos.mpr hQ))
  have hneg := neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hP hQ))
    (sq_pos_of_ne_zero hk)) hcost)
  linear_combination hneg

end

end SPR.N7
