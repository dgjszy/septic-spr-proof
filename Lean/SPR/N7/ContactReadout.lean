import SPR.N7.ComparisonReadout

/-!
# Strict comparison signs on a real positive contact

The contact equations force the signs of the selected comparisons and
the symmetric comparison. A comparison at the opposite end has the
same sign when the midpoint has the opposite sign from the reference.
The two diagonal formulas use the actual signed contact height.
-/

namespace SPR.N7

open Polynomial SPR.General EventSign

noncomputable section

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem selectedOpposite_mul_pos {z : ℝ} (hz : z ≠ 0)
    (f : Bool → ℝ) (hf : f false < f true) :
    0 < z * (f (!(decide (z < 0))) - f (decide (z < 0))) := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp only [h, decide_true, Bool.not_true]
    exact mul_pos_of_neg_of_neg h (sub_neg.mpr hf)
  · simp only [h.not_gt, decide_false, Bool.not_false]
    exact mul_pos h (sub_pos.mpr hf)

private theorem comparison_even_opposite_sign {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (P Q : ℝ[X]) {x k : ℝ} (hx : 0 < x) (hk : k ≠ 0)
    (hp : P.eval x ≠ 0) (hq : Q.eval x ≠ 0)
    (he : (evenEnd K (decide (P.eval x < 0))).eval x = -Q.eval x * k)
    (ho : (oddEnd K (decide (Q.eval x < 0))).eval x = P.eval x * k)
    (hc : ofReal ((evenCenter K).eval x) = (ofReal (P.eval x)).reverse) :
    P.eval x * (evenComparison K P Q (!(decide (Q.eval x < 0)))).eval x < 0 := by
  have hselected := (selected_comparison_signs K P Q hp hq hk he ho).1
  have hsum : P.eval x * ((evenEnd K true).eval x + (evenEnd K false).eval x) < 0 := by
    have h := mul_neg_of_sign_reverse hp hc
    rw [evenCenter, eval_C_mul, eval_add] at h
    convert mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) h using 1 <;> ring
  have hgap : (oddEnd K false).eval x < (oddEnd K true).eval x := by
    rw [← sub_pos, eval_oddEnd_sub_oddEnd]
    exact (parity_widths_pos hs hf hx).2
  have hg := selectedOpposite_mul_pos hq (fun o ↦ (oddEnd K o).eval x) hgap
  have hsign := mul_neg_of_pos_of_neg hg hsum
  rw [(opposite_comparison_eval K P Q he ho).1]
  rw [(eval_compare_at_selected_corner K P Q he ho).1] at hselected
  convert add_neg hselected hsign using 1 <;> ring

private theorem comparison_odd_opposite_sign {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (P Q : ℝ[X]) {x k : ℝ} (hx : 0 < x) (hk : k ≠ 0)
    (hp : P.eval x ≠ 0) (hq : Q.eval x ≠ 0)
    (he : (evenEnd K (decide (P.eval x < 0))).eval x = -Q.eval x * k)
    (ho : (oddEnd K (decide (Q.eval x < 0))).eval x = P.eval x * k)
    (hc : ofReal ((oddCenter K).eval x) = (ofReal (Q.eval x)).reverse) :
    Q.eval x * (oddComparison K P Q (!(decide (P.eval x < 0)))).eval x < 0 := by
  have hselected := (selected_comparison_signs K P Q hp hq hk he ho).2
  have hsum : Q.eval x * ((oddEnd K true).eval x + (oddEnd K false).eval x) < 0 := by
    have h := mul_neg_of_sign_reverse hq hc
    rw [oddCenter, eval_C_mul, eval_add] at h
    convert mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) h using 1 <;> ring
  have hgap : (evenEnd K false).eval x < (evenEnd K true).eval x := by
    rw [← sub_pos, eval_evenEnd_sub_evenEnd]
    exact (parity_widths_pos hs hf hx).1
  have hg := selectedOpposite_mul_pos hp (fun e ↦ (evenEnd K e).eval x) hgap
  have hsign := mul_neg_of_pos_of_neg hg hsum
  rw [(opposite_comparison_eval K P Q he ho).2]
  rw [(eval_compare_at_selected_corner K P Q he ho).2] at hselected
  convert add_neg hselected hsign using 1 <;> ring

private theorem selectedComparison_signs {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (P Q : ℝ[X]) {x k : ℝ} (hx : 0 < x) (hk : k ≠ 0)
    (hp : P.eval x ≠ 0) (hq : Q.eval x ≠ 0)
    (he : (evenEnd K (decide (P.eval x < 0))).eval x = -Q.eval x * k)
    (ho : (oddEnd K (decide (Q.eval x < 0))).eval x = P.eval x * k) :
    (∀ o : Bool, o = decide (Q.eval x < 0) ∨
      ofReal ((evenCenter K).eval x) = (ofReal (P.eval x)).reverse →
      ofReal ((evenComparison K P Q o).eval x) = (ofReal (P.eval x)).reverse) ∧
    (∀ e : Bool, e = decide (P.eval x < 0) ∨
      ofReal ((oddCenter K).eval x) = (ofReal (Q.eval x)).reverse →
      ofReal ((oddComparison K P Q e).eval x) = (ofReal (Q.eval x)).reverse) := by
  obtain ⟨ht, hu⟩ := selected_comparison_signs K P Q hp hq hk he ho
  constructor
  · intro o hor
    apply ofReal_eq_reverse_of_mul_neg
    by_cases h : o = decide (Q.eval x < 0)
    · rwa [h]
    · have heq := bool_eq_not_of_ne h
      rw [heq]
      exact comparison_even_opposite_sign hs hf P Q hx hk hp hq he ho (hor.resolve_left h)
  · intro e her
    apply ofReal_eq_reverse_of_mul_neg
    by_cases h : e = decide (P.eval x < 0)
    · rwa [h]
    · have heq := bool_eq_not_of_ne h
      rw [heq]
      exact comparison_odd_opposite_sign hs hf P Q hx hk hp hq he ho (her.resolve_left h)

private theorem ofReal_add_of_same_sign {u v : ℝ} (hu : u ≠ 0)
    (h : ofReal v = ofReal u) : ofReal (u + v) = ofReal u := by
  have hr := agrees_add u v
  rw [h] at hr
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [ofReal_eq_neg.mpr hn] at hr ⊢
    exact hr.resolve_left (by decide)
  · rw [ofReal_eq_pos.mpr hp] at hr ⊢
    exact hr.resolve_left (by decide)

private theorem diagonalComparison_signs {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (P Q : ℝ[X]) {x k : ℝ} (hx : 0 < x) (hp : P.eval x ≠ 0) (hq : Q.eval x ≠ 0)
    (he : (evenEnd K (decide (P.eval x < 0))).eval x = -Q.eval x * k)
    (ho : (oddEnd K (decide (Q.eval x < 0))).eval x = P.eval x * k) :
    let p := ofReal (P.eval x)
    let q := ofReal (Q.eval x)
    (p = q → ofReal ((widthComparison K false).eval x) = p.mul (ofReal k)) ∧
      (p = q.reverse → ofReal ((widthComparison K true).eval x) = p.mul (ofReal k)) := by
  let p := P.eval x
  let q := Q.eval x
  let e := decide (p < 0)
  let o := decide (q < 0)
  let u := (evenWidth K).eval x
  let v := (oddWidth K).eval x
  obtain ⟨hu, hv⟩ := parity_widths_pos hs hf hx
  have hflags :
      (ofReal p = ofReal q → e = o) ∧
        (ofReal p = (ofReal q).reverse → e ≠ o) := by
    rw [ofReal_of_nonzero hp, ofReal_of_nonzero hq]
    change ((if e then neg else pos) = (if o then neg else pos) → e = o) ∧
      ((if e then neg else pos) = (if o then neg else pos).reverse → e ≠ o)
    cases e <;> cases o <;> decide
  have hformula := width_comparison_eval K P Q he ho
  change (widthComparison K (e != o)).eval x =
    k * (u * p + (if e = o then 1 else -1) * v * q) at hformula
  constructor
  · intro h
    have hflag := hflags.1 h
    simp only [hflag, bne_self_eq_false, if_true, one_mul] at hformula
    have hsum : ofReal (u * p + v * q) = ofReal p := by
      apply (ofReal_add_of_same_sign (mul_ne_zero hu.ne' hp) _).trans (ofReal_mul_pos hu)
      rw [ofReal_mul_pos hv, ofReal_mul_pos hu, h]
    rw [hformula, mul_comm k, ofReal_mul, hsum]
  · intro h
    have hflag := hflags.2 h
    have hbeq : (e != o) = true := by simpa using hflag
    rw [hbeq, if_neg hflag] at hformula
    have hvq : ofReal (-1 * v * q) = ofReal p := by
      rw [show (-1 : ℝ) * v * q = -(v * q) by ring, ofReal_neg, ofReal_mul_pos hv, h]
    have hsum : ofReal (u * p + -1 * v * q) = ofReal p := by
      apply (ofReal_add_of_same_sign (mul_ne_zero hu.ne' hp) _).trans (ofReal_mul_pos hu)
      rw [hvq, ofReal_mul_pos hu]
    rw [hformula, mul_comm k, ofReal_mul, hsum]

/-- On every original finite row, each of the seven comparison signs
read by the contact update is valid, including shared source-root rows. -/
theorem FiniteContactWitness.comparison_readout {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    {i : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) (j : Fin 7) :
    let b := numeratorPoly D.weak
    let x := (T.frequency i) ^ 2
    (readComparisonSigns (ofReal ((comparisonEven b).eval x))
      (ofReal ((comparisonOdd b).eval x)) (fun c ↦ ofReal ((sourceAxis K c).eval x))
      (some (ofReal (T.height i))) j).Reads ((comparisonPolynomial K b j).eval x) := by
  let b := numeratorPoly D.weak
  let x := (T.frequency i) ^ 2
  let P := comparisonEven b
  let Q := comparisonOdd b
  let p := P.eval x
  let q := Q.eval x
  let k := if b.coeff 0 = 0 then x * T.height i else T.height i
  have hx : 0 < x := sq_pos_of_pos (T.physical i hi).1
  obtain ⟨hp, hq, hk, _, he, ho⟩ := T.comparison_corner hs hf D hi
  obtain ⟨hT, hU⟩ := selectedComparison_signs hs hf P Q hx hk hp hq he ho
  obtain ⟨hD, hD'⟩ := diagonalComparison_signs hs hf P Q hx hp hq he ho
  have hW := ofReal_eq_reverse_of_mul_neg (symmetric_comparison_sign hs hf P Q hx hk hp hq he ho)
  rw [ofReal_mul] at hW
  have hheight : ofReal k = ofReal (T.height i) := by
    unfold k
    split_ifs
    · exact ofReal_mul_pos hx
    · rfl
  let e := ofReal p
  let o := ofReal q
  let f (c : Fin 6) := ofReal ((sourceAxis K c).eval x)
  change (readComparisonSigns e o f (some (ofReal (T.height i))) j).Reads
    ((comparisonPolynomial K b j).eval x)
  have hbase := comparisonPolynomial_readout K b x j
  change (readComparisonSigns e o f none j).Reads ((comparisonPolynomial K b j).eval x) at hbase
  fin_cases j <;> simp only [readComparisonSigns, Matrix.cons_val_zero',
    Matrix.cons_val_succ'] at hbase ⊢
  · split
    · next h =>
      have hh : o = .pos ∨ f 1 = e.reverse := by simpa only [Bool.or_eq_true, beq_iff_eq] using h
      exact Or.inr (hT false (hh.imp_left fun hpos ↦ by
        have hqpos : 0 < q := ofReal_eq_pos.mp hpos
        simp [q, hqpos.not_gt]))
    · exact hbase
  · split
    · next h =>
      have hh : o = .neg ∨ f 1 = e.reverse := by simpa only [Bool.or_eq_true, beq_iff_eq] using h
      exact Or.inr (hT true (hh.imp_left fun hneg ↦ by
        have hqneg : q < 0 := ofReal_eq_neg.mp hneg
        simp [q, hqneg]))
    · exact hbase
  · split
    · next h =>
      have hh : e = .pos ∨ f 4 = o.reverse := by simpa only [Bool.or_eq_true, beq_iff_eq] using h
      exact Or.inr (hU false (hh.imp_left fun hpos ↦ by
        have hppos : 0 < p := ofReal_eq_pos.mp hpos
        simp [p, hppos.not_gt]))
    · exact hbase
  · split
    · next h =>
      have hh : e = .neg ∨ f 4 = o.reverse := by simpa only [Bool.or_eq_true, beq_iff_eq] using h
      exact Or.inr (hU true (hh.imp_left fun hneg ↦ by
        have hpneg : p < 0 := ofReal_eq_neg.mp hneg
        simp [p, hpneg]))
    · exact hbase
  · exact Or.inr hW
  · split
    · next h =>
      have hh := hD (beq_iff_eq.mp h)
      rw [hheight] at hh
      exact Or.inr hh
    · exact hbase
  · split
    · next h =>
      have hh := hD' (beq_iff_eq.mp h)
      rw [hheight] at hh
      exact Or.inr hh
    · exact hbase

end

end SPR.N7
