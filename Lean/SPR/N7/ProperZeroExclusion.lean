import SPR.N7.ProperZeroRemainingCells
import SPR.N7.ProperZeroReciprocal
import SPR.N7.SaturatedPencilLayout
import SPR.N7.ProperZeroContact

/-!
# The seven-degree proper-zero branch is impossible

The two words surviving the original even-end capacities would saturate one
physical odd end. In the reciprocal coordinate their four contacts form,
respectively, the paired and wraparound layouts of the same quadrature.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private theorem reciprocal_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : y⁻¹ < x⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt hx hxy

private theorem ProperZeroReference.cell_axis_signs {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) {x : ℝ}
    (he : x ≠ h.poles.even 0) (hd : x ≠ h.poles.odd 0)
    (hf : x ≠ h.poles.even 1) (hg : x ≠ h.poles.odd 1) :
    let F := (evenAxis c).eval x
    let G := (oddAxis c).eval x
    match (h.cell x).val with
    | 0 => 0 < F ∧ 0 < G
    | 1 => F < 0 ∧ 0 < G
    | 2 => F < 0 ∧ G < 0
    | 3 => 0 < F ∧ G < 0
    | _ => 0 < F ∧ 0 < G := by
  dsimp only
  let e := h.poles.even 0
  let d := h.poles.odd 0
  let f := h.poles.even 1
  let g := h.poles.odd 1
  have hed : e < d := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d < f := h.poles.odd_before_even 0 1 (by decide)
  have hfg : f < g := h.poles.even_before_odd 1 1 (by decide)
  have hpos := h.even_scale_pos
  have hcell := h.cell_position he hd hf hg
  rw [h.even_eval_factored, h.odd_eval_factored]
  generalize hindex : h.cell x = i at hcell ⊢
  fin_cases i
  · change x < e at hcell
    exact ⟨mul_pos hpos (mul_pos_of_neg_of_neg (by linarith) (by linarith)),
      mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  · change e < x ∧ x < d at hcell
    obtain ⟨h₁, h₂⟩ := hcell
    exact ⟨mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith)),
      mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  · change d < x ∧ x < f at hcell
    obtain ⟨h₁, h₂⟩ := hcell
    exact ⟨mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (by linarith) (by linarith)),
      mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  · change f < x ∧ x < g at hcell
    obtain ⟨h₁, h₂⟩ := hcell
    exact ⟨mul_pos hpos (mul_pos (by linarith) (by linarith)),
      mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  · change g < x at hcell
    exact ⟨mul_pos hpos (mul_pos (by linarith) (by linarith)),
      mul_pos (by linarith) (by linarith)⟩

/-- An actual weak reference of the form `s * c` cannot have six positive
contacts in increasing order with alternating heights starting positive. -/
theorem ProperZeroReference.no_six_contacts {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hlsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i))) :
    False := by
  let x (i : Fin 6) := (w i) ^ 2
  let s (i : Fin 6) := h.cell (x i)
  let e := h.poles.even 0
  let d := h.poles.odd 0
  let f := h.poles.even 1
  let g := h.poles.odd 1
  let F (t : ℝ) := (evenAxis c).eval t
  let G (t : ℝ) := (oddAxis c).eval t
  have hx (i : Fin 6) : 0 < x i := sq_pos_of_pos (hw i)
  have hord (i j : Fin 6) (hij : i < j) : (x j)⁻¹ < (x i)⁻¹ :=
    reciprocal_lt (hx i) (ht hij)
  have hd : 0 < d := h.poles.odd_pos 0
  have hg : 0 < g := h.poles.odd_pos 1
  have hed : e < d := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d < f := h.poles.odd_before_even 0 1 (by decide)
  have hfg : f < g := h.poles.even_before_odd 1 1 (by decide)
  have havoid (i : Fin 6) := h.contact_avoids_poles (ha i) (hw i) (hl i)
  have hpos (i : Fin 6) : match (s i).val with
      | 0 => x i < e
      | 1 => e < x i ∧ x i < d
      | 2 => d < x i ∧ x i < f
      | 3 => f < x i ∧ x i < g
      | _ => g < x i :=
    h.cell_position (havoid i).1 (havoid i).2.1 (havoid i).2.2.1 (havoid i).2.2.2
  have hsign (i : Fin 6) : match (s i).val with
      | 0 => 0 < F (x i) ∧ 0 < G (x i)
      | 1 => F (x i) < 0 ∧ 0 < G (x i)
      | 2 => F (x i) < 0 ∧ G (x i) < 0
      | 3 => 0 < F (x i) ∧ G (x i) < 0
      | _ => 0 < F (x i) ∧ 0 < G (x i) :=
    h.cell_axis_signs (havoid i).1 (havoid i).2.1 (havoid i).2.2.1 (havoid i).2.2.2
  have hheight : 0 < l 0 ∧ l 1 < 0 ∧ 0 < l 2 ∧ l 3 < 0 ∧ 0 < l 4 ∧ l 5 < 0 := by
    have h₀ := hlsgn 0
    have h₁ := hlsgn 1
    have h₂ := hlsgn 2
    have h₃ := hlsgn 3
    have h₄ := hlsgn 4
    have h₅ := hlsgn 5
    norm_num at h₀ h₁ h₂ h₃ h₄ h₅
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
  have hzero (i : Fin 6) (E O : Bool)
      (hE : decide (0 < G (x i)) = E) (hO : decide (F (x i) < 0) = O) :
      (reciprocalSpectrum c (parityCorner K E O)).eval (x i)⁻¹ = 0 := by
    have hcorner := (h.contact_corner_axes (ha i) (hw i) (hl i)).2.2.2.2
    change (properZeroSpectrum c (parityCorner K (decide (0 < G (x i)))
      (decide (F (x i) < 0)))).eval (x i) = 0 at hcorner
    rw [hE, hO] at hcorner
    rw [h.reciprocalSpectrum_eval (parityCorner_mem K E O) (hx i).ne', hcorner, mul_zero]
  have hread (i : Fin 6) (E O : Bool) (hO : decide (F (x i) < 0) = O) :
      (reciprocalPencil (parityCorner K E O)).eval (x i)⁻¹ =
        (((parityCorner K E O).coeff 1)⁻¹ * ((x i)⁻¹ ^ 3)) * (-l i * G (x i)) := by
    apply h.reciprocalPencil_at_contact (ha i) (parityCorner_mem K E O) (hw i) (hl i)
    change oddAxis (parityCorner K E O) =
      oddAxis (parityCorner K false (decide (F (x i) < 0)))
    rw [hO, oddAxis_parityCorner, oddAxis_parityCorner]
  have hscale (i : Fin 6) (E O : Bool) :
      0 < ((parityCorner K E O).coeff 1)⁻¹ * ((x i)⁻¹ ^ 3) :=
    mul_pos (inv_pos.mpr (h.denominator_one_pos (parityCorner_mem K E O)))
      (pow_pos (inv_pos.mpr (hx i)) _)
  have hDnegative (i : Fin 6) (hF : 0 < F (x i)) :
      (reciprocalOther c).eval (x i)⁻¹ < 0 := by
    rw [h.reciprocalOther_eval (hx i).ne']
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr h.coeff_zero_pos))
      (mul_pos (pow_pos (inv_pos.mpr (hx i)) _) hF)
  have hDpositive (i : Fin 6) (hF : F (x i) < 0) :
      0 < (reciprocalOther c).eval (x i)⁻¹ := by
    rw [h.reciprocalOther_eval (hx i).ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr h.coeff_zero_pos))
      (mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (hx i)) _) hF)
  have hword := h.remaining_contact_cell_words a w l ha hw ht hlsgn hl
  change s = _ ∨ s = _ at hword
  rcases hword with hword | hword
  · -- Old contacts 4, 3, 2, 1 become the two pairs at the reciprocal lower end.
    have hpos₄ := hpos 4
    rw [hword] at hpos₄
    change d < x 4 ∧ x 4 < f at hpos₄
    have hs₁ := hsign 1
    have hs₂ := hsign 2
    have hs₃ := hsign 3
    have hs₄ := hsign 4
    rw [hword] at hs₁ hs₂ hs₃ hs₄
    change F (x 1) < 0 ∧ 0 < G (x 1) at hs₁
    change F (x 2) < 0 ∧ 0 < G (x 2) at hs₂
    change F (x 3) < 0 ∧ G (x 3) < 0 at hs₃
    change F (x 4) < 0 ∧ G (x 4) < 0 at hs₄
    let A := parityCorner K false true
    let B := parityCorner K true true
    have hA : K.Contains A := parityCorner_mem K false true
    have hB : K.Contains B := parityCorner_mem K true true
    have hab : oddAxis A = oddAxis B := by
      simp only [A, B, oddAxis_parityCorner]
    have hdata := h.reciprocal_data hA hB hab
    obtain ⟨hm, hdeg, h0⟩ := h.reciprocalPencil_properties hB
    have hgF : 0 < F g := by
      change 0 < (evenAxis c).eval g
      rw [h.even_eval_factored]
      exact mul_pos h.even_scale_pos (mul_pos
        (sub_pos.mpr (hed.trans (hdf.trans hfg))) (sub_pos.mpr hfg))
    have hgG : (oddAxis c).eval g = 0 := by rw [h.odd_eval_factored]; simp [g]
    have hgSpec := h.spectrum_pos_at_axis_root hB hg (Or.inr hgG)
    simp only [properZeroSpectrum, eval_sub, eval_mul, hgG, zero_mul, sub_zero] at hgSpec
    have hWe : 0 < (reciprocalPencil B).eval g⁻¹ := by
      rw [reciprocalPencil_eval hB hg.ne']
      exact mul_pos (inv_pos.mpr (h.denominator_one_pos hB))
        (mul_pos (pow_pos (inv_pos.mpr hg) _) (pos_of_mul_pos_right hgSpec hgF.le))
    have hWa : 0 < (reciprocalPencil B).eval (x 4)⁻¹ := by
      rw [hread 4 true true (decide_eq_true hs₄.1)]
      exact mul_pos (hscale 4 true true)
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hheight.2.2.2.2.1) hs₄.2)
    have hWb : (reciprocalPencil B).eval (x 3)⁻¹ < 0 := by
      rw [hread 3 true true (decide_eq_true hs₃.1)]
      exact mul_neg_of_pos_of_neg (hscale 3 true true)
        (mul_neg_of_pos_of_neg (neg_pos.mpr hheight.2.2.2.1) hs₃.2)
    have hWc : (reciprocalPencil B).eval (x 2)⁻¹ < 0 := by
      rw [hread 2 true true (decide_eq_true hs₂.1)]
      exact mul_neg_of_pos_of_neg (hscale 2 true true)
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hheight.2.2.1) hs₂.2)
    have hWd : 0 < (reciprocalPencil B).eval (x 1)⁻¹ := by
      rw [hread 1 true true (decide_eq_true hs₁.1)]
      exact mul_pos (hscale 1 true true) (mul_pos (neg_pos.mpr hheight.2.1) hs₁.2)
    have hpos₃ := hpos 3
    have hpos₂ := hpos 2
    rw [hword] at hpos₃ hpos₂
    change d < x 3 ∧ x 3 < f at hpos₃
    change e < x 2 ∧ x 2 < d at hpos₂
    exact hdata.no_paired_layout hm hdeg (inv_pos.mpr hg)
      (reciprocal_lt (hx 4) (hpos₄.2.trans hfg)) (hord 3 4 (by decide))
      (reciprocal_lt hd hpos₃.1) (reciprocal_lt (hx 2) hpos₂.2) (hord 1 2 (by decide))
      h0 hWe hWa hWb hWc hWd (hDpositive 4 hs₄.1) (hDpositive 1 hs₁.1)
      (hzero 4 false true (decide_eq_false_iff_not.mpr hs₄.2.not_gt) (decide_eq_true hs₄.1))
      (hzero 3 false true (decide_eq_false_iff_not.mpr hs₃.2.not_gt) (decide_eq_true hs₃.1))
      (hzero 2 true true (decide_eq_true hs₂.2) (decide_eq_true hs₂.1))
      (hzero 1 true true (decide_eq_true hs₁.2) (decide_eq_true hs₁.1))
  · -- Old contacts 5, 4, 3, 0 form the reciprocal wraparound layout.
    have hpos₀ := hpos 0
    have hpos₃ := hpos 3
    have hpos₄ := hpos 4
    have hpos₅ := hpos 5
    rw [hword] at hpos₀ hpos₃ hpos₄ hpos₅
    change x 0 < e at hpos₀
    change f < x 3 ∧ x 3 < g at hpos₃
    change f < x 4 ∧ x 4 < g at hpos₄
    change g < x 5 at hpos₅
    have hs₀ := hsign 0
    have hs₃ := hsign 3
    have hs₄ := hsign 4
    have hs₅ := hsign 5
    rw [hword] at hs₀ hs₃ hs₄ hs₅
    change 0 < F (x 0) ∧ 0 < G (x 0) at hs₀
    change 0 < F (x 3) ∧ G (x 3) < 0 at hs₃
    change 0 < F (x 4) ∧ G (x 4) < 0 at hs₄
    change 0 < F (x 5) ∧ 0 < G (x 5) at hs₅
    let A := parityCorner K false false
    let B := parityCorner K true false
    have hA : K.Contains A := parityCorner_mem K false false
    have hB : K.Contains B := parityCorner_mem K true false
    have hab : oddAxis A = oddAxis B := by
      simp only [A, B, oddAxis_parityCorner]
    have hdata := h.reciprocal_data hA hB hab
    obtain ⟨hm, hdeg, h0⟩ := h.reciprocalPencil_properties hB
    have hWa : 0 < (reciprocalPencil B).eval (x 5)⁻¹ := by
      rw [hread 5 true false (decide_eq_false_iff_not.mpr hs₅.1.not_gt)]
      exact mul_pos (hscale 5 true false) (mul_pos (neg_pos.mpr hheight.2.2.2.2.2) hs₅.2)
    have hWb : 0 < (reciprocalPencil B).eval (x 4)⁻¹ := by
      rw [hread 4 true false (decide_eq_false_iff_not.mpr hs₄.1.not_gt)]
      exact mul_pos (hscale 4 true false)
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hheight.2.2.2.2.1) hs₄.2)
    have hWc : (reciprocalPencil B).eval (x 3)⁻¹ < 0 := by
      rw [hread 3 true false (decide_eq_false_iff_not.mpr hs₃.1.not_gt)]
      exact mul_neg_of_pos_of_neg (hscale 3 true false)
        (mul_neg_of_pos_of_neg (neg_pos.mpr hheight.2.2.2.1) hs₃.2)
    have hWd : (reciprocalPencil B).eval (x 0)⁻¹ < 0 := by
      rw [hread 0 true false (decide_eq_false_iff_not.mpr hs₀.1.not_gt)]
      exact mul_neg_of_pos_of_neg (hscale 0 true false)
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hheight.1) hs₀.2)
    exact hdata.no_wrapped_layout hm hdeg (inv_pos.mpr (hx 5)) (reciprocal_lt hg hpos₅)
      (reciprocal_lt (hx 4) hpos₄.2) (hord 3 4 (by decide))
      (reciprocal_lt hd (hdf.trans hpos₃.1)) (reciprocal_lt (hx 0) (hpos₀.trans hed))
      h0 hWa hWb hWc hWd (hDnegative 3 hs₃.1) (hDnegative 0 hs₀.1)
      (hzero 5 true false (decide_eq_true hs₅.2) (decide_eq_false_iff_not.mpr hs₅.1.not_gt))
      (hzero 4 false false (decide_eq_false_iff_not.mpr hs₄.2.not_gt)
        (decide_eq_false_iff_not.mpr hs₄.1.not_gt))
      (hzero 3 false false (decide_eq_false_iff_not.mpr hs₃.2.not_gt)
        (decide_eq_false_iff_not.mpr hs₃.1.not_gt))
      (hzero 0 true false (decide_eq_true hs₀.2) (decide_eq_false_iff_not.mpr hs₀.1.not_gt))

/-- A genuine failed seven-degree box cannot have a degree-six weak numerator
with zero constant coefficient in its contact certificate. -/
theorem weakReference_properZero_impossible {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (h₆ : (numeratorPoly D.weak).natDegree = 6)
    (h₀ : (numeratorPoly D.weak).coeff 0 = 0) : False := by
  obtain ⟨c, _, hc, hd, hh, _, _, hw, a, w, _, l, _, _, ht, _, _, hrows, _⟩ :=
    exists_properZero_contact_setup hs hf D h₆ h₀
  let reference : ProperZeroReference K c := ⟨hs, hf, hc, hd, hh, hw⟩
  exact reference.no_six_contacts a w l (fun i ↦ (hrows i).1) (fun i ↦ (hrows i).2.1)
    ht (fun i ↦ (hrows i).2.2.2.1) (fun i ↦ (hrows i).2.2.2.2)

end

end SPR.N7
