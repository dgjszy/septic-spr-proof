import SPR.N7.ProperZeroSpectra
import SPR.General.ResidueMonotonicity

/-!
# Physical pole gaps and their contact heights

The reference of degree five has two even and two odd poles. At every
even pole the normalized even denominator has a strictly negative
residue. Hence the contact heights increase along a fixed even end
inside a pole gap.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- The complete interlaced parity roots of the actual normalized reference. -/
def ProperZeroReference.poles {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c) :
    AxisRoots 5 c :=
  axisRoots (by decide) h.monic h.degree h.hurwitz

theorem ProperZeroReference.even_factor {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c) :
    evenAxis c = C (c.coeff 4) * nodeProduct h.poles.even := by
  have hd : (evenAxis c).natDegree = 2 := by
    rw [evenAxis_degree h.monic h.hurwitz, h.degree]
  have hl : (evenAxis c).leadingCoeff = c.coeff 4 := by
    rw [leadingCoeff, hd, coeff_evenAxis]
    norm_num
  have hf := h.poles.even_factor
  rw [hl] at hf
  exact hf

theorem ProperZeroReference.odd_factor {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c) :
    oddAxis c = nodeProduct h.poles.odd := by
  have hd : (oddAxis c).natDegree = 2 := by
    rw [oddAxis_degree h.monic h.hurwitz (by rw [h.degree]; decide), h.degree]
  have htop : c.coeff 5 = 1 := (congrArg c.coeff h.degree.symm).trans h.monic.leadingCoeff
  have hl : (oddAxis c).leadingCoeff = 1 := by
    rw [leadingCoeff, hd, coeff_oddAxis]
    norm_num [htop]
  have hf := h.poles.odd_factor
  rw [hl, C_1, one_mul] at hf
  exact hf

theorem ProperZeroReference.even_scale_pos {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c) :
    0 < c.coeff 4 :=
  Hurwitz.hurwitz_coeff_pos h.hurwitz (by rw [h.monic.leadingCoeff]; norm_num) 4
    (by rw [h.degree]; decide)

/-- The degree-six coefficient normalizes the even denominator to a monic cubic. -/
def evenPencil (a : ℝ[X]) : ℝ[X] :=
  C (- (a.coeff 6)⁻¹) * evenAxis a

theorem ProperZeroReference.denominator_six_pos {K : Box 7} {a c : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) : 0 < a.coeff 6 :=
  Hurwitz.hurwitz_coeff_pos (h.stable a ha) (by rw [ha.1.leadingCoeff]; norm_num) 6
    (by rw [ha.2.1]; decide)

theorem evenPencil_monic_degree {K : Box 7} {a : ℝ[X]} (hs : K.Stable)
    (ha : K.Contains a) : (evenPencil a).Monic ∧ (evenPencil a).natDegree = 3 := by
  have hd : (evenAxis a).natDegree = 3 := by rw [evenAxis_degree ha.1 (hs a ha), ha.2.1]
  have h6 : 0 < a.coeff 6 :=
    Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 6
      (by rw [ha.2.1]; decide)
  have hl : (evenAxis a).leadingCoeff = -a.coeff 6 := by
    rw [leadingCoeff, hd, coeff_evenAxis]
    norm_num
  have hc : - (a.coeff 6)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h6.ne')
  constructor
  · unfold Monic evenPencil
    rw [leadingCoeff_mul, leadingCoeff_C, hl, neg_mul_neg, inv_mul_cancel₀ h6.ne']
  · exact (natDegree_C_mul_of_isUnit hc.isUnit _).trans hd

private theorem pos_of_product_neg_and_ratio_neg {x y z : ℝ}
    (hp : x * y < 0) (hy : y / z < 0) : 0 < x / z := by
  have hz : z ≠ 0 := by intro h; simp [h] at hy
  have h : (x / z) * (y / z) < 0 := by
    rw [div_mul_div_comm]
    exact div_neg_of_neg_of_pos hp (mul_self_pos.mpr hz)
  rcases mul_neg_iff.mp h with h | h
  · exact h.1
  · exact (h.2.not_gt hy).elim

/-- Every actual even denominator has negative normalized residues at
the two actual reference poles. -/
theorem ProperZeroReference.evenPencil_residue_neg {K : Box 7} {a c : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) (i : Fin (5 / 2)) :
    residue (nodeProduct h.poles.even) (evenPencil a) h.poles.even i < 0 := by
  let e := h.poles.even i
  have heval : (evenAxis c).eval e = 0 := by
    rw [h.even_factor, eval_mul, eval_nodeProduct]
    have hf : ∏ j, (e - h.poles.even j) = 0 := by
      exact Finset.prod_eq_zero (f := fun j ↦ e - h.poles.even j) (Finset.mem_univ i)
        (by change e - e = 0; exact sub_self _)
    rw [hf, mul_zero]
  have hp := h.spectrum_pos_at_axis_root ha (h.poles.even_pos i) (Or.inl heval)
  unfold properZeroSpectrum at hp
  rw [eval_sub, eval_mul, eval_mul, heval, zero_mul, zero_sub] at hp
  have hres := residue_odd_even_neg h.hurwitz (by rw [h.degree]; decide)
    (h.poles.even_pos i) heval
  have hsign : 0 < (evenAxis a).eval e / (evenAxis c).derivative.eval e :=
    pos_of_product_neg_and_ratio_neg
      (by rw [mul_comm]; exact neg_pos.mp hp) hres
  rw [h.even_factor, derivative_C_mul, eval_C_mul] at hsign
  unfold residue evenPencil
  change (C (- (a.coeff 6)⁻¹) * evenAxis a).eval e /
    (nodeProduct h.poles.even).derivative.eval e < 0
  rw [eval_C_mul, mul_div_assoc]
  have ha6 := h.denominator_six_pos ha
  have ht := mul_pos (h.even_scale_pos) hsign
  rw [← mul_div_assoc, mul_div_mul_left _ _ h.even_scale_pos.ne'] at ht
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr ha6)) ht

/-- A contact at either fixed even end reads its physical height as the
value of the associated monic rational pencil times a positive factor. -/
theorem ProperZeroReference.evenPencil_at_contact {K : Box 7} {a c : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {w l : ℝ} (hw : 0 < w)
    (hl : Segment.value a (axis w) = (-l : ℝ) * Segment.value c (axis w)) :
    let x := w ^ 2
    let e := decide (0 < (oddAxis c).eval x)
    let A := parityCorner K e false
    (evenPencil A).eval x / (nodeProduct h.poles.even).eval x =
      (c.coeff 4 / A.coeff 6) * l := by
  dsimp only
  let x := w ^ 2
  let e := decide (0 < (oddAxis c).eval x)
  let A := parityCorner K e false
  obtain ⟨hf, _, he, _, _⟩ := h.contact_corner_axes ha hw hl
  have ha6 := h.denominator_six_pos (parityCorner_mem K e false)
  have hL := (properZero_height_axes hw.ne' hl).1
  have hFc : (evenAxis c).eval x = c.coeff 4 * (nodeProduct h.poles.even).eval x := by
    rw [h.even_factor, eval_C_mul]
  have hne : (nodeProduct h.poles.even).eval x ≠ 0 := by
    intro hz
    exact hf (by rw [hFc, hz, mul_zero])
  change (evenPencil A).eval x / (nodeProduct h.poles.even).eval x =
    (c.coeff 4 / A.coeff 6) * l
  rw [evenPencil, eval_C_mul, evenAxis_parityCorner, ← he, hL, hFc]
  field_simp [hne, ha6.ne']

/-- Within one cell, the selected contacts on the same even end have strictly
increasing heights. The hypotheses refer to the actual poles and box members. -/
theorem ProperZeroReference.height_lt_in_pole_gap {K : Box 7} {a₁ a₂ c : ℝ[X]}
    (h : ProperZeroReference K c) (ha₁ : K.Contains a₁) (ha₂ : K.Contains a₂)
    {w₁ w₂ l₁ l₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (horder : w₁ ^ 2 < w₂ ^ 2)
    (h₁ : Segment.value a₁ (axis w₁) = (-l₁ : ℝ) * Segment.value c (axis w₁))
    (h₂ : Segment.value a₂ (axis w₂) = (-l₂ : ℝ) * Segment.value c (axis w₂))
    (hend : (0 < (oddAxis c).eval (w₁ ^ 2)) ↔ (0 < (oddAxis c).eval (w₂ ^ 2)))
    (hgap : ∀ i, 0 < (w₁ ^ 2 - h.poles.even i) * (w₂ ^ 2 - h.poles.even i)) :
    l₁ < l₂ := by
  let e := decide (0 < (oddAxis c).eval (w₁ ^ 2))
  let A := parityCorner K e false
  have ha := parityCorner_mem K e false
  have he : decide (0 < (oddAxis c).eval (w₂ ^ 2)) = e := by
    simpa only [e, hend]
  have hp₁ := h.evenPencil_at_contact ha₁ hw₁ h₁
  have hp₂ := h.evenPencil_at_contact ha₂ hw₂ h₂
  change (evenPencil A).eval (w₁ ^ 2) / (nodeProduct h.poles.even).eval (w₁ ^ 2) =
    (c.coeff 4 / A.coeff 6) * l₁ at hp₁
  dsimp only at hp₂
  rw [he] at hp₂
  have hW := evenPencil_monic_degree h.stable ha
  have hdeg : (evenPencil A).natDegree = Fintype.card (Fin 2) + 1 := by
    rw [hW.2]
    rfl
  have hlt := eval_ratio_lt_of_negative_residues (ι := Fin 2) h.poles.even_order.injective
    rfl hW.1 hdeg (fun i ↦ h.evenPencil_residue_neg ha i) horder hgap
  rw [hp₁, hp₂] at hlt
  change (c.coeff 4 / A.coeff 6) * l₁ < (c.coeff 4 / A.coeff 6) * l₂ at hlt
  exact lt_of_mul_lt_mul_left hlt (div_nonneg h.even_scale_pos.le (h.denominator_six_pos ha).le)

/-- A sign-changing polynomial has a root inside the interval. -/
theorem exists_root_between {P : ℝ[X]} {x y : ℝ} (hxy : x < y)
    (h : P.eval x * P.eval y < 0) : ∃ t ∈ Ioo x y, P.eval t = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hxy.le
      P.continuous.continuousOn ⟨h.2.le, h.1.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro he; rw [← he] at htz; exact h.1.ne' htz),
      lt_of_le_of_ne ht.2 (by intro he; rw [he] at htz; exact h.2.ne htz)⟩, htz⟩
  · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hxy.le
      P.continuous.continuousOn ⟨h.1.le, h.2.le⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro he; rw [← he] at htz; exact h.1.ne htz),
      lt_of_le_of_ne ht.2 (by intro he; rw [he] at htz; exact h.2.ne' htz)⟩, htz⟩

/-- A normalized physical even end is negative at zero. -/
theorem evenPencil_at_zero_neg {K : Box 7} {a : ℝ[X]} (hs : K.Stable)
    (ha : K.Contains a) : (evenPencil a).eval 0 < 0 := by
  have hp (j : ℕ) (hj : j ≤ 7) : 0 < a.coeff j :=
    Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) j (ha.2.1 ▸ hj)
  have he : (evenAxis a).eval 0 = a.coeff 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_evenAxis]
    norm_num
  rw [evenPencil, eval_C_mul, he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr (hp 6 (by decide)))) (hp 0 (by decide))


end

end SPR.N7
