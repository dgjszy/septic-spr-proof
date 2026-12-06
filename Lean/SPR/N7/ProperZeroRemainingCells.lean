import SPR.N7.ProperZeroOddBalance

/-!
# The two remaining six-contact words

Once both physical even ends have capacity three, the five ordered
reference-root cells leave two possible contact words. Their positions
are expressed using the actual four strictly interlaced poles.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The index of a squared-frequency cell in the increasing root order. -/
def ProperZeroReference.cell {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (x : ℝ) : Fin 5 :=
  if x < h.poles.even 0 then 0
  else if x < h.poles.odd 0 then 1
  else if x < h.poles.even 1 then 2
  else if x < h.poles.odd 1 then 3
  else 4

/-- Exact open cell positions when the squared frequency avoids the four poles. -/
theorem ProperZeroReference.cell_position {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) {x : ℝ}
    (he : x ≠ h.poles.even 0) (hd : x ≠ h.poles.odd 0)
    (hf : x ≠ h.poles.even 1) (hg : x ≠ h.poles.odd 1) :
    match (h.cell x).val with
    | 0 => x < h.poles.even 0
    | 1 => h.poles.even 0 < x ∧ x < h.poles.odd 0
    | 2 => h.poles.odd 0 < x ∧ x < h.poles.even 1
    | 3 => h.poles.even 1 < x ∧ x < h.poles.odd 1
    | _ => h.poles.odd 1 < x := by
  unfold cell
  split_ifs with h₀ h₁ h₂ h₃
  · exact h₀
  · exact ⟨lt_of_le_of_ne (le_of_not_gt h₀) he.symm, h₁⟩
  · exact ⟨lt_of_le_of_ne (le_of_not_gt h₁) hd.symm, h₂⟩
  · exact ⟨lt_of_le_of_ne (le_of_not_gt h₂) hf.symm, h₃⟩
  · exact lt_of_le_of_ne (le_of_not_gt h₃) hg.symm

theorem ProperZeroReference.cell_monotone {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) : Monotone h.cell := by
  intro x y hxy
  unfold cell
  split_ifs <;> first | decide | (exfalso; linarith)

private theorem ProperZeroReference.side_of_same_cell {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) {x y : ℝ} (hxy : h.cell x = h.cell y)
    (hx : x ≠ h.poles.even 0 ∧ x ≠ h.poles.odd 0 ∧
      x ≠ h.poles.even 1 ∧ x ≠ h.poles.odd 1)
    (hy : y ≠ h.poles.even 0 ∧ y ≠ h.poles.odd 0 ∧
      y ≠ h.poles.even 1 ∧ y ≠ h.poles.odd 1) :
    ((0 < (oddAxis c).eval x) ↔ (0 < (oddAxis c).eval y)) ∧
    ∀ i, 0 < (x - h.poles.even i) * (y - h.poles.even i) := by
  let e := h.poles.even 0
  let d := h.poles.odd 0
  let f := h.poles.even 1
  let g := h.poles.odd 1
  have hed : e < d := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d < f := h.poles.odd_before_even 0 1 (by decide)
  have hfg : f < g := h.poles.even_before_odd 1 1 (by decide)
  have hef := hed.trans hdf
  have hdg := hdf.trans hfg
  have hc₀ := h.cell_position hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hc₁ := h.cell_position hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  have hG (t : ℝ) : (oddAxis c).eval t = (t - d) * (t - g) := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
  rw [hG, hG]
  rw [hxy] at hc₀
  generalize hcell : h.cell y = k at hc₀ hc₁
  fin_cases k
  · change x < e at hc₀
    change y < e at hc₁
    refine ⟨⟨fun _ ↦ mul_pos_of_neg_of_neg (sub_neg.mpr (hc₁.trans hed))
        (sub_neg.mpr (hc₁.trans (hed.trans hdg))),
      fun _ ↦ mul_pos_of_neg_of_neg (sub_neg.mpr (hc₀.trans hed))
        (sub_neg.mpr (hc₀.trans (hed.trans hdg)))⟩, ?_⟩
    intro i
    fin_cases i
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hc₀) (sub_neg.mpr hc₁)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hc₀.trans hef)) (sub_neg.mpr (hc₁.trans hef))
  · change e < x ∧ x < d at hc₀
    change e < y ∧ y < d at hc₁
    refine ⟨⟨fun _ ↦ mul_pos_of_neg_of_neg (sub_neg.mpr hc₁.2)
        (sub_neg.mpr (hc₁.2.trans hdg)),
      fun _ ↦ mul_pos_of_neg_of_neg (sub_neg.mpr hc₀.2)
        (sub_neg.mpr (hc₀.2.trans hdg))⟩, ?_⟩
    intro i
    fin_cases i
    · exact mul_pos (sub_pos.mpr hc₀.1) (sub_pos.mpr hc₁.1)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hc₀.2.trans hdf)) (sub_neg.mpr (hc₁.2.trans hdf))
  · change d < x ∧ x < f at hc₀
    change d < y ∧ y < f at hc₁
    have hx' := mul_neg_of_pos_of_neg (sub_pos.mpr hc₀.1) (sub_neg.mpr (hc₀.2.trans hfg))
    have hy' := mul_neg_of_pos_of_neg (sub_pos.mpr hc₁.1) (sub_neg.mpr (hc₁.2.trans hfg))
    refine ⟨⟨fun hz ↦ (hx'.not_gt hz).elim, fun hz ↦ (hy'.not_gt hz).elim⟩, ?_⟩
    intro i
    fin_cases i
    · exact mul_pos (sub_pos.mpr (hed.trans hc₀.1)) (sub_pos.mpr (hed.trans hc₁.1))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hc₀.2) (sub_neg.mpr hc₁.2)
  · change f < x ∧ x < g at hc₀
    change f < y ∧ y < g at hc₁
    have hx' := mul_neg_of_pos_of_neg (sub_pos.mpr (hdf.trans hc₀.1)) (sub_neg.mpr hc₀.2)
    have hy' := mul_neg_of_pos_of_neg (sub_pos.mpr (hdf.trans hc₁.1)) (sub_neg.mpr hc₁.2)
    refine ⟨⟨fun hz ↦ (hx'.not_gt hz).elim, fun hz ↦ (hy'.not_gt hz).elim⟩, ?_⟩
    intro i
    fin_cases i
    · exact mul_pos (sub_pos.mpr (hef.trans hc₀.1)) (sub_pos.mpr (hef.trans hc₁.1))
    · exact mul_pos (sub_pos.mpr hc₀.1) (sub_pos.mpr hc₁.1)
  · change g < x at hc₀
    change g < y at hc₁
    refine ⟨⟨fun _ ↦ mul_pos (sub_pos.mpr (hdg.trans hc₁)) (sub_pos.mpr hc₁),
      fun _ ↦ mul_pos (sub_pos.mpr (hdg.trans hc₀)) (sub_pos.mpr hc₀)⟩, ?_⟩
    intro i
    fin_cases i
    · exact mul_pos (sub_pos.mpr (hef.trans (hfg.trans hc₀)))
        (sub_pos.mpr (hef.trans (hfg.trans hc₁)))
    · exact mul_pos (sub_pos.mpr (hfg.trans hc₀)) (sub_pos.mpr (hfg.trans hc₁))

private theorem ProperZeroReference.odd_negative_iff_cell {K : Box 7} {c : ℝ[X]}
    (h : ProperZeroReference K c) {x : ℝ}
    (hx : x ≠ h.poles.even 0 ∧ x ≠ h.poles.odd 0 ∧
      x ≠ h.poles.even 1 ∧ x ≠ h.poles.odd 1) :
    (oddAxis c).eval x < 0 ↔ h.cell x = 2 ∨ h.cell x = 3 := by
  let e := h.poles.even 0
  let d := h.poles.odd 0
  let f := h.poles.even 1
  let g := h.poles.odd 1
  have hed : e < d := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d < f := h.poles.odd_before_even 0 1 (by decide)
  have hfg : f < g := h.poles.even_before_odd 1 1 (by decide)
  have hdg := hdf.trans hfg
  have hc₀ := h.cell_position hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
  change (x - d) * (x - g) < 0 ↔ _
  generalize hcell : h.cell x = k at hc₀ ⊢
  fin_cases k
  · change x < e at hc₀
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr (hc₀.trans hed))
      (sub_neg.mpr (hc₀.trans (hed.trans hdg)))
    refine ⟨fun hn ↦ (hp.not_gt hn).elim, ?_⟩
    intro hn
    rcases hn with hh | hh
    · exact ((by decide : (0 : Fin 5) ≠ 2) hh).elim
    · exact ((by decide : (0 : Fin 5) ≠ 3) hh).elim
  · change e < x ∧ x < d at hc₀
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hc₀.2) (sub_neg.mpr (hc₀.2.trans hdg))
    refine ⟨fun hn ↦ (hp.not_gt hn).elim, ?_⟩
    intro hn
    rcases hn with hh | hh
    · exact ((by decide : (1 : Fin 5) ≠ 2) hh).elim
    · exact ((by decide : (1 : Fin 5) ≠ 3) hh).elim
  · change d < x ∧ x < f at hc₀
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hc₀.1)
      (sub_neg.mpr (hc₀.2.trans hfg))⟩
  · change f < x ∧ x < g at hc₀
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ mul_neg_of_pos_of_neg (sub_pos.mpr (hdf.trans hc₀.1))
      (sub_neg.mpr hc₀.2)⟩
  · change g < x at hc₀
    have hp := mul_pos (sub_pos.mpr (hdg.trans hc₀)) (sub_pos.mpr hc₀)
    refine ⟨fun hn ↦ (hp.not_gt hn).elim, ?_⟩
    intro hn
    rcases hn with hh | hh
    · exact ((by decide : (4 : Fin 5) ≠ 2) hh).elim
    · exact ((by decide : (4 : Fin 5) ≠ 3) hh).elim

private theorem six_word (s₀ s₁ s₂ s₃ s₄ s₅ : Fin 5)
    (h01 : s₀ < s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ < s₃) (h34 : s₃ ≤ s₄) (h45 : s₄ < s₅)
    (hcount : (Finset.univ.filter fun i : Fin 6 ↦
      (![s₀, s₁, s₂, s₃, s₄, s₅] : Fin 6 → Fin 5) i = 2 ∨
      (![s₀, s₁, s₂, s₃, s₄, s₅] : Fin 6 → Fin 5) i = 3).card = 3) :
    (s₀ = 0 ∧ s₁ = 1 ∧ s₂ = 1 ∧ s₃ = 2 ∧ s₄ = 2 ∧ s₅ = 3) ∨
      (s₀ = 0 ∧ s₁ = 1 ∧ s₂ = 2 ∧ s₃ = 3 ∧ s₄ = 3 ∧ s₅ = 4) := by
  -- Each of the six cells contributes either zero or one to the negative-odd count.
  have hnegative (s : Fin 5) : s = 2 ∨ s = 3 ↔ s.val = 2 ∨ s.val = 3 := by
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  simp only [Fin.card_filter_univ_succ', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, add_zero, hnegative] at hcount
  change s₀.val < s₁.val at h01
  change s₁.val ≤ s₂.val at h12
  change s₂.val < s₃.val at h23
  change s₃.val ≤ s₄.val at h34
  change s₄.val < s₅.val at h45
  have h₀ : ¬ (s₀.val = 2 ∨ s₀.val = 3) := by omega
  have h₁ : ¬ s₁.val = 3 := by omega
  have h₂ : ¬ s₂.val = 3 := by omega
  have h₃ : s₃.val = 2 ∨ s₃.val = 3 := by omega
  have h₄ : s₄.val = 2 ∨ s₄.val = 3 := by omega
  have h₅ : ¬ s₅.val = 2 := by omega
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, false_or, or_false, if_false, if_true,
    zero_add] at hcount
  suffices (s₀.val = 0 ∧ s₁.val = 1 ∧ s₂.val = 1 ∧ s₃.val = 2 ∧ s₄.val = 2 ∧ s₅.val = 3) ∨
      (s₀.val = 0 ∧ s₁.val = 1 ∧ s₂.val = 2 ∧ s₃.val = 3 ∧ s₄.val = 3 ∧ s₅.val = 4) by
    rcases this with ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
    · exact Or.inl ⟨Fin.ext h₀, Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₄, Fin.ext h₅⟩
    · exact Or.inr ⟨Fin.ext h₀, Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₄, Fin.ext h₅⟩
  split_ifs at hcount <;> omega

/-- At a positive contact none of the reference parity roots is present. -/
theorem ProperZeroReference.contact_avoids_poles {K : Box 7} {c a : ℝ[X]}
    (h : ProperZeroReference K c) (ha : K.Contains a) {w l : ℝ} (hw : 0 < w)
    (hl : Segment.value a (axis w) = (-l : ℝ) * Segment.value c (axis w)) :
    w ^ 2 ≠ h.poles.even 0 ∧ w ^ 2 ≠ h.poles.odd 0 ∧
      w ^ 2 ≠ h.poles.even 1 ∧ w ^ 2 ≠ h.poles.odd 1 := by
  obtain ⟨hF, hG, _, _, _⟩ := h.contact_corner_axes ha hw hl
  change (evenAxis c).eval (w ^ 2) ≠ 0 at hF
  change (oddAxis c).eval (w ^ 2) ≠ 0 at hG
  have hE (j : Fin (5 / 2)) : w ^ 2 ≠ h.poles.even j := by
    intro he
    apply hF
    rw [he, h.even_factor, eval_mul, eval_nodeProduct]
    have hp : ∏ k, (h.poles.even j - h.poles.even k) = 0 :=
      Finset.prod_eq_zero (f := fun k ↦ h.poles.even j - h.poles.even k)
        (Finset.mem_univ j) (sub_self _)
    rw [hp, mul_zero]
  have hO (j : Fin ((5 - 1) / 2)) : w ^ 2 ≠ h.poles.odd j := by
    intro he
    apply hG
    rw [he, h.odd_factor, eval_nodeProduct]
    exact Finset.prod_eq_zero (f := fun k ↦ h.poles.odd j - h.poles.odd k)
      (Finset.mem_univ j) (sub_self _)
  exact ⟨hE 0, hO 0, hE 1, hO 1⟩

/-- On the original six alternating contacts, only the two listed ordered
physical cell words survive the strict even-end capacities. -/
theorem ProperZeroReference.remaining_contact_cell_words
    {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i))) :
    (fun i : Fin 6 ↦ h.cell ((w i) ^ 2)) = ![0, 1, 1, 2, 2, 3] ∨
      (fun i : Fin 6 ↦ h.cell ((w i) ^ 2)) = ![0, 1, 2, 3, 3, 4] := by
  classical
  let x (i : Fin 6) := (w i) ^ 2
  let s (i : Fin 6) := h.cell (x i)
  have hs : Monotone s := h.cell_monotone.comp ht.monotone
  have havoid (i : Fin 6) := h.contact_avoids_poles (ha i) (hw i) (hl i)
  have hstrict (i j : Fin 6) (hij : i < j) (hpos : 0 < l i) (hneg : l j < 0) : s i < s j := by
    apply lt_of_le_of_ne (hs hij.le)
    intro he
    obtain ⟨hG, hgap⟩ := h.side_of_same_cell he (havoid i) (havoid j)
    exact ((h.height_lt_in_pole_gap (ha i) (ha j) (hw i) (hw j)
      (ht hij) (hl i) (hl j) hG hgap).trans hneg).not_gt hpos
  have hcount := (h.odd_sign_counts_eq_three a w l ha hw ht hsgn hl).1
  have hc (i : Fin 6) : (oddAxis c).eval (x i) < 0 ↔ s i = 2 ∨ s i = 3 :=
    h.odd_negative_iff_cell (havoid i)
  have heq : (Finset.univ.filter fun i : Fin 6 ↦ s i = 2 ∨ s i = 3).card = 3 := by
    change (Finset.univ.filter fun i : Fin 6 ↦ (oddAxis c).eval (x i) < 0).card = 3 at hcount
    simpa only [hc] using hcount
  have h₀ := hsgn 0
  have h₁ := hsgn 1
  have h₂ := hsgn 2
  have h₃ := hsgn 3
  have h₄ := hsgn 4
  have h₅ := hsgn 5
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  have hvec : (![s 0, s 1, s 2, s 3, s 4, s 5] : Fin 6 → Fin 5) = s := by
    funext i
    fin_cases i <;> rfl
  rw [← hvec] at heq
  rcases six_word (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
    (hstrict 0 1 (by decide) h₀ h₁) (hs (by decide : (1 : Fin 6) ≤ 2))
    (hstrict 2 3 (by decide) h₂ h₃) (hs (by decide : (3 : Fin 6) ≤ 4))
    (hstrict 4 5 (by decide) h₄ h₅) heq with hw | hw
  · left
    change s = _
    funext i
    fin_cases i
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2.1
    · exact hw.2.2.2.2.1
    · exact hw.2.2.2.2.2
  · right
    change s = _
    funext i
    fin_cases i
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2.1
    · exact hw.2.2.2.2.1
    · exact hw.2.2.2.2.2

end

end SPR.N7
