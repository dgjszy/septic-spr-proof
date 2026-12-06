import SPR.N7.ProperZeroPositiveSaturation

/-!
# The strict lower-even capacity bound

The contacts in the two middle cells sharing the lower even end
are consecutive. Pole-gap monotonicity forces any four such entries
to be two negative-positive pairs, which saturated quadrature excludes.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

private theorem ProperZeroReference.no_four_consecutive_inner_odd_gap
    {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i)))
    (start : Fin 3)
    (hL : h.poles.odd 0 < (w ⟨start.val, by omega⟩) ^ 2)
    (hR : (w ⟨start.val + 3, by omega⟩) ^ 2 < h.poles.odd 1) : False := by
  let k (i : Fin 4) : Fin 6 := ⟨start.val + i.val, by omega⟩
  let x (i : Fin 4) : ℝ := (w (k i)) ^ 2
  let y (i : Fin 4) : ℝ := l (k i)
  let e := h.poles.even 0
  let f := h.poles.even 1
  let d₀ := h.poles.odd 0
  let d₁ := h.poles.odd 1
  have hr (i : Fin 4) : d₀ < x i ∧ x i < d₁ := by
    have h₀ : k 0 ≤ k i := by change start.val + 0 ≤ start.val + i.val; omega
    have h₃ : k i ≤ k 3 := by change start.val + i.val ≤ start.val + 3; omega
    exact ⟨hL.trans_le (ht.monotone h₀), (ht.monotone h₃).trans_lt hR⟩
  have hmono : StrictMono x := by
    intro i j hij
    exact ht (show k i < k j from Nat.add_lt_add_left hij start.val)
  have hG (i : Fin 4) : (oddAxis c).eval (x i) < 0 := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hr i).1) (sub_neg.mpr (hr i).2)
  have hgap (i : Fin 4) : e < x i :=
    (h.poles.even_before_odd 0 0 (by decide)).trans (hr i).1
  have hneq (i : Fin 4) : x i ≠ f := by
    have hh := (h.contact_corner_axes (ha (k i)) (hw (k i)) (hl (k i))).1
    change (evenAxis c).eval (x i) ≠ 0 at hh
    intro he
    apply hh
    rw [he, h.even_factor, eval_C_mul, eval_nodeProduct, Fin.prod_univ_two]
    change c.coeff 4 * ((f - e) * (f - f)) = 0
    ring
  have hinc (i j : Fin 4) (hij : i < j)
      (hsame : (x i < f ∧ x j < f) ∨ (f < x i ∧ f < x j)) : y i < y j := by
    apply h.height_lt_in_pole_gap (ha (k i)) (ha (k j)) (hw (k i)) (hw (k j))
      (hmono hij) (hl (k i)) (hl (k j))
    · exact ⟨fun h₁ ↦ ((hG i).not_gt h₁).elim, fun h₂ ↦ ((hG j).not_gt h₂).elim⟩
    · intro p
      fin_cases p
      · exact mul_pos (sub_pos.mpr (hgap i)) (sub_pos.mpr (hgap j))
      · rcases hsame with hsame | hsame
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr hsame.1) (sub_neg.mpr hsame.2)
        · exact mul_pos (sub_pos.mpr hsame.1) (sub_pos.mpr hsame.2)
  have hσ (i : Fin 4) : 0 < (-1 : ℝ) ^ start.val * ((-1 : ℝ) ^ i.val * y i) := by
    rw [← mul_assoc, ← pow_add]
    exact hsgn (k i)
  have hs :
      (0 < y 0 ∧ y 1 < 0 ∧ 0 < y 2 ∧ y 3 < 0) ∨
      (y 0 < 0 ∧ 0 < y 1 ∧ y 2 < 0 ∧ 0 < y 3) := by
    rcases neg_one_pow_eq_or (R := ℝ) start.val with hh | hh
    · left
      rw [hh] at hσ
      have h₀ := hσ 0
      have h₁ := hσ 1
      have h₂ := hσ 2
      have h₃ := hσ 3
      norm_num at h₀ h₁ h₂ h₃
      exact ⟨h₀, h₁, h₂, h₃⟩
    · right
      rw [hh] at hσ
      have h₀ := hσ 0
      have h₁ := hσ 1
      have h₂ := hσ 2
      have h₃ := hσ 3
      norm_num at h₀ h₁ h₂ h₃
      exact ⟨h₀, h₁, h₂, h₃⟩
  have hx1 : x 1 < f := by
    rcases lt_or_gt_of_ne (hneq 1) with hh | hh
    · exact hh
    have h₂ := hh.trans (hmono (by decide : (1 : Fin 4) < 2))
    have h₃ := hh.trans (hmono (by decide : (1 : Fin 4) < 3))
    rcases hs with hs | hs
    · have hh := hinc 2 3 (by decide) (Or.inr ⟨h₂, h₃⟩)
      exact (lt_asymm hh (hs.2.2.2.trans hs.2.2.1)).elim
    · have hh := hinc 1 2 (by decide) (Or.inr ⟨hh, h₂⟩)
      exact (lt_asymm hh (hs.2.2.1.trans hs.2.1)).elim
  have hx2 : f < x 2 := by
    rcases lt_or_gt_of_ne (hneq 2) with hh | hh
    · have h₀ := (hmono (by decide : (0 : Fin 4) < 2)).trans hh
      rcases hs with hs | hs
      · have hh := hinc 0 1 (by decide) (Or.inl ⟨h₀, hx1⟩)
        exact (lt_asymm hh (hs.2.1.trans hs.1)).elim
      · have hh := hinc 1 2 (by decide) (Or.inl ⟨hx1, hh⟩)
        exact (lt_asymm hh (hs.2.2.1.trans hs.2.1)).elim
    · exact hh
  have hsign : y 0 < 0 ∧ 0 < y 1 ∧ y 2 < 0 ∧ 0 < y 3 := by
    rcases hs with hs | hs
    · have hh := hinc 0 1 (by decide) (Or.inl ⟨(hmono (by decide)).trans hx1, hx1⟩)
      exact (lt_asymm hh (hs.2.1.trans hs.1)).elim
    · exact hs
  exact h.no_two_lower_even_pairs (a ∘ k) (w ∘ k) y (fun i ↦ ha (k i)) (fun i ↦ hw (k i))
    (fun i ↦ hl (k i))
    ⟨(hr 0).1, hmono (by decide), hx1, hx2, hmono (by decide), (hr 3).2⟩ hsign

/-- The two cells sharing the lower even end contain at most three of the
six actual alternating contacts. -/
theorem ProperZeroReference.lower_even_contact_count_le_three
    {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i))) :
    (Finset.univ.filter fun i : Fin 6 ↦
      h.poles.odd 0 < (w i) ^ 2 ∧ (w i) ^ 2 < h.poles.odd 1).card ≤ 3 := by
  classical
  let S := Finset.univ.filter fun i : Fin 6 ↦
      h.poles.odd 0 < (w i) ^ 2 ∧ (w i) ^ 2 < h.poles.odd 1
  change S.card ≤ 3
  by_contra! hS
  let t (j : Fin 4) : Fin 6 := S.orderEmbOfFin rfl ⟨j.val, by omega⟩
  have ht' : StrictMono t := by
    intro i j hij
    exact (S.orderEmbOfFin rfl).strictMono (show
      (⟨i.val, by omega⟩ : Fin S.card) < ⟨j.val, by omega⟩ from hij)
  have hm (j : Fin 4) : t j ∈ S := S.orderEmbOfFin_mem rfl _
  have h₀₁ : (t 0 : ℕ) < (t 1 : ℕ) := ht' (by decide)
  have h₁₂ : (t 1 : ℕ) < (t 2 : ℕ) := ht' (by decide)
  have h₂₃ : (t 2 : ℕ) < (t 3 : ℕ) := ht' (by decide)
  have h₀₃ : (t 0 : ℕ) + 3 ≤ (t 3 : ℕ) := by omega
  let start : Fin 3 := ⟨(t 0 : ℕ), by have := (t 3).isLt; omega⟩
  have hr₀ := (Finset.mem_filter.mp (hm 0)).2.1
  have hr₃ := (Finset.mem_filter.mp (hm 3)).2.2
  exact h.no_four_consecutive_inner_odd_gap a w l ha hw ht hsgn hl start hr₀
    ((ht.monotone (show (⟨start.val + 3, by omega⟩ : Fin 6) ≤ t 3 from h₀₃)).trans_lt hr₃)

end

end SPR.N7
