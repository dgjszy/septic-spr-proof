import SPR.N7.ProperZeroLowerCount
import SPR.N7.ProperZeroUpperCount

/-!
# Exact balance of the odd signs in the six-contact branch

The two strict physical even-end capacities force three of the
six ordered contacts on each side of the odd reference sign test.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- A proper-zero branch with six actual alternating contacts must have
exactly three negative and three positive odd reference axis values. -/
theorem ProperZeroReference.odd_sign_counts_eq_three
    {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i))) :
    (Finset.univ.filter fun i : Fin 6 ↦ (oddAxis c).eval ((w i) ^ 2) < 0).card = 3 ∧
      (Finset.univ.filter fun i : Fin 6 ↦ 0 < (oddAxis c).eval ((w i) ^ 2)).card = 3 := by
  classical
  let x (i : Fin 6) := (w i) ^ 2
  let d₀ := h.poles.odd 0
  let d₁ := h.poles.odd 1
  have hdd : d₀ < d₁ := h.poles.odd_order (by decide)
  have hG (i : Fin 6) : (oddAxis c).eval (x i) = (x i - d₀) * (x i - d₁) := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
  have hne (i : Fin 6) : (oddAxis c).eval (x i) ≠ 0 :=
    (h.contact_corner_axes (ha i) (hw i) (hl i)).2.1
  have hneg (i : Fin 6) : (oddAxis c).eval (x i) < 0 ↔ d₀ < x i ∧ x i < d₁ := by
    rw [hG, mul_neg_iff]
    constructor
    · rintro (hs | hs)
      · exact ⟨sub_pos.mp hs.1, sub_neg.mp hs.2⟩
      · exact (lt_asymm hdd ((sub_pos.mp hs.2).trans (sub_neg.mp hs.1))).elim
    · intro hs
      exact Or.inl ⟨sub_pos.mpr hs.1, sub_neg.mpr hs.2⟩
  have hpos (i : Fin 6) : 0 < (oddAxis c).eval (x i) ↔ x i < d₀ ∨ d₁ < x i := by
    rw [hG, mul_pos_iff]
    exact ⟨fun hs ↦ hs.elim (fun hs ↦ Or.inr (sub_pos.mp hs.2))
      (fun hs ↦ Or.inl (sub_neg.mp hs.1)), fun hs ↦ hs.elim
      (fun hl ↦ Or.inr ⟨sub_neg.mpr hl, sub_neg.mpr (hl.trans hdd)⟩)
      (fun hr ↦ Or.inl ⟨sub_pos.mpr (hdd.trans hr), sub_pos.mpr hr⟩)⟩
  have hlo := h.lower_even_contact_count_le_three a w l ha hw ht hsgn hl
  have hup := h.upper_even_contact_count_le_three a w l ha hw ht hsgn hl
  have h₁ : (Finset.univ.filter fun i : Fin 6 ↦ (oddAxis c).eval (x i) < 0).card ≤ 3 := by
    simpa only [hneg] using hlo
  have h₂ : (Finset.univ.filter fun i : Fin 6 ↦ 0 < (oddAxis c).eval (x i)).card ≤ 3 := by
    simpa only [hpos] using hup
  have hneg_pos (i : Fin 6) : (¬ (oddAxis c).eval (x i) < 0) ↔
      0 < (oddAxis c).eval (x i) := by
    constructor
    · exact fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (fun he ↦ hne i he.symm)
    · exact fun h ↦ h.not_gt
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 6))) (fun i ↦ (oddAxis c).eval (x i) < 0)
  simp only [hneg_pos, Finset.card_univ, Fintype.card_fin] at hsum
  change (Finset.univ.filter fun i : Fin 6 ↦ (oddAxis c).eval (x i) < 0).card = 3 ∧
    (Finset.univ.filter fun i : Fin 6 ↦ 0 < (oddAxis c).eval (x i)).card = 3
  omega

end

end SPR.N7
