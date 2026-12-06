import SPR.N7.ProperZeroNegativeSaturation

/-!
# The strict upper-even capacity bound

The first and last cells can each contain at most one contact. The
middle cell of the same even end can contain at most two. Equality
would force the saturated four-contact configuration.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

private theorem alternating_adjacent_sign {l : Fin 6 → ℝ}
    (h : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i) {i j : Fin 6}
    (hij : j.val = i.val + 1) (hlt : l i < l j) : l i < 0 ∧ 0 < l j := by
  have hi := h i
  have hj := h j
  rw [hij, pow_succ] at hj
  rcases neg_one_pow_eq_or (R := ℝ) i.val with he | he
  · rw [he, one_mul] at hi
    rw [he, one_mul, neg_one_mul] at hj
    linarith
  · rw [he, neg_one_mul] at hi
    rw [he] at hj
    norm_num at hj
    exact ⟨neg_pos.mp hi, hj⟩

/-- The three cells sharing the upper even end contain at most three of
the actual six alternating contacts. -/
theorem ProperZeroReference.upper_even_contact_count_le_three
    {K : Box 7} {c : ℝ[X]} (h : ProperZeroReference K c)
    (a : Fin 6 → ℝ[X]) (w l : Fin 6 → ℝ)
    (ha : ∀ i, K.Contains (a i)) (hw : ∀ i, 0 < w i)
    (ht : StrictMono (fun i ↦ (w i) ^ 2))
    (hsgn : ∀ i : Fin 6, 0 < (-1 : ℝ) ^ (i : ℕ) * l i)
    (hl : ∀ i, Segment.value (a i) (axis (w i)) = (-l i : ℝ) * Segment.value c (axis (w i))) :
    (Finset.univ.filter fun i : Fin 6 ↦
      (w i) ^ 2 < h.poles.odd 0 ∨ h.poles.odd 1 < (w i) ^ 2).card ≤ 3 := by
  classical
  let x (i : Fin 6) := (w i) ^ 2
  let e := h.poles.even 0
  let f := h.poles.even 1
  let d₀ := h.poles.odd 0
  let d₁ := h.poles.odd 1
  have hed : e < d₀ := h.poles.even_before_odd 0 0 (by decide)
  have hdf : d₀ < f := h.poles.odd_before_even 0 1 (by decide)
  have hfd : f < d₁ := h.poles.even_before_odd 1 1 (by decide)
  have hef : e < f := hed.trans hdf
  have hdd : d₀ < d₁ := hdf.trans hfd
  have hleft (i : Fin 6) (hi : x i < d₀) : 0 < (oddAxis c).eval (x i) := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr (hi.trans hdd))
  have hright (i : Fin 6) (hi : d₁ < x i) : 0 < (oddAxis c).eval (x i) := by
    rw [h.odd_factor, eval_nodeProduct, Fin.prod_univ_two]
    exact mul_pos (sub_pos.mpr (hdd.trans hi)) (sub_pos.mpr hi)
  have hinc₀ (i j : Fin 6) (hij : i < j) (hi : x i < e) (hj : x j < e) : l i < l j := by
    apply h.height_lt_in_pole_gap (ha i) (ha j) (hw i) (hw j) (ht hij) (hl i) (hl j)
    · exact ⟨fun _ ↦ hleft j (hj.trans hed), fun _ ↦ hleft i (hi.trans hed)⟩
    · intro p
      fin_cases p
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr hj)
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hi.trans hef)) (sub_neg.mpr (hj.trans hef))
  have hinc₁ (i j : Fin 6) (hij : i < j) (hi : e < x i ∧ x i < d₀)
      (hj : e < x j ∧ x j < d₀) : l i < l j := by
    apply h.height_lt_in_pole_gap (ha i) (ha j) (hw i) (hw j) (ht hij) (hl i) (hl j)
    · exact ⟨fun _ ↦ hleft j hj.2, fun _ ↦ hleft i hi.2⟩
    · intro p
      fin_cases p
      · exact mul_pos (sub_pos.mpr hi.1) (sub_pos.mpr hj.1)
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hi.2.trans hdf)) (sub_neg.mpr (hj.2.trans hdf))
  have hinc₄ (i j : Fin 6) (hij : i < j) (hi : d₁ < x i) (hj : d₁ < x j) : l i < l j := by
    apply h.height_lt_in_pole_gap (ha i) (ha j) (hw i) (hw j) (ht hij) (hl i) (hl j)
    · exact ⟨fun _ ↦ hright j hj, fun _ ↦ hright i hi⟩
    · intro p
      fin_cases p
      · exact mul_pos (sub_pos.mpr (hef.trans (hfd.trans hi)))
          (sub_pos.mpr (hef.trans (hfd.trans hj)))
      · exact mul_pos (sub_pos.mpr (hfd.trans hi)) (sub_pos.mpr (hfd.trans hj))
  have h₀ (i : Fin 6) (hi : x i < e) : i = 0 := by
    by_contra hn
    have hi' : (1 : Fin 6) ≤ i := by omega
    have h₁ := (ht.monotone hi').trans_lt hi
    have hs := alternating_adjacent_sign hsgn (by decide : (1 : Fin 6).val = (0 : Fin 6).val + 1)
      (hinc₀ 0 1 (by decide) ((ht (by decide : (0 : Fin 6) < 1)).trans h₁) h₁)
    have hp : 0 < l 0 := by simpa using hsgn 0
    exact hs.1.not_gt hp
  have h₄ (i : Fin 6) (hi : d₁ < x i) : i = 5 := by
    by_contra hn
    have hi' : i ≤ (4 : Fin 6) := by omega
    have h₄ := hi.trans_le (ht.monotone hi')
    have hs := alternating_adjacent_sign hsgn (by decide : (5 : Fin 6).val = (4 : Fin 6).val + 1)
      (hinc₄ 4 5 (by decide) h₄ (h₄.trans (ht (by decide : (4 : Fin 6) < 5))))
    have hp : l 5 < 0 := by
      have h := hsgn 5
      norm_num at h
      exact h
    exact hp.not_gt hs.2
  have hsep (i j : Fin 6) (hij : i < j) (hi : e < x i ∧ x i < d₀)
      (hj : e < x j ∧ x j < d₀) : j.val = i.val + 1 := by
    by_contra hn
    have hge : i.val + 2 ≤ j.val := by change i.val < j.val at hij; omega
    let i₁ : Fin 6 := ⟨i.val + 1, by omega⟩
    let i₂ : Fin 6 := ⟨i.val + 2, by omega⟩
    have hii₁ : i < i₁ := by change i.val < i.val + 1; omega
    have hi₁₂ : i₁ < i₂ := by change i.val + 1 < i.val + 2; omega
    have hp₁ : e < x i₁ ∧ x i₁ < d₀ :=
      ⟨hi.1.trans (ht hii₁), (ht.monotone (hi₁₂.le.trans hge)).trans_lt hj.2⟩
    have hp₂ : e < x i₂ ∧ x i₂ < d₀ :=
      ⟨hp₁.1.trans (ht hi₁₂), (ht.monotone hge).trans_lt hj.2⟩
    have hs₁ := alternating_adjacent_sign hsgn (show i₁.val = i.val + 1 from rfl)
      (hinc₁ i i₁ hii₁ hi hp₁)
    have hs₂ := alternating_adjacent_sign hsgn (show i₂.val = i₁.val + 1 from rfl)
      (hinc₁ i₁ i₂ hi₁₂ hp₁ hp₂)
    exact hs₂.1.not_gt hs₁.2
  let S₀ := Finset.univ.filter fun i : Fin 6 ↦ x i < e
  let S₁ := Finset.univ.filter fun i : Fin 6 ↦ e < x i ∧ x i < d₀
  let S₄ := Finset.univ.filter fun i : Fin 6 ↦ d₁ < x i
  let S := Finset.univ.filter fun i : Fin 6 ↦ x i < d₀ ∨ d₁ < x i
  have hFne (i : Fin 6) : x i ≠ e := by
    have hh := (h.contact_corner_axes (ha i) (hw i) (hl i)).1
    change (evenAxis c).eval (x i) ≠ 0 at hh
    intro he
    apply hh
    rw [he, h.even_factor, eval_mul, eval_nodeProduct, Fin.prod_univ_two]
    change (C (c.coeff 4)).eval e * ((e - e) * (e - f)) = 0
    rw [sub_self, zero_mul, mul_zero]
  have hUnion : S = S₀ ∪ S₁ ∪ S₄ := by
    ext i
    simp only [S, S₀, S₁, S₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (hFne i) with he | he
    · have hi := he.trans hed
      simp [he, hi, not_lt_of_ge he.le]
    · simp [not_lt_of_ge he.le, he]
  have hS₀ : S₀.card ≤ 1 := by
    have hsub : S₀ ⊆ {0} := by
      intro i hi
      exact Finset.mem_singleton.mpr (h₀ i (Finset.mem_filter.mp hi).2)
    simpa using Finset.card_le_card hsub
  have hS₄ : S₄.card ≤ 1 := by
    have hsub : S₄ ⊆ {5} := by
      intro i hi
      exact Finset.mem_singleton.mpr (h₄ i (Finset.mem_filter.mp hi).2)
    simpa using Finset.card_le_card hsub
  have hS₁ : S₁.card ≤ 2 := by
    by_contra! hh
    let j (i : Fin 3) : Fin 6 := S₁.orderEmbOfFin rfl ⟨i.val, by omega⟩
    have hjo : StrictMono j := by
      intro i k hik
      exact (S₁.orderEmbOfFin rfl).strictMono
        (show (⟨i.val, by omega⟩ : Fin S₁.card) < ⟨k.val, by omega⟩ from hik)
    have hjp (i : Fin 3) : e < x (j i) ∧ x (j i) < d₀ :=
      (Finset.mem_filter.mp (S₁.orderEmbOfFin_mem rfl (⟨i.val, by omega⟩ : Fin S₁.card))).2
    have j01 : (j 0).val < (j 1).val := hjo (by decide)
    have j12 : (j 1).val < (j 2).val := hjo (by decide)
    have heq := hsep (j 0) (j 2) (hjo (by decide)) (hjp 0) (hjp 2)
    omega
  change S.card ≤ 3
  by_contra! hn
  have hcard : S.card ≤ S₀.card + S₁.card + S₄.card := by
    rw [hUnion]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have h1 : S₁.card = 2 := by omega
  have h0 : S₀.card = 1 := by omega
  have h4 : S₄.card = 1 := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (h0 ▸ Nat.zero_lt_one)
  obtain ⟨i₄, hi₄⟩ := Finset.card_pos.mp (h4 ▸ Nat.zero_lt_one)
  have hx₀ : x 0 < e := by
    have hi := (Finset.mem_filter.mp hi₀).2
    rwa [← h₀ i₀ hi]
  have hx₄ : d₁ < x 5 := by
    have hi := (Finset.mem_filter.mp hi₄).2
    rwa [← h₄ i₄ hi]
  let j₁ : Fin 6 := S₁.orderEmbOfFin h1 0
  let j₂ : Fin 6 := S₁.orderEmbOfFin h1 1
  have hj₁ : e < x j₁ ∧ x j₁ < d₀ :=
    (Finset.mem_filter.mp (S₁.orderEmbOfFin_mem h1 0)).2
  have hj₂ : e < x j₂ ∧ x j₂ < d₀ :=
    (Finset.mem_filter.mp (S₁.orderEmbOfFin_mem h1 1)).2
  have hlt : j₁ < j₂ := (S₁.orderEmbOfFin h1).strictMono (by decide)
  have hsign := alternating_adjacent_sign hsgn (hsep j₁ j₂ hlt hj₁ hj₂)
    (hinc₁ j₁ j₂ hlt hj₁ hj₂)
  let idx : Fin 4 → Fin 6 := ![0, j₁, j₂, 5]
  apply h.no_saturated_upper_even (a ∘ idx) (w ∘ idx) (l ∘ idx)
    (fun i ↦ ha (idx i)) (fun i ↦ hw (idx i)) (fun i ↦ hl (idx i))
  · exact ⟨hx₀, hj₁.1, ht hlt, hj₂.2, hx₄⟩
  · have hinit := hsgn 0
    have hlast := hsgn 5
    norm_num at hinit hlast
    exact ⟨hinit, hsign.1, hsign.2, hlast⟩

end

end SPR.N7
