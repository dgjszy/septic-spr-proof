import SPR.N7.OrderedContactRows

/-!
# Canonical choice of the physical contact endpoints

A weak reference with zero constant term can use the physical zero
row. One with zero degree-seven coefficient can use the infinite row.
Starting from the same ordered original contacts, at most a shift by
one interior node gives the correct Lagrange orientation at both ends.
-/

namespace SPR.N7

open Polynomial Set SPR.General

noncomputable section

private def physicalZeroRow {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (hb₀ : b.coeff 0 = 0) (hb₁ : 0 < b.coeff 1) : PhysicalContactRow K b := by
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have ha₀ : 0 < a.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  refine ⟨a, 0, -a.coeff 0 / b.coeff 1, ha, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · exact (div_neg_of_neg_of_pos (neg_neg_of_pos ha₀) hb₁).ne
  · exact zero_row_scalar hb₀ hb₁.ne'

private theorem physicalZeroRow_factor_neg {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (hb₀ : b.coeff 0 = 0) (hb₁ : 0 < b.coeff 1) :
    (physicalZeroRow hs hb₀ hb₁).factor < 0 := by
  have ha := (physicalZeroRow hs hb₀ hb₁).member
  have ha₀ : 0 < (monicPoly K.lower).coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos ha₀) hb₁

private def physicalOneRow (K : Box 7) {b : ℝ[X]} (hd : b.natDegree ≤ 7)
    (hb₇ : b.coeff 7 = 0) (hb₆ : 0 < b.coeff 6) : PhysicalContactRow K b := by
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  exact ⟨a, 1, 1 / b.coeff 6, ha, ⟨zero_le_one, le_rfl⟩, (one_div_pos.mpr hb₆).ne',
    one_row_scalar ha.1 ha.2.1 hd hb₇ hb₆.ne'⟩

private def keepInterior (b : ℝ[X]) (i : Fin 8) : Prop :=
  (i = 0 → b.coeff 0 ≠ 0) ∧ (i = 7 → b.coeff 7 ≠ 0)

private theorem place_endpoints {K : Box 7} (hs : K.Stable) {b : ℝ[X]} (hd : b.natDegree ≤ 7)
    (hb₁ : 0 < b.coeff 1) (hb₆ : 0 < b.coeff 6) (r : Fin 8 → PhysicalContactRow K b)
    {σ : ℝ} (hzero : b.coeff 0 = 0 → 0 < σ) (hone : b.coeff 7 = 0 → 0 < σ)
    (hu : ∀ i, keepInterior b i → (r i).coordinate ∈ Ioo 0 1)
    (horder : ∀ i j, i < j → keepInterior b i → keepInterior b j →
      (r i).coordinate < (r j).coordinate)
    (hsgn : ∀ i, keepInterior b i → 0 < σ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor)) :
    ∃ R : Fin 8 → PhysicalContactRow K b, StrictMono (fun i ↦ (R i).coordinate) ∧
      ((R 0).coordinate = 0 ↔ b.coeff 0 = 0) ∧ ((R 7).coordinate = 1 ↔ b.coeff 7 = 0) ∧
      ∀ (i : Fin 8), 0 < σ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (R i).factor) := by
  classical
  let R (i : Fin 8) : PhysicalContactRow K b :=
    if h : i = 0 ∧ b.coeff 0 = 0 then physicalZeroRow hs h.2 hb₁
    else if h : i = 7 ∧ b.coeff 7 = 0 then physicalOneRow K hd h.2 hb₆
    else r i
  have hR₀ (h : b.coeff 0 = 0) : R 0 = physicalZeroRow hs h hb₁ := by simp [R, h]
  have hR₁ (h : b.coeff 7 = 0) : R 7 = physicalOneRow K hd h hb₆ := by
    simp [R, h, show (7 : Fin 8) ≠ 0 by decide]
  have hR (i : Fin 8) (hi : keepInterior b i) : R i = r i := by
    unfold R
    rw [dif_neg (fun hc ↦ hi.1 hc.1 hc.2), dif_neg (fun hc ↦ hi.2 hc.1 hc.2)]
  have hk (i : Fin 8) (h₀ : ¬ (i = 0 ∧ b.coeff 0 = 0))
      (h₁ : ¬ (i = 7 ∧ b.coeff 7 = 0)) : keepInterior b i :=
    ⟨fun hi he ↦ h₀ ⟨hi, he⟩, fun hi he ↦ h₁ ⟨hi, he⟩⟩
  have hlow (i : Fin 8) (hi : ¬ (i = 0 ∧ b.coeff 0 = 0)) : 0 < (R i).coordinate := by
    by_cases h : i = 7 ∧ b.coeff 7 = 0
    · rw [h.1, hR₁ h.2]
      exact zero_lt_one
    · have hh := hk i hi h
      rw [hR i hh]
      exact (hu i hh).1
  have hhigh (i : Fin 8) (hi : ¬ (i = 7 ∧ b.coeff 7 = 0)) : (R i).coordinate < 1 := by
    by_cases h : i = 0 ∧ b.coeff 0 = 0
    · rw [h.1, hR₀ h.2]
      exact zero_lt_one
    · have hh := hk i h hi
      rw [hR i hh]
      exact (hu i hh).2
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change (R i).coordinate < (R j).coordinate
    have hi₁ : ¬ (i = 7 ∧ b.coeff 7 = 0) := by
      rintro ⟨rfl, _⟩
      exact (not_lt_of_ge (Fin.le_last j)) hij
    have hj₀ : ¬ (j = 0 ∧ b.coeff 0 = 0) := by
      rintro ⟨rfl, _⟩
      exact (not_lt_of_ge (Fin.zero_le i)) hij
    by_cases hi₀ : i = 0 ∧ b.coeff 0 = 0
    · rw [hi₀.1, hR₀ hi₀.2]
      exact hlow j hj₀
    by_cases hj₁ : j = 7 ∧ b.coeff 7 = 0
    · rw [hj₁.1, hR₁ hj₁.2]
      exact hhigh i hi₁
    rw [hR i (hk i hi₀ hi₁), hR j (hk j hj₀ hj₁)]
    exact horder i j hij (hk i hi₀ hi₁) (hk j hj₀ hj₁)
  · constructor
    · intro he
      by_contra! hn
      exact (hlow 0 (fun h ↦ hn h.2)).ne' he
    · intro h
      rw [hR₀ h]
      rfl
  · constructor
    · intro he
      by_contra! hn
      exact (hhigh 7 (fun h ↦ hn h.2)).ne he
    · intro h
      rw [hR₁ h]
      rfl
  · intro i
    by_cases h₀ : i = 0 ∧ b.coeff 0 = 0
    · rw [h₀.1, hR₀ h₀.2]
      norm_num
      exact mul_neg_of_pos_of_neg (hzero h₀.2) (physicalZeroRow_factor_neg hs h₀.2 hb₁)
    by_cases h₁ : i = 7 ∧ b.coeff 7 = 0
    · rw [h₁.1, hR₁ h₁.2]
      norm_num
      exact mul_pos (hone h₁.2) (one_div_pos.mpr hb₆)
    have hh := hk i h₀ h₁
    rw [hR i hh]
    exact hsgn i hh

private def previousContact (i : Fin 8) : Fin 8 := ⟨(i : ℕ) - 1, by omega⟩

private def nextContact (i : Fin 8) : Fin 8 := ⟨min ((i : ℕ) + 1) 7, by omega⟩

private theorem previousContact_order {i j : Fin 8} (h : i < j) (hi : i ≠ 0) :
    previousContact i < previousContact j := by
  change (i : ℕ) - 1 < (j : ℕ) - 1
  have hi₀ : 0 < (i : ℕ) := by omega
  have hij : (i : ℕ) < (j : ℕ) := h
  omega

private theorem nextContact_order {i j : Fin 8} (h : i < j) (hj : j ≠ 7) :
    nextContact i < nextContact j := by
  change min ((i : ℕ) + 1) 7 < min ((j : ℕ) + 1) 7
  have hj₇ : (j : ℕ) < 7 := by omega
  have hij : (i : ℕ) < (j : ℕ) := h
  omega

private theorem previousContact_sign {i : Fin 8} (hi : i ≠ 0) :
    (-1 : ℝ) ^ (7 - (previousContact i : ℕ)) = -((-1 : ℝ) ^ (7 - (i : ℕ))) := by
  change (-1 : ℝ) ^ (7 - ((i : ℕ) - 1)) = -((-1 : ℝ) ^ (7 - (i : ℕ)))
  have hi₀ : 0 < (i : ℕ) := by omega
  have h : 7 - ((i : ℕ) - 1) = (7 - (i : ℕ)) + 1 := by omega
  rw [h, pow_succ, mul_neg, mul_one]

private theorem nextContact_sign {i : Fin 8} (hi : i ≠ 7) :
    (-1 : ℝ) ^ (7 - (nextContact i : ℕ)) = -((-1 : ℝ) ^ (7 - (i : ℕ))) := by
  change (-1 : ℝ) ^ (7 - min ((i : ℕ) + 1) 7) = -((-1 : ℝ) ^ (7 - (i : ℕ)))
  have hi₇ : (i : ℕ) < 7 := by omega
  have h : 7 - (i : ℕ) = (7 - min ((i : ℕ) + 1) 7) + 1 := by omega
  rw [h, pow_succ, mul_neg, mul_one, neg_neg]

/-- Choose a new increasing support of eight actual rows in the same box,
inserting each physical end exactly when the same reference permits it. -/
theorem exists_canonical_contactRows {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    let b := numeratorPoly D.weak
    ∃ (r : Fin 8 → PhysicalContactRow K b) (w : Fin 8 → ℝ) (τ : ℝ),
      StrictMono (fun i ↦ (r i).coordinate) ∧
      ((r 0).coordinate = 0 ↔ b.coeff 0 = 0) ∧ ((r 7).coordinate = 1 ↔ b.coeff 7 = 0) ∧
      (b.coeff 0 = 0 ∨ b.coeff 7 = 0 → 0 < τ) ∧
      (∀ (i : Fin 8), 0 < τ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor)) ∧
      (∀ i, 0 < w i) ∧
      ∑ i, w i • compactRow (n := 7) (r i).denominator (r i).coordinate = 0 := by
  let b := numeratorPoly D.weak
  have hb := natDegree_numeratorPoly_le D.weak
  obtain ⟨hb₆, hb₁⟩ := weakReference_coeff_six_one_pos hs hf D
  obtain ⟨old, σ, hmono, hsgn, hneg, hpos⟩ := exists_ordered_physical_contactRows hs hf D
  suffices hex : ∃ (r : Fin 8 → PhysicalContactRow K b) (τ : ℝ),
      StrictMono (fun i ↦ (r i).coordinate) ∧
      ((r 0).coordinate = 0 ↔ b.coeff 0 = 0) ∧ ((r 7).coordinate = 1 ↔ b.coeff 7 = 0) ∧
      (b.coeff 0 = 0 ∨ b.coeff 7 = 0 → 0 < τ) ∧
      ∀ (i : Fin 8), 0 < τ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor) by
    obtain ⟨r, τ, hr, h₀, h₁, hτ, hrsgn⟩ := hex
    obtain ⟨w, hw, hsum⟩ := exists_positive_rowWeights_of_orientation r hr hrsgn
    exact ⟨r, w, τ, hr, h₀, h₁, hτ, hrsgn, hw, hsum⟩
  have hold (i : Fin 8) (hi : keepInterior b i) : (old i).coordinate ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne (old i).coordinate_mem.1 ?_, lt_of_le_of_ne (old i).coordinate_mem.2 ?_⟩
    · intro h
      have hzero := (old i).reference_coeff_zero hs h.symm
      have hi₀ : i = 0 := by
        by_contra hn
        have hh := hmono (lt_of_le_of_ne (Fin.zero_le i) (fun h ↦ hn h.symm))
        change (old 0).coordinate < (old i).coordinate at hh
        linarith [(old 0).coordinate_mem.1]
      exact hi.1 hi₀ hzero
    · intro h
      have hone := (old i).reference_coeff_seven h
      have hi₁ : i = 7 := by
        by_contra hn
        have hh := hmono (lt_of_le_of_ne (Fin.le_last i) hn)
        change (old i).coordinate < (old 7).coordinate at hh
        linarith [(old 7).coordinate_mem.2]
      exact hi.2 hi₁ hone
  have keep (h₀ : b.coeff 0 = 0 → 0 < σ) (h₁ : b.coeff 7 = 0 → 0 < σ) :
      ∃ (r : Fin 8 → PhysicalContactRow K b) (τ : ℝ),
        StrictMono (fun i ↦ (r i).coordinate) ∧
        ((r 0).coordinate = 0 ↔ b.coeff 0 = 0) ∧ ((r 7).coordinate = 1 ↔ b.coeff 7 = 0) ∧
        (b.coeff 0 = 0 ∨ b.coeff 7 = 0 → 0 < τ) ∧
        ∀ (i : Fin 8), 0 < τ * ((-1 : ℝ) ^ (7 - (i : ℕ)) * (r i).factor) := by
    obtain ⟨r, hr, hz, ho, h⟩ := place_endpoints hs hb hb₁ hb₆ old h₀ h₁ hold
      (fun _ _ h _ _ ↦ hmono h) (fun i _ ↦ hsgn i)
    exact ⟨r, σ, hr, hz, ho, fun h ↦ h.elim h₀ h₁, h⟩
  by_cases hσ : 0 < σ
  · exact keep (fun _ ↦ hσ) (fun _ ↦ hσ)
  have hσ₀ : σ < 0 := by
    have hs₀ := hsgn 0
    by_contra! h
    have he : σ = 0 := le_antisymm (le_of_not_gt hσ) h
    simp [he] at hs₀
  have allInterior (i : Fin 8) : (old i).coordinate ∈ Ioo 0 1 := by
    have hlo : 0 < (old 0).coordinate := by
      apply lt_of_le_of_ne (old 0).coordinate_mem.1
      intro he
      have h := hsgn 0
      norm_num at h
      exact h.not_gt (mul_pos_of_neg_of_neg hσ₀ (hneg 0 he.symm))
    have hhi : (old 7).coordinate < 1 := by
      apply lt_of_le_of_ne (old 7).coordinate_mem.2
      intro he
      have h := hsgn 7
      have h' := mul_neg_of_neg_of_pos hσ₀ (hpos 7 he)
      exact h'.not_gt (by simpa using h)
    exact ⟨hlo.trans_le (hmono.monotone (Fin.zero_le i)),
      (hmono.monotone (Fin.le_last i)).trans_lt hhi⟩
  by_cases hzero : b.coeff 0 = 0
  · have hk (i) (hi : keepInterior b i) : i ≠ 0 := fun h ↦ hi.1 h hzero
    obtain ⟨r, hr, hz, ho, h⟩ := place_endpoints hs hb hb₁ hb₆ (old ∘ previousContact)
      (σ := -σ) (fun _ ↦ neg_pos.mpr hσ₀) (fun _ ↦ neg_pos.mpr hσ₀)
      (fun i _ ↦ allInterior (previousContact i))
      (fun i _ hij hi _ ↦ hmono (previousContact_order hij (hk i hi)))
      (fun i hi ↦ by
        have h := hsgn (previousContact i)
        rw [previousContact_sign (hk i hi)] at h
        simpa only [Function.comp_apply, neg_mul, mul_neg] using h)
    exact ⟨r, -σ, hr, hz, ho, fun _ ↦ neg_pos.mpr hσ₀, h⟩
  by_cases hone : b.coeff 7 = 0
  · have hk (i) (hi : keepInterior b i) : i ≠ 7 := fun h ↦ hi.2 h hone
    obtain ⟨r, hr, hz, ho, h⟩ := place_endpoints hs hb hb₁ hb₆ (old ∘ nextContact)
      (σ := -σ) (fun _ ↦ neg_pos.mpr hσ₀) (fun _ ↦ neg_pos.mpr hσ₀)
      (fun i _ ↦ allInterior (nextContact i))
      (fun _ j hij _ hj ↦ hmono (nextContact_order hij (hk j hj)))
      (fun i hi ↦ by
        have h := hsgn (nextContact i)
        rw [nextContact_sign (hk i hi)] at h
        simpa only [Function.comp_apply, neg_mul, mul_neg] using h)
    exact ⟨r, -σ, hr, hz, ho, fun _ ↦ neg_pos.mpr hσ₀, h⟩
  exact keep (fun h ↦ (hzero h).elim) (fun h ↦ (hone h).elim)

end

end SPR.N7
