import SPR.General.RadiusBound.Definitions

/-!
# Order and endpoint properties of the Hurwitz radius

The stable radii form the half-open interval from zero to a strictly
positive finite supremum. Each scaled width at the supremum is bounded
by the corresponding center coefficient.
-/
namespace SPR.General.RadiusBound

open Polynomial Set

noncomputable section

/-- A box grows monotonically along its nonnegative direction. -/
theorem box_mono {n : ℕ} {c : ℝ[X]} {h : Direction n} {s t : ℝ}
    {hs : 0 ≤ s} {ht : 0 ≤ t} (hst : s ≤ t) {a : ℝ[X]}
    (ha : (box c h s hs).Contains a) : (box c h t ht).Contains a := by
  refine ⟨ha.1, ha.2.1, fun j ↦ ?_⟩
  have hw := mul_le_mul_of_nonneg_right hst (h.nonneg j)
  exact ⟨(sub_le_sub_left hw _).trans (ha.2.2 j).1,
    (ha.2.2 j).2.trans (add_le_add_right hw _)⟩

/-- The center is the only member at radius zero. -/
theorem eq_center_of_mem_zero {n : ℕ} {c a : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n)
    (ha : (box c h 0 le_rfl).Contains a) : a = c := by
  rw [eq_monicPoly_of_monic ha.1 ha.2.1, eq_monicPoly_of_monic hc hd]
  congr 1
  funext j
  obtain ⟨hl, hu⟩ := ha.2.2 j
  simp only [box, zero_mul, sub_zero, add_zero] at hl hu
  exact hu.antisymm hl

/-- A strictly Hurwitz center supplies the initial stable layer. -/
theorem zero_mem_stableRadii {n : ℕ} {c : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c) :
    0 ∈ stableRadii c h := by
  refine ⟨le_rfl, fun a ha ↦ ?_⟩
  rwa [eq_center_of_mem_zero hc hd ha]

/-- A positive width at a stable layer cannot reach a zero coefficient. -/
theorem stable_width_lt {n : ℕ} {c : ℝ[X]} {h : Direction n} {t : ℝ}
    (ht : t ∈ stableRadii c h) (j : Fin n) :
    t * h.width j < c.coeff j := by
  obtain ⟨h0, hstable⟩ := ht
  let K := box c h t h0
  let a := monicPoly K.lower
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have hpositive := Hurwitz.hurwitz_coeff_pos (hstable a ha)
    (by rw [ha.1.leadingCoeff]; exact zero_lt_one) j (by rw [ha.2.1]; exact j.isLt.le)
  change 0 < (monicPoly K.lower).coeff j at hpositive
  rw [coeff_monicPoly] at hpositive
  exact sub_pos.mp hpositive

/-- A nonzero direction makes the set of stable radii bounded above. -/
theorem stableRadii_bddAbove {n : ℕ} (c : ℝ[X]) (h : Direction n) :
    BddAbove (stableRadii c h) := by
  obtain ⟨j, hj⟩ := h.nonzero
  exact ⟨c.coeff j / h.width j, fun _ ht ↦
    (le_div_iff₀ hj).2 (stable_width_lt ht j).le⟩

/-- Every stable layer can be enlarged by a positive amount in the same direction. -/
theorem exists_larger_stableRadius {n : ℕ} {c : ℝ[X]} {h : Direction n} {t : ℝ}
    (ht : t ∈ stableRadii c h) :
    ∃ s ∈ stableRadii c h, t < s := by
  classical
  obtain ⟨ht0, hs⟩ := ht
  obtain ⟨J, hJ, _, houter⟩ := (box c h t ht0).exists_rational_outer hs
  let gap (j : Fin n) :=
    min ((box c h t ht0).lower j - J.lower j)
      (J.upper j - (box c h t ht0).upper j) / (h.width j + 1)
  have gap_pos (j : Fin n) : 0 < gap j :=
    div_pos (lt_min (sub_pos.mpr (houter j).1) (sub_pos.mpr (houter j).2))
      (by linarith only [h.nonneg j])
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨j, _⟩ := h.nonzero
    exact ⟨j, Finset.mem_univ _⟩
  let e := (Finset.univ : Finset (Fin n)).inf' hne gap
  have he : 0 < e := (Finset.lt_inf'_iff hne).2 fun j _ ↦ gap_pos j
  have hs0 : 0 ≤ t + e := add_nonneg ht0 he.le
  refine ⟨t + e, ⟨hs0, fun a ha ↦ hJ a ?_⟩, lt_add_of_pos_right _ he⟩
  refine ⟨ha.1, ha.2.1, fun j ↦ ?_⟩
  have hle : e ≤ gap j := Finset.inf'_le gap (Finset.mem_univ j)
  have hδ : e * h.width j ≤ min ((box c h t ht0).lower j - J.lower j)
      (J.upper j - (box c h t ht0).upper j) := by
    have hh := (le_div_iff₀ (by linarith only [h.nonneg j] : 0 < h.width j + 1)).mp hle
    exact le_trans (by nlinarith only [he.le] : e * h.width j ≤ e * (h.width j + 1)) hh
  have hl := (ha.2.2 j).1
  have hu := (ha.2.2 j).2
  obtain ⟨hl', hu'⟩ := le_min_iff.mp hδ
  simp only [box] at hl hu hl' hu'
  constructor <;> nlinarith only [hl, hu, hl', hu']

/-- For a strictly Hurwitz center the finite real supremum is strictly positive. -/
theorem hurwitzRadius_pos {n : ℕ} {c : ℝ[X]} (h : Direction n)
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c) :
    0 < hurwitzRadius c h := by
  obtain ⟨s, hs, hs0⟩ := exists_larger_stableRadius (zero_mem_stableRadii hc hd hH)
  exact hs0.trans_le (le_csSup (stableRadii_bddAbove c h) hs)

/-- The strictly stable layers are exactly the nonnegative radii below the supremum. -/
theorem mem_stableRadii_iff {n : ℕ} {c : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c) {t : ℝ} :
    t ∈ stableRadii c h ↔ 0 ≤ t ∧ t < hurwitzRadius c h := by
  constructor
  · intro ht
    obtain ⟨s, hs, hts⟩ := exists_larger_stableRadius ht
    exact ⟨ht.1, hts.trans_le (le_csSup (stableRadii_bddAbove c h) hs)⟩
  · rintro ⟨ht, hlt⟩
    obtain ⟨s, hs, hts⟩ :=
      exists_lt_of_lt_csSup ⟨0, zero_mem_stableRadii hc hd hH⟩ hlt
    obtain ⟨hs0, hstable⟩ := hs
    exact ⟨ht, fun a ha ↦ hstable a (box_mono hts.le ha)⟩

/-- The supremal scaled width is bounded by the center coefficient in each coordinate. -/
theorem hurwitzRadius_mul_width_le {n : ℕ} {c : ℝ[X]} (h : Direction n)
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c) (j : Fin n) :
    hurwitzRadius c h * h.width j ≤ c.coeff j := by
  rcases eq_or_lt_of_le (h.nonneg j) with hj | hj
  · rw [← hj, mul_zero]
    exact (Hurwitz.hurwitz_coeff_pos hH (by rw [hc.leadingCoeff]; exact zero_lt_one)
      j (hd ▸ j.isLt.le)).le
  · apply (le_div_iff₀ hj).mp
    exact csSup_le ⟨0, zero_mem_stableRadii hc hd hH⟩ fun t ht ↦
      (le_div_iff₀ hj).mpr (stable_width_lt ht j).le

/-- Every box in the claimed closed fraction is itself strictly Hurwitz. -/
theorem stable_at_fraction {n : ℕ} {c : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n) (hH : IsHurwitz c) {t : ℝ} (ht : 0 ≤ t)
    (hfrac : t ≤ (100 / 749 : ℝ) * hurwitzRadius c h) : (box c h t ht).Stable := by
  have hp := hurwitzRadius_pos h hc hd hH
  have hlt : t < hurwitzRadius c h :=
    hfrac.trans_lt (mul_lt_of_lt_one_left hp (by norm_num))
  exact ((mem_stableRadii_iff hc hd hH).2 ⟨ht, hlt⟩).2

end
end SPR.General.RadiusBound
