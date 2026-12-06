import SPR.N7.PhysicalLayouts

/-!
# Realizing the same finite rows in a changed ordinary box

The parity readout at a fixed squared frequency fills the
whole closed rectangle. Two scalar affine combinations of
genuine endpoints suffice, since the ordinary parity blocks
are independent.
-/

namespace SPR.N7

open Polynomial SPR.General
open SPR.General.RadiusBound (evenAxis oddAxis coeff_evenAxis coeff_oddAxis)

private theorem linearCombination_mem_box {K : Box 7} {a b : ℝ[X]} (ha : K.Contains a)
    (hb : K.Contains b) {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    K.Contains (C (1 - u) * a + C u * b) := by
  let p := C (1 - u) * a + C u * b
  let c (j : Fin 7) := (1 - u) * a.coeff j + u * b.coeff j
  have h₇ {P : ℝ[X]} (h : K.Contains P) : P.coeff 7 = 1 := by
    rw [← h.2.1, coeff_natDegree, h.1.leadingCoeff]
  have hp : p = monicPoly c := by
    ext j
    simp only [p, coeff_add, coeff_C_mul]
    rcases lt_trichotomy j 7 with hj | rfl | hj
    · exact (coeff_monicPoly c ⟨j, hj⟩).symm
    · have hm := monicPoly_degree c
      have hc₇ : (monicPoly c).coeff 7 = 1 :=
        (congrArg (monicPoly c).coeff hm.2).symm.trans (coeff_natDegree.trans hm.1.leadingCoeff)
      rw [h₇ ha, h₇ hb, hc₇]
      ring
    · have hcd : (monicPoly c).natDegree < j := by rwa [(monicPoly_degree c).2]
      rw [coeff_eq_zero_of_natDegree_lt (ha.2.1 ▸ hj),
        coeff_eq_zero_of_natDegree_lt (hb.2.1 ▸ hj), coeff_eq_zero_of_natDegree_lt hcd]
      ring
  change K.Contains p
  rw [hp]
  apply K.contains_monicPoly
  intro j
  have hj := ha.2.2 j
  have hj' := hb.2.2 j
  have h₀ := sub_nonneg.mpr hu₁
  have hl := add_le_add (mul_le_mul_of_nonneg_left hj.1 h₀) (mul_le_mul_of_nonneg_left hj'.1 hu)
  have hh := add_le_add (mul_le_mul_of_nonneg_left hj.2 h₀) (mul_le_mul_of_nonneg_left hj'.2 hu)
  unfold c
  constructor <;> linarith only [hl, hh]

private theorem evenAxis_combination (a b : ℝ[X]) (u : ℝ) :
    evenAxis (C (1 - u) * a + C u * b) = C (1 - u) * evenAxis a + C u * evenAxis b := by
  ext j
  simp only [coeff_add, coeff_C_mul, coeff_evenAxis]
  ring

private theorem oddAxis_combination (a b : ℝ[X]) (u : ℝ) :
    oddAxis (C (1 - u) * a + C u * b) = C (1 - u) * oddAxis a + C u * oddAxis b := by
  ext j
  simp only [coeff_add, coeff_C_mul, coeff_oddAxis]
  ring

private theorem exists_interval_combination {s l u : ℝ} (hl : l ≤ s) (hu : s ≤ u) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ s = (1 - r) * l + r * u := by
  rcases eq_or_lt_of_le (hl.trans hu) with he | he
  · exact ⟨0, le_rfl, by norm_num, by simp [le_antisymm (hu.trans_eq he.symm) hl]⟩
  let r := (s - l) / (u - l)
  have hd := sub_pos.mpr he
  refine ⟨r, div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_one hd).mpr (sub_le_sub_right hu l), ?_⟩
  unfold r
  field_simp [hd.ne']
  ring

/-- Each pair of parity values in the endpoint rectangle comes
from one actual ordinary member. -/
theorem exists_member_of_parity_readings (K : Box 7) {t e o : ℝ}
    (he₀ : (evenEnd K false).eval t ≤ e) (he₁ : e ≤ (evenEnd K true).eval t)
    (ho₀ : (oddEnd K false).eval t ≤ o) (ho₁ : o ≤ (oddEnd K true).eval t) :
    ∃ p, K.Contains p ∧ (evenAxis p).eval t = e ∧ (oddAxis p).eval t = o := by
  obtain ⟨r, hr₀, hr₁, hre⟩ := exists_interval_combination he₀ he₁
  obtain ⟨s, hs₀, hs₁, hso⟩ := exists_interval_combination ho₀ ho₁
  let a := C (1 - r) * parityCorner K false false + C r * parityCorner K true false
  let b := C (1 - s) * parityCorner K false false + C s * parityCorner K false true
  have ha : K.Contains a := linearCombination_mem_box
    (parityCorner_mem K false false) (parityCorner_mem K true false) hr₀ hr₁
  have hb : K.Contains b := linearCombination_mem_box
    (parityCorner_mem K false false) (parityCorner_mem K false true) hs₀ hs₁
  refine ⟨parityMix a b, parityMix_mem ha hb, ?_, ?_⟩
  · rw [evenAxis_parityMix ha hb]
    unfold a
    simp only [evenAxis_combination, evenAxis_parityCorner, eval_add, eval_mul, eval_C, ← hre]
  · rw [oddAxis_parityMix ha hb]
    unfold b
    simp only [oddAxis_combination, oddAxis_parityCorner, eval_add, eval_mul, eval_C, ← hso]

end SPR.N7
