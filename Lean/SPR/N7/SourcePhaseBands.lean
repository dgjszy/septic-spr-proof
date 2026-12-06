import SPR.N7.ReferenceRootEvents

/-!
# Actual contact phases in the source root bands

The source root bands have the same indexing for every actual box
member. A contact's source cell can drop by at most one between two
ordered contacts, even when their actual denominators differ. Each
reference quadrant uses one fixed physical corner and has at most
three positive contacts.
-/

namespace SPR.N7

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- The six positive phase crossings of an actual source, in interlacing order. -/
def sourcePhaseBands {K : Box 7} (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a) :
    Fin 6 → ℝ :=
  let R := sourceRoots hs ha
  ![R.even 0, R.odd 0, R.even 1, R.odd 1, R.even 2, R.odd 2]

theorem sourcePhaseBands_pos {K : Box 7} (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a)
    (i : Fin 6) : 0 < sourcePhaseBands hs ha i := by
  let R := sourceRoots hs ha
  fin_cases i
  · exact R.even_pos 0
  · exact R.odd_pos 0
  · exact R.even_pos 1
  · exact R.odd_pos 1
  · exact R.even_pos 2
  · exact R.odd_pos 2

/-- Source band number is one less than its positive integer phase level. -/
theorem sourcePhaseBands_phase {K : Box 7} (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a)
    (i : Fin 6) :
    rootPhase a (Real.sqrt (sourcePhaseBands hs ha i)) = ((i : ℝ) + 1) * quarter := by
  have he := axisRoots_even_phase (by decide : 1 ≤ 7) ha.1 ha.2.1 (hs a ha)
  have ho := axisRoots_odd_phase (by decide : 1 ≤ 7) ha.1 ha.2.1 (hs a ha)
  change ∀ i : Fin 3, rootPhase a (Real.sqrt ((sourceRoots hs ha).even i)) =
    ((2 * (i : ℕ) + 1 : ℕ) : ℝ) * quarter at he
  change ∀ i : Fin 3, rootPhase a (Real.sqrt ((sourceRoots hs ha).odd i)) =
    ((2 * (i : ℕ) + 2 : ℕ) : ℝ) * quarter at ho
  fin_cases i
  · convert he 0 using 1 <;> norm_num
  · convert ho 0 using 1 <;> norm_num
  · convert he 1 using 1 <;> norm_num
  · convert ho 1 using 1 <;> norm_num
  · convert he 2 using 1 <;> norm_num
  · convert ho 2 using 1 <;> norm_num

private theorem sourcePhaseBands_adjacent {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b) (i : Fin 5) :
    sourcePhaseBands hs ha i.castSucc < sourcePhaseBands hs hb i.succ := by
  obtain ⟨h₀, _⟩ := cross_axis_root_bands hs ha hb (sourceRoots hs ha) (sourceRoots hs hb)
  obtain ⟨_, h₁⟩ := cross_axis_root_bands hs hb ha (sourceRoots hs hb) (sourceRoots hs ha)
  fin_cases i
  · exact h₀ 0 0 le_rfl
  · exact h₁ 1 0 (by decide)
  · exact h₀ 1 1 le_rfl
  · exact h₁ 2 1 (by decide)
  · exact h₀ 2 2 le_rfl

/-- Any two distinct numbered bands are separated strictly, even if their
two roots come from different actual sources. -/
theorem sourcePhaseBands_lt {K : Box 7} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : K.Contains b) {i j : Fin 6} (h : i < j) :
    sourcePhaseBands hs ha i < sourcePhaseBands hs hb j := by
  have hm : StrictMono (sourcePhaseBands hs hb) :=
    Fin.strictMono_iff_lt_succ.2 (sourcePhaseBands_adjacent hs hb hb)
  let k : Fin 5 := ⟨i, by omega⟩
  have hi : k.castSucc = i := rfl
  have hj : k.succ ≤ j := by
    change (i : ℕ) + 1 ≤ (j : ℕ)
    omega
  rw [← hi]
  exact (sourcePhaseBands_adjacent hs ha hb k).trans_le (hm.monotone hj)

/-- At an open source phase cell every band is entirely before or after the
sample according to that source's actual root in the band. -/
theorem sourcePhaseBands_compare {K : Box 7} (hs : K.Stable)
    {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hw : 0 < w) {j : ℕ}
    (hcell : InPhaseCell j (rootPhase a w)) (i : Fin 6) :
    (sourcePhaseBands hs ha i < w ^ 2 ↔ (i : ℕ) < j) ∧
      (w ^ 2 < sourcePhaseBands hs ha i ↔ j ≤ (i : ℕ)) := by
  have hn : 0 < a.natDegree := by rw [ha.2.1]; decide
  have hm := rootPhase_strictMono (hs a ha) hn
  have hp := sourcePhaseBands_pos hs ha i
  have hangle := sourcePhaseBands_phase hs ha i
  have hsqrt : Real.sqrt (w ^ 2) = w := Real.sqrt_sq hw.le
  have he : (sourcePhaseBands hs ha i < w ^ 2 ↔
      ((i : ℝ) + 1) * quarter < rootPhase a w) := by
    rw [← hangle, hm.lt_iff_lt]
    have hh : Real.sqrt (sourcePhaseBands hs ha i) < Real.sqrt (w ^ 2) ↔
        sourcePhaseBands hs ha i < w ^ 2 := Real.sqrt_lt_sqrt_iff hp.le
    rw [hsqrt] at hh
    exact hh.symm
  have ho : (w ^ 2 < sourcePhaseBands hs ha i ↔
      rootPhase a w < ((i : ℝ) + 1) * quarter) := by
    rw [← hangle, hm.lt_iff_lt]
    have hh : Real.sqrt (w ^ 2) < Real.sqrt (sourcePhaseBands hs ha i) ↔
        w ^ 2 < sourcePhaseBands hs ha i := Real.sqrt_lt_sqrt_iff (sq_nonneg w)
    rw [hsqrt] at hh
    exact hh.symm
  refine ⟨he.trans ?_, ho.trans ?_⟩
  · constructor
    · intro hh
      exact hcell.index_le (m := (i : ℕ) + 1) (by push_cast; exact hh.le)
    · intro hh
      have hreal : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hh
      exact (mul_le_mul_of_nonneg_right hreal Real.pi_div_two_pos.le).trans_lt hcell.1
  · constructor
    · intro hh
      have h := hcell.index_lt (m := (i : ℕ) + 1) (by push_cast; exact hh.le)
      omega
    · intro hh
      have hreal : (j : ℝ) + 1 ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hh 1
      exact hcell.2.trans_le (mul_le_mul_of_nonneg_right hreal Real.pi_div_two_pos.le)

private theorem decide_negative_of_pos_mul {m y : ℝ} (hm : 0 < m) :
    decide (m * y < 0) = decide (y < 0) := by
  have hiff : m * y < 0 ↔ y < 0 := by
    constructor
    · intro h
      have h' : m * y < m * 0 := by simpa only [mul_zero] using h
      exact lt_of_mul_lt_mul_left h' hm.le
    · exact mul_neg_of_pos_of_neg hm
  simp only [hiff]

/-- The reference phase cell determines the true ordinary corner, with
all potentially degenerate coordinates preserved. -/
theorem FiniteContactWitness.phase_corner {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {i : Fin 8}
    (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let r := phaseCell (B.angle (T.frequency i))
    T.denominator i = parityCorner K (quadrantEvenNegative r) (quadrantOddNegative r) := by
  have hw := (T.physical i hi).1
  have ⟨he, ho⟩ := axis_values_of_phase hw (B.value (T.frequency i))
  have hc := (T.phase_cells hs hf D B hi).1.trig_signs
  have hcorner := (T.corner_axes hs hf D hi).2.2.1
  rw [he, ho, decide_negative_of_pos_mul (B.amplitude_pos hw),
    decide_negative_of_pos_mul (div_pos (B.amplitude_pos hw) hw), hc.1, hc.2] at hcorner
  exact hcorner

/-- Between two ordered actual contacts the source phase cell cannot
decrease by more than one. This is a statement about both full sources
on the same independent box. -/
theorem FiniteContactWitness.sourceCells_drop_le_one {K : Box 7}
    (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    {i j : Fin 8} (hi : i ∈ finiteContactIndices (numeratorPoly D.weak))
    (hj : j ∈ finiteContactIndices (numeratorPoly D.weak)) (hij : i < j) :
    phaseCell (rootPhase (T.denominator i) (T.frequency i)) ≤
      phaseCell (rootPhase (T.denominator j) (T.frequency j)) + 1 := by
  let u := phaseCell (rootPhase (T.denominator i) (T.frequency i))
  let v := phaseCell (rootPhase (T.denominator j) (T.frequency j))
  have hi' := T.phase_cells hs hf D B hi
  have hj' := T.phase_cells hs hf D B hj
  have hu : u < 7 := hi'.2.2.2.2.1
  change u ≤ v + 1
  by_contra! hbad
  let k : Fin 6 := ⟨v, by omega⟩
  let l : Fin 6 := ⟨v + 1, by omega⟩
  have hbefore := (sourcePhaseBands_compare hs (T.member i) (T.physical i hi).1
    hi'.2.1 l).1.mpr (show (l : ℕ) < u by exact hbad)
  have hafter := (sourcePhaseBands_compare hs (T.member j) (T.physical j hj).1
    hj'.2.1 k).2.mpr (show v ≤ (k : ℕ) from le_rfl)
  have hbands := sourcePhaseBands_lt hs (T.member j) (T.member i)
    (show k < l from Nat.lt_succ_self v)
  exact (hafter.trans (hbands.trans hbefore)).not_gt (T.ordered i hi j hj hij)

/-- At most three finite contacts can occupy one reference quadrant,
since the entire quadrant uses the same physical corner. -/
theorem FiniteContactWitness.card_quadrant_le_three {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (q : ℕ) : ((finiteContactIndices (numeratorPoly D.weak)).filter
      (fun i ↦ phaseCell (B.angle (T.frequency i)) % 4 = q)).card ≤ 3 := by
  classical
  let I := (finiteContactIndices (numeratorPoly D.weak)).filter
    (fun i ↦ phaseCell (B.angle (T.frequency i)) % 4 = q)
  let f (i : Fin 8) := (T.frequency i) ^ 2
  let a := parityCorner K (quadrantEvenNegative q) (quadrantOddNegative q)
  have ha : K.Contains a := parityCorner_mem K _ _
  have hinj : Set.InjOn f I := by
    intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).1
    have hj' := (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact ((T.ordered i hi' j hj' hlt).ne h).elim
    · exact heq
    · exact ((T.ordered j hj' i hi' hgt).ne h.symm).elim
  obtain ⟨hb, _, _, hweak, _⟩ := weakReference_properties hs D
  change I.card ≤ 3
  rw [← Finset.card_image_of_injOn hinj]
  apply card_pairing_contacts_le ha.1 ha.2.1 (hs a ha) (natDegree_numeratorPoly_le _) hb
    (hweak a ha)
  intro x hx
  obtain ⟨i, hI, rfl⟩ := Finset.mem_image.mp hx
  have ⟨hi, hq⟩ := Finset.mem_filter.mp hI
  have hq' : q % 4 = q := by rw [← hq, Nat.mod_mod]
  have hden : T.denominator i = a := by
    have h := T.phase_corner hs hf D B hi
    simpa only [a, quadrantEvenNegative, quadrantOddNegative, hq, hq'] using h
  have hphys := T.physical i hi
  have hw := hphys.1
  have ⟨he, ho⟩ := physical_height_axes hw.ne' hphys.2.2.2
  refine ⟨sq_pos_of_pos hw, ?_⟩
  have hc := pairing_of_contact_height (f := numeratorPoly D.weak) he ho
  rw [hden, mul_comm (oddAxis (numeratorPoly D.weak)), sub_self, eval_zero, mul_zero] at hc
  simpa only [f, Real.sqrt_sq hw.le] using hc

end

end SPR.N7
