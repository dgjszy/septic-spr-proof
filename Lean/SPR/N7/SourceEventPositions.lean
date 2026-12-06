import SPR.N7.SourcePhaseBands
import Mathlib.Order.Interval.Finset.Fin

/-!
# Position of a physical corner phase in the ordered source events

Each of the six source bands consists of exactly three ordered events.
The root of any corner in that band is one of the two outer events.
Counting strict and weak inequalities separately gives the correct
source-cell bounds even at a simultaneous root and contact.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private def bandBegin (i : Fin 6) : Fin 18 := ⟨3 * (i : ℕ), by omega⟩

private def bandEnd (i : Fin 6) : Fin 18 := ⟨3 * (i : ℕ) + 2, by omega⟩

private theorem between_of_endpoint {x y z : ℝ} (hxy : x ≤ y) (hz : z = x ∨ z = y) :
    x ≤ z ∧ z ≤ y := by
  rcases hz with rfl | rfl
  · exact ⟨le_rfl, hxy⟩
  · exact ⟨hxy, le_rfl⟩

/-- The corner root in a given band lies between the band's first and
last physical events, inclusive. -/
theorem sourcePhaseBands_corner_between {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (e o : Bool) (i : Fin 6) :
    sourceRootEvents K hs (bandBegin i) ≤ sourcePhaseBands hs (parityCorner_mem K e o) i ∧
      sourcePhaseBands hs (parityCorner_mem K e o) i ≤ sourceRootEvents K hs (bandEnd i) := by
  let A := sourceRoots hs (parityCorner_mem K e o)
  let L := sourceRoots hs (parityCorner_mem K false false)
  let H := sourceRoots hs (parityCorner_mem K true true)
  have hEL : e = false → A.even = L.even := by
    intro he
    apply evenRoots_eq_of_evenAxis_eq hs (parityCorner_mem K e o)
    rw [evenAxis_parityCorner, evenAxis_parityCorner, he]
  have hEH : e = true → A.even = H.even := by
    intro he
    apply evenRoots_eq_of_evenAxis_eq hs (parityCorner_mem K e o)
    rw [evenAxis_parityCorner, evenAxis_parityCorner, he]
  have hOL : o = false → A.odd = L.odd := by
    intro ho
    apply oddRoots_eq_of_oddAxis_eq hs (parityCorner_mem K e o)
    rw [oddAxis_parityCorner, oddAxis_parityCorner, ho]
  have hOH : o = true → A.odd = H.odd := by
    intro ho
    apply oddRoots_eq_of_oddAxis_eq hs (parityCorner_mem K e o)
    rw [oddAxis_parityCorner, oddAxis_parityCorner, ho]
  have he (j : Fin 3) : A.even j = L.even j ∨ A.even j = H.even j := by
    rcases Bool.eq_false_or_eq_true e with h | h
    · exact Or.inr (congrFun (hEH h) j)
    · exact Or.inl (congrFun (hEL h) j)
  have ho (j : Fin 3) : A.odd j = L.odd j ∨ A.odd j = H.odd j := by
    rcases Bool.eq_false_or_eq_true o with h | h
    · exact Or.inr (congrFun (hOH h) j)
    · exact Or.inl (congrFun (hOL h) j)
  have hm := (sourceRootEvents_strictMono hs hf).monotone
  fin_cases i
  · exact between_of_endpoint (hm (by decide : (0 : Fin 18) ≤ 2)) (he 0)
  · exact between_of_endpoint (hm (by decide : (3 : Fin 18) ≤ 5)) (ho 0)
  · exact between_of_endpoint (hm (by decide : (6 : Fin 18) ≤ 8)) (he 1).symm
  · exact between_of_endpoint (hm (by decide : (9 : Fin 18) ≤ 11)) (ho 1).symm
  · exact between_of_endpoint (hm (by decide : (12 : Fin 18) ≤ 14)) (he 2)
  · exact between_of_endpoint (hm (by decide : (15 : Fin 18) ≤ 17)) (ho 2)

/-- Membership in a downward-closed set of finite indices is equivalent
to lying strictly below its cardinality. -/
theorem mem_initial_segment_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ ⦃i j⦄, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro hp
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP (Finset.mem_Iic.mp hj) hp⟩
    have hh := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hh
    exact hh
  · intro h
    by_contra hn
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge (fun hij ↦ hn (hP hij (Finset.mem_filter.mp hj).2)))
    have hh := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hh
    exact h.not_ge hh

/-- Source events strictly behind the squared frequency. -/
def sourceEventsBefore {K : Box 7} (hs : K.Stable) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ sourceRootEvents K hs i < x)).card

/-- Source events already reached by the squared frequency, including
a possible simultaneous event. -/
def sourceEventsThrough {K : Box 7} (hs : K.Stable) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ sourceRootEvents K hs i ≤ x)).card

/-- An event is strictly behind a sample exactly when its index is
below the count of strictly earlier events. -/
theorem sourceRootEvent_lt_iff {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (i : Fin 18) (x : ℝ) : sourceRootEvents K hs i < x ↔ (i : ℕ) < sourceEventsBefore hs x :=
  mem_initial_segment_iff (P := fun j ↦ sourceRootEvents K hs j < x)
    (fun {_ _} hij hj ↦ ((sourceRootEvents_strictMono hs hf).monotone hij).trans_lt hj) i

/-- A sample can be preceded by at most the full eighteen source events. -/
theorem sourceEventsBefore_le {K : Box 7} (hs : K.Stable) (x : ℝ) :
    sourceEventsBefore hs x ≤ 18 := by
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The actual corner cell is bounded below by the completed source bands
and above by the bands reached by the sample. -/
theorem source_corner_cell_bounds {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (e o : Bool) {w : ℝ} (hw : 0 < w) {s : ℕ}
    (hc : InPhaseCell s (rootPhase (parityCorner K e o) w)) (hs₇ : s < 7) :
    sourceEventsBefore hs (w ^ 2) / 3 ≤ s ∧ s ≤ (sourceEventsThrough hs (w ^ 2) + 2) / 3 := by
  let r := sourceRootEvents K hs
  let x := w ^ 2
  let low := sourceEventsBefore hs x
  let high := sourceEventsThrough hs x
  have hl : low ≤ 18 := by
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hm := (sourceRootEvents_strictMono hs hf).monotone
  have hbefore (i : Fin 18) : r i < x ↔ (i : ℕ) < low :=
    mem_initial_segment_iff (P := fun i ↦ r i < x) (fun {_ _} hij hj ↦ (hm hij).trans_lt hj) i
  have hthrough (i : Fin 18) : r i ≤ x ↔ (i : ℕ) < high :=
    mem_initial_segment_iff (P := fun i ↦ r i ≤ x) (fun {_ _} hij hj ↦ (hm hij).trans hj) i
  have ha := parityCorner_mem K e o
  constructor
  · change low / 3 ≤ s
    by_contra! h
    let i : Fin 6 := ⟨s, by omega⟩
    have hh : (bandEnd i : ℕ) < low := by change 3 * s + 2 < low; omega
    have hz := (sourcePhaseBands_corner_between hs hf e o i).2.trans_lt ((hbefore _).mpr hh)
    exact (lt_irrefl s) ((sourcePhaseBands_compare hs ha hw hc i).1.mp hz)
  · change s ≤ (high + 2) / 3
    by_contra! h
    let i : Fin 6 := ⟨s - 1, by omega⟩
    have hh : ¬ (bandBegin i : ℕ) < high := by change ¬ 3 * (s - 1) < high; omega
    have hz := (lt_of_not_ge (fun hle ↦ hh ((hthrough _).mp hle))).trans_le
      (sourcePhaseBands_corner_between hs hf e o i).1
    have hlt := (sourcePhaseBands_compare hs ha hw hc i).2.mp hz
    change s ≤ s - 1 at hlt
    omega

/-- The source-band count bound applied to an actual canonical row. The
upper count includes an unselected root at exactly the same frequency. -/
theorem FiniteContactWitness.source_event_cells {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {i : Fin 8}
    (hi : i ∈ finiteContactIndices (numeratorPoly D.weak)) :
    let w := T.frequency i
    let s := phaseCell (rootPhase (T.denominator i) w)
    sourceEventsBefore hs (w ^ 2) / 3 ≤ s ∧
      s ≤ (sourceEventsThrough hs (w ^ 2) + 2) / 3 := by
  let r := phaseCell (B.angle (T.frequency i))
  have hs' := T.phase_cells hs hf D B hi
  have heq := T.phase_corner hs hf D B hi
  have hcell := hs'.2.1
  have hmax := hs'.2.2.2.2.1
  dsimp only at heq ⊢
  rw [heq] at hcell hmax ⊢
  exact source_corner_cell_bounds hs hf (quadrantEvenNegative r) (quadrantOddNegative r)
    (T.physical i hi).1 hcell hmax

end

end SPR.N7
