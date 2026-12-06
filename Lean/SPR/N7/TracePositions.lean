import SPR.N7.TraceEvents
import SPR.N7.ReferenceEventSigns

/-!
# The states immediately before and after real events

Each of the three monotone event families contributes an initial
segment of its finite index set. Across a distinct trace point a
counter increases by one exactly when its family contains that point.
Counters stay fixed between consecutive distinct locations.
-/

namespace SPR.N7

open Polynomial SPR.General

noncomputable section

/-- The number of events in an ordered family strictly before the sample. -/
def eventsBefore {n : ℕ} (t : Fin n → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ t i < x)).card

/-- The number of events in an ordered family at or before the sample. -/
def eventsThrough {n : ℕ} (t : Fin n → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i ↦ t i ≤ x)).card

theorem event_lt_iff {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) (x : ℝ) (i : Fin n) :
    t i < x ↔ (i : ℕ) < eventsBefore t x :=
  mem_initial_segment_iff (fun {_ _} hij hj ↦ (ht hij).trans_lt hj) i

theorem eventsBefore_le {n : ℕ} (t : Fin n → ℝ) (x : ℝ) : eventsBefore t x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

theorem eventsBefore_eq_at_event {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n) :
    eventsBefore t (t i) = (i : ℕ) := by
  have h : Finset.univ.filter (fun j ↦ t j < t i) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, ht.lt_iff_lt]
  rw [eventsBefore, h, Fin.card_Iio]

theorem eventsThrough_eq_at_event {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n) :
    eventsThrough t (t i) = (i : ℕ) + 1 := by
  have h : Finset.univ.filter (fun j ↦ t j ≤ t i) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, ht.le_iff_le]
  rw [eventsThrough, h, Fin.card_Iic]

/-- Two samples with no event strictly between them have the same counts
after the first sample and before the second sample. -/
theorem eventsThrough_eq_eventsBefore_of_gap {n : ℕ} (t : Fin n → ℝ) {x y : ℝ} (hxy : x < y)
    (hgap : ∀ i, ¬ (x < t i ∧ t i < y)) : eventsThrough t x = eventsBefore t y := by
  unfold eventsThrough eventsBefore
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi ↦ hi.trans_lt hxy, fun hi ↦ ?_⟩
  exact le_of_not_gt (fun h ↦ hgap i ⟨h, hi⟩)

theorem eventsThrough_eq_eventsBefore_of_no_event {n : ℕ} (t : Fin n → ℝ) {x : ℝ}
    (hx : ∀ i, t i ≠ x) : eventsThrough t x = eventsBefore t x := by
  unfold eventsThrough eventsBefore
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ lt_of_le_of_ne h (hx i), le_of_lt⟩

/-- Each family advances its counter precisely when one of its
distinct events occurs at this location. -/
theorem eventsThrough_eq_eventsBefore_add {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (x : ℝ) :
    eventsThrough t x = eventsBefore t x + if ∃ i, t i = x then 1 else 0 := by
  by_cases hx : ∃ i, t i = x
  · rw [if_pos hx]
    obtain ⟨i, rfl⟩ := hx
    rw [eventsThrough_eq_at_event ht, eventsBefore_eq_at_event ht]
  · rw [if_neg hx, add_zero]
    exact eventsThrough_eq_eventsBefore_of_no_event t (fun i h ↦ hx ⟨i, h⟩)

/-- An open reference quadrant is the starting quadrant plus the
number of reference roots strictly behind the sample. -/
theorem ReferencePhase.cell_eq_of_count {b : ℝ[X]} (B : ReferencePhase b)
    {x : ℝ} (hx : 0 < x) {r : ℕ} (h : InPhaseCell r (B.angle (Real.sqrt x)))
    (hb : 2 ≤ b.natDegree) :
    r = (if B.origin then 1 else 0) + eventsBefore B.rootEvent x := by
  let lo : ℕ := if B.origin then 1 else 0
  have ⟨hlo, hhi⟩ := B.angle_bounds hb (Real.sqrt_pos.mpr hx)
  have h₀ : lo ≤ r := h.index_le hlo.le
  have h₁ : r < b.natDegree := h.index_lt hhi.le
  have hcore := B.core_degree
  let n := eventsBefore B.rootEvent x
  have hn : n ≤ B.rootCount := eventsBefore_le _ _
  have hcmp (i : Fin B.rootCount) : (i : ℕ) < n ↔ lo + (i : ℕ) + 1 ≤ r := by
    rw [← event_lt_iff B.rootEvent_strictMono.monotone]
    have hh := (B.rootEvent_compare i (Real.sqrt_pos.mpr hx) h).1
    rw [Real.sq_sqrt hx.le] at hh
    simpa only [ReferencePhase.rootLevel, lo, Nat.add_comm, Nat.add_left_comm] using hh
  change r = lo + n
  rcases lt_trichotomy r (lo + n) with hlt | he | hgt
  · let i : Fin B.rootCount := ⟨r - lo, by omega⟩
    have h' := (hcmp i).mp (show (i : ℕ) < n by exact Nat.sub_lt_left_of_lt_add h₀ hlt)
    change lo + (r - lo) + 1 ≤ r at h'
    omega
  · exact he
  · have hlt : n < B.rootCount := by
      unfold ReferencePhase.rootCount
      omega
    let i : Fin B.rootCount := ⟨n, hlt⟩
    have h' := (hcmp i).mpr (by change lo + n + 1 ≤ r; omega)
    exact (lt_irrefl n h').elim

/-- Squared frequency of an actual contact indexed in its phase word. -/
def FiniteContactWitness.wordEvent {K : Box 7} {b : ℝ[X]} (T : FiniteContactWitness K b)
    (i : Fin (physicalPhaseWordKind b).rows) : ℝ :=
  (T.frequency ((physicalPhaseWordKind b).rowIndex i)) ^ 2

theorem FiniteContactWitness.wordEvent_strictMono {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) :
    StrictMono T.wordEvent := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  have hmem (i : Fin k.rows) : k.rowIndex i ∈ finiteContactIndices (numeratorPoly D.weak) := by
    rw [(physicalPhaseWordKind_geometry hs hf D B).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  intro i j hij
  exact T.ordered _ (hmem i) _ (hmem j) (k.rowIndex_strictMono hij)

/-- The physical trace is precisely the union of the images of the
three ordered event families. -/
theorem physicalTrace_eq_wordEvent_union {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) :
    physicalTrace hs B T = Finset.univ.image B.rootEvent ∪
      Finset.univ.image (sourceRootEvents K hs) ∪ Finset.univ.image T.wordEvent := by
  unfold physicalTrace
  rw [(physicalPhaseWordKind_geometry hs hf D B).1, Finset.image_image]
  rfl

/-- The actual reference quadrant, physical-root count and word position
before a squared-frequency location. -/
def physicalPositionBefore {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) (x : ℝ) : SievePosition :=
  ⟨(physicalPhaseWordKind b).firstCell + eventsBefore B.rootEvent x,
    eventsBefore (sourceRootEvents K hs) x, eventsBefore T.wordEvent x⟩

/-- The same three counts after all events at this location have passed. -/
def physicalPositionThrough {K : Box 7} (hs : K.Stable) {b : ℝ[X]}
    (B : ReferencePhase b) (T : FiniteContactWitness K b) (x : ℝ) : SievePosition :=
  ⟨(physicalPhaseWordKind b).firstCell + eventsThrough B.rootEvent x,
    eventsThrough (sourceRootEvents K hs) x, eventsThrough T.wordEvent x⟩

/-- The reference cell number at a positive sample off reference roots
is the reference coordinate of the actual search state. -/
theorem ReferencePhase.cell_eq_physicalPositionBefore {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {x : ℝ} (hx : 0 < x) {r : ℕ}
    (h : InPhaseCell r (B.angle (Real.sqrt x))) :
    r = (physicalPositionBefore hs B T x).reference := by
  obtain ⟨_, hd, _, _, _⟩ := weakReference_properties hs D
  have hb : 2 ≤ (numeratorPoly D.weak).natDegree := by omega
  have he := B.cell_eq_of_count hx h hb
  rw [← (physicalPhaseWordKind_geometry hs hf D B).2.1] at he
  exact he

/-- The state immediately following one location is the state before any
later location with no intervening events in the physical trace. -/
theorem physicalPosition_gap {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) {x y : ℝ} (hxy : x < y)
    (hgap : ∀ t ∈ physicalTrace hs B T, ¬ (x < t ∧ t < y)) :
    physicalPositionThrough hs B T x = physicalPositionBefore hs B T y := by
  rw [physicalTrace_eq_wordEvent_union hs hf D T B] at hgap
  have hR (i : Fin B.rootCount) :
      B.rootEvent i ∈ Finset.univ.image B.rootEvent ∪
        Finset.univ.image (sourceRootEvents K hs) ∪ Finset.univ.image T.wordEvent :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hS (i : Fin 18) :
      sourceRootEvents K hs i ∈ Finset.univ.image B.rootEvent ∪
        Finset.univ.image (sourceRootEvents K hs) ∪ Finset.univ.image T.wordEvent :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hC (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) :
      T.wordEvent i ∈ Finset.univ.image B.rootEvent ∪
        Finset.univ.image (sourceRootEvents K hs) ∪ Finset.univ.image T.wordEvent :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  unfold physicalPositionThrough physicalPositionBefore
  rw [eventsThrough_eq_eventsBefore_of_gap _ hxy (fun _ ↦ hgap _ (hR _)),
    eventsThrough_eq_eventsBefore_of_gap _ hxy (fun _ ↦ hgap _ (hS _)),
    eventsThrough_eq_eventsBefore_of_gap _ hxy (fun _ ↦ hgap _ (hC _))]

/-- The three counters advance by the event memberships, with any
coincident events advancing together. -/
theorem physicalPositionThrough_eq_add {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) (T : FiniteContactWitness K (numeratorPoly D.weak))
    (B : ReferencePhase (numeratorPoly D.weak)) (x : ℝ) :
    let before := physicalPositionBefore hs B T x
    physicalPositionThrough hs B T x =
      ⟨before.reference + (if ∃ i, B.rootEvent i = x then 1 else 0),
        before.source + (if ∃ i, sourceRootEvents K hs i = x then 1 else 0),
        before.contact + (if ∃ i, T.wordEvent i = x then 1 else 0)⟩ := by
  dsimp only [physicalPositionBefore, physicalPositionThrough]
  rw [eventsThrough_eq_eventsBefore_add B.rootEvent_strictMono,
    eventsThrough_eq_eventsBefore_add (sourceRootEvents_strictMono hs hf),
    eventsThrough_eq_eventsBefore_add (T.wordEvent_strictMono hs hf D B), Nat.add_assoc]

end

end SPR.N7
