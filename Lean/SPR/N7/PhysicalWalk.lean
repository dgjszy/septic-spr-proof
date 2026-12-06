import SPR.N7.TraceContactTransitions
import SPR.N7.SampledWalk

/-!
# The chronological walk through the actual trace

Sorting the trace gives one finite edge per distinct location. A sample
in each open gap supplies the post-edge sign readout. The initial
counts are read at zero and the final counts exhaust the three event
families.
-/

namespace SPR.N7

open Polynomial SPR.General

noncomputable section

variable {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))

include hf

private theorem mem_physicalTrace_iff_events {x : ℝ} :
    x ∈ physicalTrace hs B T ↔ (∃ i, B.rootEvent i = x) ∨
      (∃ i, sourceRootEvents K hs i = x) ∨ (∃ i, T.wordEvent i = x) := by
  rw [physicalTrace_eq_wordEvent_union hs hf D T B]
  simp [Finset.mem_image, or_assoc]

private theorem physicalPosition_fixed {x : ℝ} (hx : x ∉ physicalTrace hs B T) :
    physicalPositionThrough hs B T x = physicalPositionBefore hs B T x := by
  have hn := mt (mem_physicalTrace_iff_events hs hf D T B).mpr hx
  rw [physicalPositionThrough_eq_add hs hf D T B]
  simp only [not_or] at hn
  simp only [hn.1, hn.2.1, hn.2.2, if_false, add_zero]

omit hf in
private theorem eventsBefore_full {n : ℕ} (t : Fin n → ℝ) {x : ℝ} (h : ∀ i, t i < x) :
    eventsBefore t x = n := by
  simp [eventsBefore, h]

omit hf in
private theorem eventsBefore_empty {n : ℕ} (t : Fin n → ℝ) {x : ℝ} (h : ∀ i, x ≤ t i) :
    eventsBefore t x = 0 := by
  simp [eventsBefore, fun i ↦ not_lt.mpr (h i)]

private theorem physicalPosition_finish {x : ℝ} (hx : ∀ y ∈ physicalTrace hs B T, y < x) :
    let k := physicalPhaseWordKind (numeratorPoly D.weak)
    physicalPositionBefore hs B T x = ⟨k.lastCell, 18, (T.phaseWord B).length⟩ := by
  let k := physicalPhaseWordKind (numeratorPoly D.weak)
  have hmem {z} := (mem_physicalTrace_iff_events hs hf D T B (x := z)).mpr
  have hR (i : Fin B.rootCount) := hx _ (hmem (Or.inl ⟨i, rfl⟩))
  have hS (i : Fin 18) := hx _ (hmem (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hC (i : Fin k.rows) := hx _ (hmem (Or.inr (Or.inr ⟨i, rfl⟩)))
  have hp : k.firstCell + B.rootCount = k.lastCell := by
    obtain ⟨_, hfirst, hlast⟩ := physicalPhaseWordKind_geometry hs hf D B
    obtain ⟨_, hd, _, _, _⟩ := weakReference_properties hs D
    have hc := B.core_degree
    change k.firstCell = _ at hfirst
    change k.lastCell + 1 = _ at hlast
    unfold ReferencePhase.rootCount
    have hb : (if B.origin then (1 : ℕ) else 0) ≤ 1 := by split <;> decide
    omega
  change physicalPositionBefore hs B T x = ⟨k.lastCell, 18, (T.phaseWord B).length⟩
  unfold physicalPositionBefore
  rw [eventsBefore_full _ hR, eventsBefore_full _ hS, eventsBefore_full _ hC]
  change SievePosition.mk (k.firstCell + B.rootCount) 18 k.rows =
    SievePosition.mk k.lastCell 18 (T.phaseWord B).length
  rw [hp, FiniteContactWitness.phaseWord, List.length_ofFn]

private theorem physicalPosition_start :
    physicalPositionBefore hs B T 0 =
      ⟨(physicalPhaseWordKind (numeratorPoly D.weak)).firstCell, 0, 0⟩ := by
  have hmem {z} := (mem_physicalTrace_iff_events hs hf D T B (x := z)).mpr
  have hC (i : Fin (physicalPhaseWordKind (numeratorPoly D.weak)).rows) :
      0 ≤ T.wordEvent i := (physicalTrace_pos hs B T (hmem (Or.inr (Or.inr ⟨i, rfl⟩)))).le
  unfold physicalPositionBefore
  rw [eventsBefore_empty _ (fun i ↦ (B.rootEvent_pos i).le),
    eventsBefore_empty _ (fun i ↦ (sourceRootEvents_pos hs i).le), eventsBefore_empty _ hC, add_zero]

omit hf in
private theorem sample_after {x : ℝ} {xs : List ℝ}
    (h : (x :: xs).Pairwise (· < ·)) : ∃ y, x < y ∧ ∀ z ∈ xs, y < z := by
  cases xs with
  | nil => exact ⟨x + 1, by linarith, by simp⟩
  | cons a l =>
    have hxa : x < a := (List.pairwise_cons.mp h).1 a (by simp)
    refine ⟨(x + a) / 2, by linarith, ?_⟩
    intro z hz
    have hz' : a ≤ z := by
      rcases List.mem_cons.mp hz with rfl | hm
      · rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 z hm).le
    linarith

private theorem sampledWalk_suffix (l : List ℝ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ∉ physicalTrace hs B T) (hord : l.Pairwise (· < ·))
    (hl : ∀ z, z ∈ l ↔ z ∈ physicalTrace hs B T ∧ t < z) :
    ∃ es, es.length = l.length ∧
      SampledWalk (physicalPhaseWordKind (numeratorPoly D.weak)) T.firstHeightPositive
        (T.phaseWord B) (comparisonPolynomial K (numeratorPoly D.weak))
        (physicalPositionBefore hs B T t) t es := by
  induction l generalizing t with
  | nil =>
    have hfinal (z : ℝ) (hz : z ∈ physicalTrace hs B T) : z < t := by
      refine lt_of_le_of_ne (le_of_not_gt fun hlt ↦ List.not_mem_nil ((hl z).mpr ⟨hz, hlt⟩)) ?_
      rintro rfl
      exact htn hz
    refine ⟨[], rfl, ?_⟩
    rw [physicalPosition_finish hs hf D T B hfinal]
    exact SampledWalk.done rfl rfl rfl
  | cons x l ih =>
    have ⟨hx, htx⟩ := (hl x).mp (by simp)
    have hxn := (physicalTrace_pos hs B T hx).le
    have hlater (z : ℝ) : z ∈ l ↔ z ∈ physicalTrace hs B T ∧ x < z := by
      constructor
      · intro hz
        exact ⟨((hl z).mp (List.mem_cons_of_mem _ hz)).1, (List.pairwise_cons.mp hord).1 z hz⟩
      · rintro ⟨hz, hxz⟩
        exact (List.mem_cons.mp ((hl z).mpr ⟨hz, htx.trans hxz⟩)).resolve_left hxz.ne'
    obtain ⟨y, hxy, hy⟩ := sample_after hord
    have hlate (z : ℝ) : z ∈ l ↔ z ∈ physicalTrace hs B T ∧ y < z :=
      ⟨fun hz ↦ ⟨((hlater z).mp hz).1, hy z hz⟩,
        fun hz ↦ (hlater z).mpr ⟨hz.1, hxy.trans hz.2⟩⟩
    have hyn : y ∉ physicalTrace hs B T := fun hyt ↦
      (lt_irrefl y) (hy y ((hlater y).mpr ⟨hyt, hxy⟩))
    have hbefore : physicalPositionBefore hs B T t = physicalPositionBefore hs B T x := by
      rw [← physicalPosition_fixed hs hf D T B htn]
      apply physicalPosition_gap hs hf D T B htx
      intro z hz ⟨htz, hzx⟩
      rcases List.mem_cons.mp ((hl z).mpr ⟨hz, htz⟩) with rfl | hm
      · exact hzx.false
      · exact (lt_asymm hzx) ((hlater z).mp hm).2
    have hafter : physicalPositionThrough hs B T x = physicalPositionBefore hs B T y := by
      apply physicalPosition_gap hs hf D T B hxy
      intro z hz ⟨hxz, hzy⟩
      exact (lt_asymm hzy) (hy z ((hlater z).mpr ⟨hz, hxz⟩))
    obtain ⟨e, he, hn, hr⟩ := exists_physicalEdge hs hf D T B hx
    obtain ⟨es, hlen, hw⟩ := ih (hxn.trans hxy.le) hyn (List.pairwise_cons.mp hord).2 hlate
    have hend := hn.trans hafter
    have hgap (i : Fin 7) := comparison_readout_open_trace hs hf D T B (hxn.trans_lt hxy) hyn i
    rw [← hend] at hw
    rw [hbefore]
    refine ⟨e :: es, by simp [hlen], SampledWalk.step htx hxn hxy he hr (fun i ↦ ?_) hw⟩
    simpa only [hend] using hgap i

include hs in
/-- Sorting and sampling the whole physical trace yields a finite
walk of length at most 32 starting at the actual initial counters. -/
theorem exists_physical_sampledWalk :
    let k := physicalPhaseWordKind (numeratorPoly D.weak)
    ∃ es, es.length ≤ 32 ∧ SampledWalk k T.firstHeightPositive (T.phaseWord B)
      (comparisonPolynomial K (numeratorPoly D.weak)) ⟨k.firstCell, 0, 0⟩ 0 es := by
  let s := physicalTrace hs B T
  let l := s.sort (· ≤ ·)
  have hl : l.Pairwise (· < ·) :=
    ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hzero : (0 : ℝ) ∉ s := fun h ↦ (lt_irrefl 0) (physicalTrace_pos hs B T h)
  have hm (z : ℝ) : z ∈ l ↔ z ∈ s ∧ 0 < z := by
    rw [Finset.mem_sort]
    exact ⟨fun h ↦ ⟨h, physicalTrace_pos hs B T h⟩, And.left⟩
  obtain ⟨es, hlen, hw⟩ := sampledWalk_suffix hs hf D T B l le_rfl hzero hl hm
  rw [physicalPosition_start hs hf D T B] at hw
  have hlen' : es.length = s.card := hlen.trans (Finset.length_sort _)
  exact ⟨es, hlen'.trans_le (physicalTrace_card_le hs B T (natDegree_numeratorPoly_le _)), hw⟩

end

end SPR.N7
