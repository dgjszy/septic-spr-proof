import SPR.N7.EventSigns
import SPR.N7.ComparisonSignVariation

/-!
# Real witnesses for the comparison sign-change counters

At a strict change the intermediate value theorem produces a positive
root after the last known sign. Unknown samples leave the last known
sign in place. The witnesses stay distinct, including when a separate
degree is reserved for an actual root at the origin.
-/

namespace SPR.N7

open Polynomial EventSign

noncomputable section

/-- The counted changes have distinct positive root witnesses. The
last nonzero reading has a sample at or below the given bound, beyond
all the witnesses found so far. -/
def SieveChanges.Realizes (c : SieveChanges) (i : Fin 7) (p : ℝ[X]) (bound : ℝ) : Prop :=
  ∃ roots : Finset ℝ, roots.card = c.count i ∧
    (∀ r ∈ roots, 0 < r ∧ p.eval r = 0) ∧
    (c.last i ≠ .zero → ∃ u, 0 ≤ u ∧ u ≤ bound ∧ ofReal (p.eval u) = c.last i ∧
      ∀ r ∈ roots, r < u) ∧
    (c.last i = .zero → roots = ∅)

/-- Before reading any sample there are no changes or root witnesses. -/
theorem SieveChanges.realizes_initial {s : ComparisonSigns} {i : Fin 7} (p : ℝ[X])
    {x : ℝ} (hx : 0 ≤ x) (h : (s i).Reads (p.eval x)) :
    SieveChanges.Realizes ⟨s, fun _ ↦ 0⟩ i p x := by
  refine ⟨∅, rfl, by simp, ?_, fun _ ↦ rfl⟩
  intro hne
  exact ⟨x, hx, le_rfl, h.resolve_left hne, by simp⟩

private theorem mul_neg_of_different_signs {x y : ℝ} (hx : ofReal x ≠ .zero)
    (hy : ofReal y ≠ .zero) (hxy : ofReal x ≠ ofReal y) : x * y < 0 := by
  have hx' : x ≠ 0 := fun h ↦ hx (ofReal_eq_zero.mpr h)
  have hy' : y ≠ 0 := fun h ↦ hy (ofReal_eq_zero.mpr h)
  rcases lt_or_gt_of_ne hx' with hx' | hx'
  · rcases lt_or_gt_of_ne hy' with hy' | hy'
    · exact (hxy ((ofReal_eq_neg.mpr hx').trans (ofReal_eq_neg.mpr hy').symm)).elim
    · exact mul_neg_of_neg_of_pos hx' hy'
  · rcases lt_or_gt_of_ne hy' with hy' | hy'
    · exact mul_neg_of_pos_of_neg hx' hy'
    · exact (hxy ((ofReal_eq_pos.mpr hx').trans (ofReal_eq_pos.mpr hy').symm)).elim

/-- One correctly read sample preserves the real witnesses for the
updated sign counter, regardless of whether the readout is strict. -/
theorem SieveChanges.Realizes.read {c : SieveChanges} {i : Fin 7} {p : ℝ[X]}
    {bound x : ℝ} (hc : c.Realizes i p bound) (hbx : bound < x) (hx : 0 ≤ x)
    {s : ComparisonSigns} (hs : (s i).Reads (p.eval x)) : (c.read s).Realizes i p x := by
  classical
  obtain ⟨roots, hcard, hroots, hlast, hnone⟩ := hc
  by_cases hn : s i = .zero
  · refine ⟨roots, ?_, hroots, ?_, ?_⟩
    · simpa [SieveChanges.read, hn] using hcard
    · intro hne
      have hne' : c.last i ≠ .zero := by simpa [SieveChanges.read, hn] using hne
      obtain ⟨u, hu, hub, huval, hru⟩ := hlast hne'
      exact ⟨u, hu, hub.trans hbx.le, by simpa [SieveChanges.read, hn] using huval, hru⟩
    · intro hzero
      exact hnone (by simpa [SieveChanges.read, hn] using hzero)
  · have hsx := hs.resolve_left hn
    have hnew : (c.read s).last i = s i := by simp [SieveChanges.read, hn]
    by_cases hzero : c.last i = .zero
    · have hr := hnone hzero
      refine ⟨roots, ?_, hroots, ?_, ?_⟩
      · simpa [SieveChanges.read, hzero] using hcard
      · intro _
        exact ⟨x, hx, le_rfl, hsx.trans hnew.symm, by simp [hr]⟩
      · rw [hnew]
        exact fun h ↦ (hn h).elim
    · obtain ⟨u, hu, hub, huval, hru⟩ := hlast hzero
      have hux := hub.trans_lt hbx
      by_cases he : c.last i = s i
      · refine ⟨roots, ?_, hroots, ?_, ?_⟩
        · simpa [SieveChanges.read, he] using hcard
        · intro _
          exact ⟨x, hx, le_rfl, hsx.trans hnew.symm, fun r hr ↦ (hru r hr).trans hux⟩
        · rw [hnew]
          exact fun h ↦ (hn h).elim
      · have hnprod : p.eval u * p.eval x < 0 := by
          apply mul_neg_of_different_signs
          · rwa [huval]
          · rwa [hsx]
          · rwa [huval, hsx]
        obtain ⟨r, hr, hrval⟩ := exists_root_between hux hnprod
        have hrnew : r ∉ roots := fun hin ↦ hr.1.not_gt (hru r hin)
        refine ⟨insert r roots, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hrnew, hcard]
          simp [SieveChanges.read, hzero, hn, he]
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ⟨hu.trans_lt hr.1, hrval⟩
          · exact hroots v hv
        · intro _
          refine ⟨x, hx, le_rfl, hsx.trans hnew.symm, ?_⟩
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hr.2
          · exact (hru v hv).trans hux
        · rw [hnew]
          exact fun h ↦ (hn h).elim

/-- The number of inferred sign changes cannot exceed the degree. -/
theorem SieveChanges.Realizes.count_le_degree {c : SieveChanges} {i : Fin 7}
    {p : ℝ[X]} {bound : ℝ} (hc : c.Realizes i p bound) (hp : p ≠ 0) :
    c.count i ≤ p.natDegree := by
  obtain ⟨roots, hcount, hr, _, _⟩ := hc
  rw [← hcount]
  exact card_simple_roots_le_degree hp roots (fun r hr' ↦ (hr r hr').2)

/-- A genuine zero at the origin uses one more degree than the count
of strict changes seen at nonnegative samples. -/
theorem SieveChanges.Realizes.count_add_one_le_degree {c : SieveChanges} {i : Fin 7}
    {p : ℝ[X]} {bound : ℝ} (hc : c.Realizes i p bound) (hp : p ≠ 0) (hzero : p.eval 0 = 0) :
    c.count i + 1 ≤ p.natDegree := by
  obtain ⟨roots, hcount, hr, _, _⟩ := hc
  have hnot : (0 : ℝ) ∉ roots := fun hz ↦ (lt_irrefl 0) (hr 0 hz).1
  rw [← hcount, ← Finset.card_insert_of_notMem hnot]
  apply card_simple_roots_le_degree hp
  intro r h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact hzero
  · exact (hr r h).2

/-- The event reading and the following open-cell reading of a
transition account for real roots of the same polynomial. -/
theorem SieveChanges.Realizes.advance {c : SieveChanges} {i : Fin 7} {p : ℝ[X]}
    {bound x y : ℝ} (hc : c.Realizes i p bound) {e : SieveEdge}
    (hbx : bound < x) (hxy : x < y) (hx : 0 ≤ x)
    (he : (e.signs i).Reads (p.eval x))
    (hy : (readComparisonSigns (quadrantSigns e.next.reference).1
      (quadrantSigns e.next.reference).2 (sourceSigns e.next.source) none i).Reads (p.eval y)) :
    (c.advance e).Realizes i p y := by
  have h := (hc.read hbx hx he).read hxy (hx.trans hxy.le) hy
  simpa only [SieveChanges.advance, Prod.eta] using h

/-- A synthetic terminal readout uses at most one extra degree. This
allows the tail budget to account for a missing highest coefficient. -/
theorem SieveChanges.read_count_le_add_one (c : SieveChanges) (s : ComparisonSigns) (i : Fin 7) :
    (c.read s).count i ≤ c.count i + 1 := by
  simp only [SieveChanges.read]
  split_ifs <;> omega

/-- Inserting an initial sign in a channel that originally had no
reading changes at most one count. Before the first strict reading
the two last signs may differ and neither counter has spent that degree. -/
def SieveChanges.InitialAllowance (c d : SieveChanges) (i : Fin 7) : Prop :=
  (c.last i = d.last i ∧ c.count i ≤ d.count i + 1) ∨
    (d.last i = .zero ∧ c.count i ≤ d.count i)

theorem SieveChanges.InitialAllowance.read {c d : SieveChanges} {i : Fin 7}
    (hc : c.InitialAllowance d i) (s : ComparisonSigns) :
    (c.read s).InitialAllowance (d.read s) i := by
  rcases hc with ⟨he, hc⟩ | ⟨hz, hc⟩
  · apply Or.inl
    constructor
    · simp only [SieveChanges.read, he]
    · simp only [SieveChanges.read, he]
      split_ifs <;> omega
  · by_cases hs : s i = .zero
    · apply Or.inr
      simpa [SieveChanges.read, hs] using And.intro hz hc
    · apply Or.inl
      refine ⟨by simp [SieveChanges.read, hs], ?_⟩
      have ht := c.read_count_le_add_one s i
      have hd : (d.read s).count i = d.count i := by simp [SieveChanges.read, hz]
      omega

theorem SieveChanges.InitialAllowance.count_le_add_one {c d : SieveChanges} {i : Fin 7}
    (hc : c.InitialAllowance d i) : c.count i ≤ d.count i + 1 := by
  rcases hc with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exact h.trans (Nat.le_add_right _ _)

end

end SPR.N7
