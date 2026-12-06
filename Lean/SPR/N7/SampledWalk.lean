import SPR.N7.ComparisonChangeCounts

/-!
# Turning real sign samples into a budgeted finite path

Each admitted edge is read at a nonnegative event, then at a point
of the following open gap. Accurate endpoint reads take ordinary
root witnesses. A synthetic endpoint consumes a degree only when
a zero at the origin or a missing top coefficient provides it.
-/

namespace SPR.N7

open Polynomial EventSign Filter

noncomputable section

/-- A walk through ordered real samples, before charging the endpoint
sign-change budgets. -/
inductive SampledWalk (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (P : Fin 7 → ℝ[X]) : SievePosition → ℝ → List SieveEdge → Prop
  | done {p t} (hr : p.reference = k.lastCell) (hs : p.source = 18)
      (hc : p.contact = word.length) : SampledWalk k first word P p t []
  | step {p t x y e es} (hb : t < x) (hx : 0 ≤ x) (hy : x < y)
      (hEdge : e ∈ sieveEdges k first word p)
      (hEvent : ∀ i, (e.signs i).Reads ((P i).eval x))
      (hGap : ∀ i, (readComparisonSigns (quadrantSigns e.next.reference).1
        (quadrantSigns e.next.reference).2 (sourceSigns e.next.source) none i).Reads ((P i).eval y))
      (hRest : SampledWalk k first word P e.next y es) : SampledWalk k first word P p t (e :: es)

/-- The endpoint conditions that authorize the finite comparison
counts for a particular nonzero polynomial. -/
structure ComparisonEndpointBudget (p : ℝ[X]) (cap : ℕ) (origin tail : EventSign) : Prop where
  ne_zero : p ≠ 0
  degree : p.natDegree ≤ cap
  origin_read : origin.Reads (p.eval 0) ∨ p.eval 0 = 0
  tail_read : (∀ᶠ x : ℝ in atTop, tail.Reads (p.eval x)) ∨ p.natDegree < cap

private def CountsFollow (c d : SieveChanges) (P : Fin 7 → ℝ[X]) (k : PhaseWordKind) : Prop :=
  ∀ i, let h := (startSigns k i).Reads ((P i).eval 0)
    (h → c.last i = d.last i ∧ c.count i = d.count i) ∧
      (¬ h → c.InitialAllowance d i)

private theorem CountsFollow.read {c d : SieveChanges} {P : Fin 7 → ℝ[X]} {k : PhaseWordKind}
    (h : CountsFollow c d P k) (s : ComparisonSigns) : CountsFollow (c.read s) (d.read s) P k := by
  intro i
  obtain ⟨h₁, h₂⟩ := h i
  constructor
  · intro hi
    obtain ⟨hl, hc⟩ := h₁ hi
    simp [SieveChanges.read, hl, hc]
  · intro hi
    exact (h₂ hi).read s

private theorem CountsFollow.advance {c d : SieveChanges} {P : Fin 7 → ℝ[X]} {k : PhaseWordKind}
    (h : CountsFollow c d P k) (e : SieveEdge) : CountsFollow (c.advance e) (d.advance e) P k := by
  unfold SieveChanges.advance
  exact (h.read e.signs).read _

private theorem count_le_natDegree {c d : SieveChanges} {P : Fin 7 → ℝ[X]} {k : PhaseWordKind}
    {t : ℝ} (h : CountsFollow c d P k) (i : Fin 7)
    (hd : d.Realizes i (P i) t)
    (hb : ComparisonEndpointBudget (P i) (degreeCaps k i) (startSigns k i) (tailSigns k i)) :
    c.count i ≤ (P i).natDegree := by
  by_cases hi : (startSigns k i).Reads ((P i).eval 0)
  · rw [((h i).1 hi).2]
    exact hd.count_le_degree hb.ne_zero
  · have hd' := hd.count_add_one_le_degree hb.ne_zero (hb.origin_read.resolve_left hi)
    exact ((h i).2 hi).count_le_add_one.trans hd'

/-- The Boolean budget is equivalent to the seven degree inequalities. -/
theorem SieveChanges.within_iff {c : SieveChanges} {k : PhaseWordKind} :
    c.within k = true ↔ ∀ i, c.count i ≤ degreeCaps k i := by
  simp only [SieveChanges.within, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i ↦ h i (List.mem_finRange i), fun h i _ ↦ h i⟩

private theorem sieveEdges_empty_at_end {k : PhaseWordKind} {first : Bool} {word : List ℕ}
    {p : SievePosition} (hr : p.reference = k.lastCell) (hs : p.source = 18)
    (hc : p.contact = word.length) : sieveEdges k first word p = [] := by
  have hsource : sourceChannels[p.source]? = none := by
    rw [List.getElem?_eq_none_iff, hs]
    decide
  have hword : word[p.contact]? = none := List.getElem?_eq_none (by omega)
  cases h : quadrantSigns p.reference
  simp [sieveEdges, h, hr, hsource, hword]

private theorem SampledWalk.with_budgets {k : PhaseWordKind} {first : Bool} {word : List ℕ}
    {P : Fin 7 → ℝ[X]} {p : SievePosition} {t : ℝ} {es : List SieveEdge}
    (h : SampledWalk k first word P p t es)
    (budget : ∀ i, ComparisonEndpointBudget (P i) (degreeCaps k i)
      (startSigns k i) (tailSigns k i)) {c d : SieveChanges}
    (hc : CountsFollow c d P k)
    (hd : ∀ i, d.Realizes i (P i) t) :
    SievePath k first word p c es := by
  induction h generalizing c d with
  | @done p bound hr hs hw =>
    have huntil (i : Fin 7) := count_le_natDegree hc i (hd i) (budget i)
    refine SievePath.done (SieveChanges.within_iff.mpr (fun i ↦ (huntil i).trans (budget i).degree))
      hr hs hw (SieveChanges.within_iff.mpr ?_)
    intro i
    rcases (budget i).tail_read with hTail | hSmall
    · obtain ⟨v, hv⟩ := eventually_atTop.mp hTail
      let y := max v (max bound 0 + 1)
      have hxy : bound < y := by
        dsimp only [y]
        linarith [le_max_right v (max bound 0 + 1), le_max_left bound 0]
      have hy : 0 ≤ y := by
        dsimp only [y]
        linarith [le_max_right v (max bound 0 + 1), le_max_right bound 0]
      have hread := (hd i).read hxy hy (hv y (le_max_left _ _))
      exact (count_le_natDegree (hc.read (tailSigns k)) i hread (budget i)).trans (budget i).degree
    · have h' := c.read_count_le_add_one (tailSigns k) i
      have ho := huntil i
      omega
  | @step pos bound x y edge rest hbx hx hxy he hevent hgap hrest ih =>
    have hb : c.within k = true := SieveChanges.within_iff.mpr fun i ↦
      (count_le_natDegree hc i (hd i) (budget i)).trans (budget i).degree
    have hmore : ¬ (pos.reference = k.lastCell ∧ pos.source = 18 ∧ pos.contact = word.length) := by
      rintro ⟨hr, hs, hw⟩
      have hz := sieveEdges_empty_at_end (first := first) (word := word) hr hs hw
      rw [hz] at he
      exact List.not_mem_nil he
    exact SievePath.step hb hmore he (ih (hc.advance _) (fun i ↦ (hd i).advance hbx hxy hx
      (hevent i) (hgap i)))

/-- The accurately sampled walk of length at most 32 is accepted once
all seven comparison polynomials supply the endpoint conditions. -/
theorem SampledWalk.phaseWordSurvives {k : PhaseWordKind} {first : Bool} {word : List ℕ}
    {P : Fin 7 → ℝ[X]} {es : List SieveEdge}
    (h : SampledWalk k first word P ⟨k.firstCell, 0, 0⟩ 0 es) (hsize : es.length ≤ 32)
    (budget : ∀ i, ComparisonEndpointBudget (P i) (degreeCaps k i)
      (startSigns k i) (tailSigns k i)) : SPR.N7.phaseWordSurvives k first word = true := by
  classical
  let s (i : Fin 7) := if (startSigns k i).Reads ((P i).eval 0) then startSigns k i else .zero
  have hd (i : Fin 7) : SieveChanges.Realizes ⟨s, fun _ ↦ 0⟩ i (P i) 0 := by
    apply SieveChanges.realizes_initial _ le_rfl
    unfold s
    split
    · assumption
    · exact Or.inl rfl
  have hc : CountsFollow ⟨startSigns k, fun _ ↦ 0⟩ ⟨s, fun _ ↦ 0⟩ P k := by
    intro i
    constructor
    · intro hi
      simp [s, hi]
    · intro hi
      exact Or.inr ⟨if_neg hi, le_rfl⟩
  exact phaseWordSurvives_of_path hsize (h.with_budgets budget hc hd)

end

end SPR.N7
