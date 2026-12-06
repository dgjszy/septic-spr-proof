import SPR.N7.ReferenceEventSigns

/-!
# Introduction rules for the five finite transitions

The Boolean guards use the incoming quadrant and source signs. The
edge's readout uses both zero coordinates at a coincident root and
the actual height at a contact.
-/

namespace SPR.N7

/-- The upper boundary of cell `r` is an even-axis root exactly
when the next phase level is odd. -/
theorem quadrant_even_crossing (r : ℕ) :
    ((quadrantSigns (r + 1)).1 != (quadrantSigns r).1) = decide ((r + 1) % 2 = 1) := by
  have h : (r + 1) % 2 = (r % 4 + 1) % 2 := by omega
  unfold quadrantSigns
  rw [Nat.add_mod r 1 4, h]
  have hm := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> decide

variable {k : PhaseWordKind} {first : Bool} {word : List ℕ} {p : SievePosition}

/-- An admissible reference root advances the reference quadrant only. -/
theorem sieveEdges_reference (hr : p.reference < k.lastCell)
    (hg : referenceFits ((quadrantSigns (p.reference + 1)).1 != (quadrantSigns p.reference).1)
      (quadrantSigns p.reference).1 (quadrantSigns p.reference).2 (sourceSigns p.source) = true) :
    ⟨.reference, {p with reference := p.reference + 1},
      readComparisonSigns (referenceBoundarySigns p.reference).1
        (referenceBoundarySigns p.reference).2 (sourceSigns p.source)⟩ ∈
      sieveEdges k first word p := by
  cases h : quadrantSigns p.reference with
  | mk b r =>
    simp only [h] at hg
    by_cases he : (quadrantSigns (p.reference + 1)).1 = b
    all_goals
      try simp [he] at hg
      simp [sieveEdges, referenceBoundarySigns, h, hr, hg, he]

/-- An admissible source root advances the physical-root count only. -/
theorem sieveEdges_source {ch : Fin 6} (hc : sourceChannels[p.source]? = some ch)
    (hg : sourceFits ch (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
      (sourceSigns p.source) = true) :
    ⟨.source, {p with source := p.source + 1},
      readComparisonSigns (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
        (sourceSignsAt p.source ch)⟩ ∈ sieveEdges k first word p := by
  cases h : quadrantSigns p.reference with
  | mk b r =>
    simp only [h] at hg
    simp [sieveEdges, h, hc, hg]

/-- Two same-parity roots at one point give a single joint step. -/
theorem sieveEdges_sharedRoot {ch : Fin 6} (hc : sourceChannels[p.source]? = some ch)
    (hr : p.reference < k.lastCell)
    (hp : ((quadrantSigns (p.reference + 1)).1 != (quadrantSigns p.reference).1) =
      decide ((ch : ℕ) < 3))
    (hg : referenceFits (decide ((ch : ℕ) < 3)) (quadrantSigns p.reference).1
      (quadrantSigns p.reference).2 (sourceSigns p.source) = true) :
    ⟨.sharedRoot, {p with reference := p.reference + 1, source := p.source + 1},
      readComparisonSigns (referenceBoundarySigns p.reference).1
        (referenceBoundarySigns p.reference).2 (sourceSignsAt p.source ch)⟩ ∈
      sieveEdges k first word p := by
  cases h : quadrantSigns p.reference with
  | mk b r =>
    simp only [h] at hp hg
    by_cases he : (ch : ℕ) < 3
    all_goals
      try simp [he] at hg
      simp [sieveEdges, referenceBoundarySigns, h, hc, hr, hp, hg, he]

/-- A contact with no source root consumes one entry of the word. -/
theorem sieveEdges_contact (hw : word[p.contact]? = some p.reference)
    (hg : contactFits p.source p.source (sourceCellPrediction first p.contact p.reference)
      (quadrantSigns p.reference).1 (quadrantSigns p.reference).2 (sourceSigns p.source) = true) :
    ⟨.contact, {p with contact := p.contact + 1},
      readComparisonSigns (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
        (sourceSigns p.source) (some (heightSign first p.contact))⟩ ∈
      sieveEdges k first word p := by
  cases h : quadrantSigns p.reference with
  | mk b r =>
    simp only [h] at hg
    simp [sieveEdges, h, hw, hg]

/-- The contact and source counters advance together at a shared point. -/
theorem sieveEdges_sharedContact {ch : Fin 6} (hc : sourceChannels[p.source]? = some ch)
    (hw : word[p.contact]? = some p.reference)
    (hs : sourceFits ch (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
      (sourceSigns p.source) = true)
    (hg : contactFits p.source (p.source + 1)
      (sourceCellPrediction first p.contact p.reference) (quadrantSigns p.reference).1
      (quadrantSigns p.reference).2 (sourceSignsAt p.source ch) = true) :
    ⟨.sharedContact, {p with source := p.source + 1, contact := p.contact + 1},
      readComparisonSigns (quadrantSigns p.reference).1 (quadrantSigns p.reference).2
        (sourceSignsAt p.source ch) (some (heightSign first p.contact))⟩ ∈
      sieveEdges k first word p := by
  cases h : quadrantSigns p.reference with
  | mk b r =>
    simp only [h] at hs hg
    simp [sieveEdges, h, hc, hw, hs, hg]

end SPR.N7
