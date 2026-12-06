import SPR.N7.SourcePhaseBands
import SPR.N7.CandidatePhaseWords

/-!
# Realization of an initial word by the actual positive rows

The canonical finite rows are reindexed without changing their order.
Their true lifted phase cells give a member of the finite initial family.
Both the signed one-step prediction and the corner-count constraint use
the same original physical witness.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Position of the first finite row in the original eight-row order. -/
def PhaseWordKind.offset : PhaseWordKind → ℕ
  | .origin => 1
  | _ => 0

/-- The first positive contact in the reindexed word. -/
def PhaseWordKind.firstIndex (k : PhaseWordKind) : Fin k.rows :=
  ⟨0, by cases k <;> decide⟩

/-- Embedding of consecutive finite rows into the original eight-row order. -/
def PhaseWordKind.rowIndex (kind : PhaseWordKind) (i : Fin kind.rows) : Fin 8 :=
  ⟨kind.offset + (i : ℕ), by
    have hi := i.isLt
    cases kind <;> simp only [PhaseWordKind.offset, PhaseWordKind.rows] at * <;> omega⟩

theorem PhaseWordKind.rowIndex_strictMono (k : PhaseWordKind) : StrictMono k.rowIndex :=
  fun _ _ h ↦ Nat.add_lt_add_left h _

private theorem PhaseWordKind.mem_rowIndex_image (k : PhaseWordKind) (j : Fin 8) :
    j ∈ Finset.univ.image k.rowIndex ↔ k.offset ≤ (j : ℕ) ∧ (j : ℕ) < k.offset + k.rows := by
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    change k.offset ≤ k.offset + (i : ℕ) ∧ k.offset + (i : ℕ) < k.offset + k.rows
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  · rintro ⟨hlo, hhi⟩
    let i : Fin k.rows := ⟨(j : ℕ) - k.offset, by omega⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext (by
      change k.offset + ((j : ℕ) - k.offset) = (j : ℕ)
      omega)⟩

/-- Physical case of the reference, according to its original endpoint coefficients. -/
def physicalPhaseWordKind (b : ℝ[X]) : PhaseWordKind :=
  if b.coeff 0 = 0 then .origin else if b.coeff 7 = 0 then .infinity else .interior

theorem physicalPhaseWordKind_geometry {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) (B : ReferencePhase (numeratorPoly D.weak)) :
    let b := numeratorPoly D.weak
    let kind := physicalPhaseWordKind b
    finiteContactIndices b = Finset.univ.image kind.rowIndex ∧
      kind.firstCell = (if B.origin then 1 else 0) ∧ kind.lastCell + 1 = b.natDegree := by
  let b := numeratorPoly D.weak
  obtain ⟨_, hd, hl, _, _⟩ := weakReference_properties hs D
  change b.natDegree = 6 ∨ b.natDegree = 7 at hd
  have h7 : b.coeff 7 = 0 ↔ b.natDegree = 6 := by
    constructor
    · intro hz
      rcases hd with h | h
      · exact h
      · rw [← h, coeff_natDegree] at hz
        exact (hl.ne' hz).elim
    · intro h
      exact coeff_eq_zero_of_natDegree_lt (h ▸ (by decide : 6 < 7))
  have hnonzero := weakReference_has_nonzero_endpoint hs hf D
  change b.coeff 0 ≠ 0 ∨ b.coeff 7 ≠ 0 at hnonzero
  change finiteContactIndices b = Finset.univ.image (physicalPhaseWordKind b).rowIndex ∧
    (physicalPhaseWordKind b).firstCell = (if B.origin then 1 else 0) ∧
      (physicalPhaseWordKind b).lastCell + 1 = b.natDegree
  by_cases h0 : b.coeff 0 = 0
  · have h7' : b.coeff 7 ≠ 0 := hnonzero.resolve_left (not_not_intro h0)
    have hd' : b.natDegree = 7 := hd.resolve_left (fun h ↦ h7' (h7.mpr h))
    rw [physicalPhaseWordKind, if_pos h0, B.hasOrigin.mpr h0, hd']
    refine ⟨?_, rfl, rfl⟩
    ext j
    rw [PhaseWordKind.mem_rowIndex_image]
    simp only [finiteContactIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases j <;> norm_num [PhaseWordKind.offset, PhaseWordKind.rows, h0, h7']
  · have hor : B.origin = false := by
      cases h : B.origin
      · rfl
      · exact (h0 (B.hasOrigin.mp h)).elim
    rw [physicalPhaseWordKind, if_neg h0, hor]
    by_cases hz : b.coeff 7 = 0
    · rw [if_pos hz, h7.mp hz]
      refine ⟨?_, rfl, rfl⟩
      ext j
      rw [PhaseWordKind.mem_rowIndex_image]
      simp only [finiteContactIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases j <;> norm_num [PhaseWordKind.offset, PhaseWordKind.rows, h0, hz] <;> decide
    · have hd' : b.natDegree = 7 := hd.resolve_left (fun h ↦ hz (h7.mpr h))
      rw [if_neg hz, hd']
      refine ⟨?_, rfl, rfl⟩
      ext j
      rw [PhaseWordKind.mem_rowIndex_image]
      simp [finiteContactIndices, PhaseWordKind.rows, PhaseWordKind.offset, h0, hz, j.isLt]

private theorem coefficient_height_product {g h : ℝ} (hp : 0 < g * h) : 0 < g ↔ 0 < h := by
  rcases mul_pos_iff.mp hp with ⟨hg, hh⟩ | ⟨hg, hh⟩
  · exact iff_of_true hg hh
  · exact iff_of_false hg.not_gt hh.not_gt

/-- The signed height sequence from the scalar moment identity
alternates successively, regardless of the first height sign. -/
theorem height_sign_alternates {k : PhaseWordKind} {h : Fin k.rows → ℝ} {τ : ℝ}
    (hp : ∀ i, 0 < τ * ((-1 : ℝ) ^ (7 - (k.rowIndex i : ℕ)) * h i)) (i : Fin k.rows) :
    (decide (0 < h k.firstIndex) == ((i : ℕ) % 2 == 0)) = decide (0 < h i) := by
  let p := (-1 : ℝ) ^ (7 - k.offset)
  let g := τ * p
  have h₀ := hp k.firstIndex
  have hi := hp i
  have hp0 : (k.rowIndex k.firstIndex : ℕ) = k.offset := rfl
  rw [hp0] at h₀
  have hg₀ : 0 < g * h k.firstIndex := by simpa only [g, p, mul_assoc] using h₀
  have hidx : (k.rowIndex i : ℕ) = k.offset + (i : ℕ) := rfl
  have hlen : k.offset + (i : ℕ) ≤ 7 := by have hk := (k.rowIndex i).isLt; omega
  have hup := congrArg (fun n : ℕ ↦ (-1 : ℝ) ^ n)
    (show 7 - (k.offset + (i : ℕ)) + (i : ℕ) = 7 - k.offset by omega)
  rw [hidx] at hi
  dsimp only at hup
  rw [pow_add] at hup
  by_cases he : (i : ℕ) % 2 = 0
  · rw [neg_one_pow_eq_pow_mod_two (i : ℕ), he, pow_zero, mul_one] at hup
    rw [hup, ← mul_assoc] at hi
    have hsgn : 0 < h k.firstIndex ↔ 0 < h i :=
      (coefficient_height_product hg₀).symm.trans (coefficient_height_product hi)
    simp [he, hsgn]
  · have ho : (i : ℕ) % 2 = 1 := by omega
    rw [neg_one_pow_eq_pow_mod_two (i : ℕ), ho, pow_one, mul_neg, mul_one] at hup
    have hup' : (-1 : ℝ) ^ (7 - (k.offset + (i : ℕ))) = -p := by linarith [hup]
    rw [hup', ← mul_assoc, mul_neg] at hi
    have hsgn : 0 < -g ↔ 0 < h i := coefficient_height_product hi
    rcases mul_pos_iff.mp hg₀ with ⟨hg, hh⟩ | ⟨hg, hh⟩
    · have hne : ¬ 0 < h i := by
        rw [← hsgn]
        linarith
      simp [hh, hne, ho]
    · have hpos : 0 < h i := hsgn.mp (neg_pos.mpr hg)
      simp [hh.not_gt, hpos, ho]

private theorem list_ofFn_filter_length {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i) = true).card := by
  let l : List (Fin n) := List.ofFn id
  have hl : l.map f = List.ofFn f := by simp [l, List.map_ofFn]
  have hn : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hf : l.toFinset = Finset.univ := by
    ext i
    simp [l, List.mem_ofFn]
  rw [← hl, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter, hf]
  rfl

/-- The actual initial word is admitted by the kernel-certified finite family,
which retains the reference's endpoint and first-height information. -/
theorem FiniteContactWitness.mem_candidatePhaseWords {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak)) :
    let kind := physicalPhaseWordKind (numeratorPoly D.weak)
    let first := decide (0 < T.height (kind.rowIndex kind.firstIndex))
    let word := List.ofFn (fun i ↦ phaseCell (B.angle (T.frequency (kind.rowIndex i))))
    word ∈ candidatePhaseWords kind first := by
  let b := numeratorPoly D.weak
  let k := physicalPhaseWordKind b
  let r (i : Fin k.rows) := phaseCell (B.angle (T.frequency (k.rowIndex i)))
  let s (i : Fin k.rows) := phaseCell (rootPhase (T.denominator (k.rowIndex i))
    (T.frequency (k.rowIndex i)))
  let first := decide (0 < T.height (k.rowIndex k.firstIndex))
  obtain ⟨hindex, hfirst, hlast⟩ := physicalPhaseWordKind_geometry hs hf D B
  change k.firstCell = (if B.origin then 1 else 0) at hfirst
  change k.lastCell + 1 = b.natDegree at hlast
  have hmem (i : Fin k.rows) : k.rowIndex i ∈ finiteContactIndices b := by
    rw [hindex]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hc (i : Fin k.rows) := T.phase_cells hs hf D B (hmem i)
  have hsign (i : Fin k.rows) : (first == ((i : ℕ) % 2 == 0)) =
      decide (0 < T.height (k.rowIndex i)) :=
    height_sign_alternates (fun i ↦ (T.physical _ (hmem i)).2.2.1) i
  have hpred (i : Fin k.rows) : sourceCellPrediction first i (r i) = (s i : ℤ) := by
    have hp := (hc i).2.2.2.2.2
    change (if 0 < T.height (k.rowIndex i) then s i = r i + 1 else r i = s i + 1) at hp
    unfold sourceCellPrediction
    rw [hsign i]
    split_ifs with hh
    · simp only [decide_eq_true_eq] at hh
      rw [if_pos hh] at hp
      exact_mod_cast hp.symm
    · simp only [decide_eq_true_eq] at hh
      rw [if_neg hh] at hp
      omega
  have hsource : predictedSourceCells first (List.ofFn r) =
      List.ofFn (fun i ↦ (s i : ℤ)) := by
    apply List.ext_getElem
    · simp [predictedSourceCells]
    · intro i hi hj
      have hi' : i < k.rows := by simpa only [predictedSourceCells, List.length_mapIdx,
        List.length_ofFn] using hi
      simpa only [predictedSourceCells, List.getElem_mapIdx, List.getElem_ofFn] using
        hpred ⟨i, hi'⟩
  apply SPR.N7.mem_candidatePhaseWords.mpr
  refine ⟨⟨List.length_ofFn, List.pairwise_ofFn.mpr ?_, ?_⟩, ?_⟩
  · intro i j hij
    have hi := (hc i).1
    have hj := (hc j).1
    have hw := T.ordered _ (hmem i) _ (hmem j) (k.rowIndex_strictMono hij)
    have hiw := (T.physical _ (hmem i)).1
    have hjw := (T.physical _ (hmem j)).1
    have hlt : T.frequency (k.rowIndex i) < T.frequency (k.rowIndex j) := by
      nlinarith
    have hdeg : 0 < B.core.natDegree := by
      have h := B.core_degree
      change B.core.natDegree + (if B.origin then 1 else 0) = b.natDegree at h
      have hle : (if B.origin then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
      have hmin : 5 ≤ k.lastCell := by cases k <;> decide
      omega
    exact hi.index_mono hj (B.angle_strictMono hdeg hlt).le
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have hi₀ := (hc i).2.2.1
    have hi₁ := (hc i).2.2.2.1
    change (if B.origin then 1 else 0) ≤ r i at hi₀
    change r i < b.natDegree at hi₁
    change k.firstCell ≤ r i ∧ r i ≤ k.lastCell
    exact ⟨by rwa [hfirst], by omega⟩
  · unfold sourceWordChecks
    rw [hsource]
    refine ⟨?_, List.pairwise_ofFn.mpr ?_, ?_⟩
    · apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have h₇ : s i < 7 := (hc i).2.2.2.2.1
      exact decide_eq_true ⟨Int.natCast_nonneg _, by omega⟩
    · intro i j hij
      have h := T.sourceCells_drop_le_one hs hf D B (hmem i) (hmem j)
        (k.rowIndex_strictMono hij)
      exact_mod_cast h
    · intro q
      rw [list_ofFn_filter_length]
      let I := Finset.univ.filter (fun i : Fin k.rows ↦ (r i % 4 == (q : ℕ)) = true)
      have hIm : I.image k.rowIndex = (finiteContactIndices b).filter
          (fun j ↦ phaseCell (B.angle (T.frequency j)) % 4 = (q : ℕ)) := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_filter.mpr ⟨hmem i, eq_of_beq (Finset.mem_filter.mp hi).2⟩
        · intro hj
          obtain ⟨hi, hq⟩ := Finset.mem_filter.mp hj
          rw [hindex] at hi
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, beq_iff_eq.mpr hq⟩)
      change I.card ≤ 3
      rw [← Finset.card_image_of_injective I k.rowIndex_strictMono.injective, hIm]
      exact T.card_quadrant_le_three hs hf D B q

/-- In the single-end cases the endpoint orientation fixes the first
finite height: positive after the origin row, negative before infinity. -/
theorem FiniteContactWitness.first_height_at_endpoint {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak)) :
    let kind := physicalPhaseWordKind (numeratorPoly D.weak)
    let h := T.height (kind.rowIndex kind.firstIndex)
    (kind = .origin → 0 < h) ∧ (kind = .infinity → h < 0) := by
  let b := numeratorPoly D.weak
  let kind := physicalPhaseWordKind b
  let i := kind.rowIndex kind.firstIndex
  have hindex := (physicalPhaseWordKind_geometry hs hf D B).1
  have hi : i ∈ finiteContactIndices b := by
    rw [hindex]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hh := (T.physical i hi).2.2.1
  have hai : (i : ℕ) = kind.offset := rfl
  rw [hai] at hh
  change (kind = .origin → 0 < T.height i) ∧ (kind = .infinity → T.height i < 0)
  constructor
  · intro hk
    have h0 : b.coeff 0 = 0 := by
      by_contra h0
      have he : kind ≠ PhaseWordKind.origin := by
        simp only [kind, physicalPhaseWordKind, if_neg h0]
        split <;> decide
      exact he hk
    have hτ := T.orientation_pos (Or.inl h0)
    rw [hk] at hh
    norm_num [PhaseWordKind.offset] at hh
    exact pos_of_mul_pos_right hh hτ.le
  · intro hk
    have h7 : b.coeff 7 = 0 := by
      by_contra h7
      have he : kind ≠ PhaseWordKind.infinity := by
        simp only [kind, physicalPhaseWordKind, if_neg h7]
        split <;> decide
      exact he hk
    have hτ := T.orientation_pos (Or.inr h7)
    rw [hk] at hh
    norm_num [PhaseWordKind.offset] at hh
    exact ((mul_neg_iff.mp hh).resolve_right (fun h ↦ h.1.not_gt hτ)).2

end

end SPR.N7
