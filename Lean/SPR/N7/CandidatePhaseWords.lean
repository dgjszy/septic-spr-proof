import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# The initial finite families of seven-degree contact words

The three physical cases have six or seven reference phase levels,
and seven or eight positive rows. The local signed one-step rule,
the global one-step drop bound, and the corner capacities leave
finite candidate families. This module certifies their enumeration.
-/

namespace SPR.N7

/-- The three remaining physical endpoint patterns. -/
inductive PhaseWordKind
  | interior
  | origin
  | infinity
  deriving DecidableEq, Repr

/-- Number of positive contacts in the chosen physical endpoint pattern. -/
def PhaseWordKind.rows : PhaseWordKind → ℕ
  | .interior => 8
  | .origin | .infinity => 7

/-- The initial reference phase cell. -/
def PhaseWordKind.firstCell : PhaseWordKind → ℕ
  | .origin => 1
  | _ => 0

/-- The last possible reference phase cell. -/
def PhaseWordKind.lastCell : PhaseWordKind → ℕ
  | .infinity => 5
  | _ => 6

/-- The source cell at position `i` predicted by the alternating
physical heights. Integer arithmetic retains the invalid value `-1`. -/
def sourceCellPrediction (firstPositive : Bool) (i r : ℕ) : ℤ :=
  if firstPositive == (i % 2 == 0) then (r : ℤ) + 1 else (r : ℤ) - 1

/-- The list of source phase cells for a reference word and its first height sign. -/
def predictedSourceCells (firstPositive : Bool) (word : List ℕ) : List ℤ :=
  word.mapIdx (sourceCellPrediction firstPositive)

/-- Necessary constraints on the predicted source cells and the reference
quadrant capacities. -/
def sourceWordChecks (firstPositive : Bool) (word : List ℕ) : Prop :=
  (predictedSourceCells firstPositive word).all (fun j ↦ decide (0 ≤ j ∧ j ≤ 6)) = true ∧
  (predictedSourceCells firstPositive word).Pairwise (fun j k ↦ j ≤ k + 1) ∧
  ∀ q : Fin 4, (word.filter fun r ↦ r % 4 == (q : ℕ)).length ≤ 3

instance (firstPositive : Bool) (word : List ℕ) : Decidable (sourceWordChecks firstPositive word) :=
  by unfold sourceWordChecks; infer_instance

private def ascendingWords (hi : ℕ) : (n lo : ℕ) → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, lo => (List.range' lo (hi + 1 - lo)).flatMap fun a ↦
      (ascendingWords hi n a).map (List.cons a)

private theorem mem_candidate_range {lo hi a : ℕ} :
    a ∈ List.range' lo (hi + 1 - lo) ↔ lo ≤ a ∧ a ≤ hi := by
  rw [List.mem_range']
  constructor
  · rintro ⟨k, hk, ha⟩
    simp only [one_mul] at ha
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨a - lo, by omega, ?_⟩
    simp only [one_mul]
    omega

private theorem mem_ascendingWords {n lo hi : ℕ} {w : List ℕ} :
    w ∈ ascendingWords hi n lo ↔
      w.length = n ∧ w.Pairwise (· ≤ ·) ∧ ∀ a ∈ w, lo ≤ a ∧ a ≤ hi := by
  induction n generalizing w lo with
  | zero => cases w <;> simp [ascendingWords]
  | succ n ih =>
    simp only [ascendingWords, List.mem_flatMap, List.mem_map, mem_candidate_range]
    constructor
    · rintro ⟨a, ⟨ha₀, ha₁⟩, l, hl, rfl⟩
      obtain ⟨hn, hp, hr⟩ := ih.mp hl
      refine ⟨by simp [hn], List.pairwise_cons.mpr ⟨fun j hj ↦ (hr j hj).1, hp⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨ha₀, ha₁⟩
      · exact ⟨ha₀.trans (hr j hj).1, (hr j hj).2⟩
    · rintro ⟨hn, hp, hr⟩
      cases w with
      | nil => simp at hn
      | cons a l =>
        obtain ⟨hla, hp⟩ := List.pairwise_cons.mp hp
        have hlen : l.length = n := by simpa only [List.length_cons, Nat.succ_inj] using hn
        exact ⟨a, hr a List.mem_cons_self, l,
          ih.mpr ⟨hlen, hp, fun j hj ↦ ⟨hla j hj, (hr j (List.mem_cons_of_mem _ hj)).2⟩⟩, rfl⟩

/-- A word is in the initial family when ordered reference cells and their
predicted sources meet all necessary counting and order constraints. -/
def candidatePhaseWords (kind : PhaseWordKind) (firstPositive : Bool) : List (List ℕ) :=
  (ascendingWords kind.lastCell kind.rows kind.firstCell).filter
    (fun w ↦ decide (sourceWordChecks firstPositive w))

/-- Necessary and sufficient conditions for membership in the computed
initial family. The theorem is independent of evaluation of any fixed case. -/
theorem mem_candidatePhaseWords {kind : PhaseWordKind} {firstPositive : Bool} {word : List ℕ} :
    word ∈ candidatePhaseWords kind firstPositive ↔
      (word.length = kind.rows ∧ word.Pairwise (· ≤ ·) ∧
        ∀ a ∈ word, kind.firstCell ≤ a ∧ a ≤ kind.lastCell) ∧
      sourceWordChecks firstPositive word := by
  simp only [candidatePhaseWords, List.mem_filter, mem_ascendingWords, decide_eq_true_eq]

/-- Counts of the four sanctioned initial families, by their actual endpoint
and first-height profiles. The computation is checked by Lean's kernel. -/
theorem candidatePhaseWords_sizes :
    (candidatePhaseWords .interior true).length = 39 ∧
      (candidatePhaseWords .interior false).length = 4 ∧
      (candidatePhaseWords .origin true).length = 8 ∧
      (candidatePhaseWords .infinity false).length = 8 := by
  decide +kernel

end SPR.N7
