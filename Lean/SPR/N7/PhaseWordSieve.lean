import SPR.N7.CandidatePhaseWords
import Std.Data.TreeMap.Lemmas

/-!
# Finite state search for the seven comparison signs

The state records how many reference roots, physical roots, and contacts
have passed. A transition can join a reference root to a physical root of
the same parity, or join a contact to an unselected physical root. The
sign-change counts retain the last known strict algebraic sign.
-/

namespace SPR.N7

/-- A signed coordinate. For inferred comparison signs, `zero` means
that no strict sign is inferred at that position. -/
inductive EventSign
  | neg
  | zero
  | pos
  deriving DecidableEq, BEq, Hashable, Repr

namespace EventSign

def reverse : EventSign → EventSign
  | .pos => .neg
  | .neg => .pos
  | .zero => .zero

def mul : EventSign → EventSign → EventSign
  | .zero, _ | _, .zero => .zero
  | .pos, b => b
  | .neg, b => b.reverse

def agree (a b : EventSign) : EventSign :=
  if a == .zero then b else if b == .zero || a == b then a else .zero

end EventSign

open EventSign

/-- Sign pair in the phase cell modulo four. -/
def quadrantSigns (k : ℕ) : EventSign × EventSign :=
  match k % 4 with
  | 0 => (.pos, .pos)
  | 1 => (.neg, .pos)
  | 2 => (.neg, .neg)
  | _ => (.pos, .neg)

/-- The channel of each successive physical root, with the even lower,
midpoint and upper axes followed by the three odd axes. -/
def sourceChannels : List (Fin 6) :=
  [0, 1, 2, 3, 4, 5, 2, 1, 0, 5, 4, 3, 0, 1, 2, 3, 4, 5]

/-- The six source signs after exactly `s` physical crossings. -/
def sourceSigns (s : ℕ) (j : Fin 6) : EventSign :=
  if (sourceChannels.take s).count j % 2 = 0 then .pos else .neg

/-- The physical source signs at a root, with its own channel zeroed. -/
def sourceSignsAt (s : ℕ) (j : Fin 6) (c : Fin 6) : EventSign :=
  if j = c then .zero else sourceSigns s c

/-- Read the minimizing even source end at a strict reference sign. -/
def selectEven (b : EventSign) (f : Fin 6 → EventSign) : EventSign :=
  if b == .pos then f 0 else f 2

/-- Read the minimizing odd source end at a strict reference sign. -/
def selectOdd (r : EventSign) (f : Fin 6 → EventSign) : EventSign :=
  if r == .pos then f 3 else f 5

abbrev ComparisonSigns := Fin 7 → EventSign

/-- Signs read from the four P01 polynomials and the three P02 polynomials
at a sample with known axis signs. -/
def readComparisonSigns (b r : EventSign) (f : Fin 6 → EventSign)
    (height : Option EventSign := none) : ComparisonSigns :=
  let em := f 0
  let ec := f 1
  let ep := f 2
  let om := f 3
  let oc := f 4
  let op := f 5
  let t (o : EventSign) := agree (mul (mul b em) ep) (mul (mul r o) ec)
  let u (e : EventSign) := agree (mul (mul r om) op) (mul (mul b e) oc)
  let w := agree (mul (mul (mul b em) ep) oc) (mul (mul (mul r om) op) ec)
  let minus := agree (mul ep om) (reverse (mul em op))
  let plus := agree (mul ep op) (reverse (mul em om))
  match height with
  | none => ![t om, t op, u em, u ep, w, minus, plus]
  | some h =>
    ![if r == .pos || ec == b.reverse then b.reverse else t om,
      if r == .neg || ec == b.reverse then b.reverse else t op,
      if b == .pos || oc == r.reverse then r.reverse else u em,
      if b == .neg || oc == r.reverse then r.reverse else u ep,
      reverse (mul b r), if b == r then mul b h else minus,
      if b == r.reverse then mul b h else plus]

/-- The proof-relevant counts of events already passed. -/
structure SievePosition where
  reference : ℕ
  source : ℕ
  contact : ℕ
  deriving DecidableEq, BEq, Hashable, Repr

/-- The possible distinct events and the two allowed pairwise coincidences. -/
inductive SieveEvent
  | reference
  | source
  | contact
  | sharedRoot
  | sharedContact
  deriving DecidableEq, Repr

/-- A single allowed advance, recording the signs at that event. -/
structure SieveEdge where
  event : SieveEvent
  next : SievePosition
  signs : ComparisonSigns

/-- At a reference crossing, both opposite-parity ends have the
remaining sign. -/
def referenceFits (even : Bool) (b r : EventSign) (f : Fin 6 → EventSign) : Bool :=
  if even then f 3 == r && f 5 == r else f 0 == b && f 2 == b

/-- The same opposite-parity guard at a source channel crossing. -/
def sourceFits (j : Fin 6) (b r : EventSign) (f : Fin 6 → EventSign) : Bool :=
  referenceFits (decide ((j : ℕ) < 3)) b r f

/-- The source cell occupies one of the two allowed positions at a
contact, and agrees with the selected corner's two signs. -/
def contactFits (s after : ℕ) (j : ℤ) (b r : EventSign) (f : Fin 6 → EventSign) : Bool :=
  let e := selectEven b f
  let o := selectOdd r f
  decide (j = (s / 3 : ℕ) ∨ j = ((after + 2) / 3 : ℕ)) &&
    let z := quadrantSigns j.toNat
    z.1 == e && z.2 == o

/-- The strict height sign of a row, alternating from the first one. -/
def heightSign (firstPositive : Bool) (n : ℕ) : EventSign :=
  if firstPositive == (n % 2 == 0) then .pos else .neg

/-- All finite transitions allowed at one point. Crossing two levels is
allowed only as a single event, with the two zero signs read together. -/
def sieveEdges (kind : PhaseWordKind) (firstPositive : Bool) (word : List ℕ)
    (p : SievePosition) : List SieveEdge :=
  let (b, r) := quadrantSigns p.reference
  let f := sourceSigns p.source
  let rf := p.reference < kind.lastCell
  let nextEven := (quadrantSigns (p.reference + 1)).1 != b
  let refSign (g : Fin 6 → EventSign) :=
    readComparisonSigns (if nextEven then .zero else b) (if nextEven then r else .zero) g
  let c := word[p.contact]? == some p.reference
  let j := sourceCellPrediction firstPositive p.contact p.reference
  let h := heightSign firstPositive p.contact
  let rNext := {p with reference := p.reference + 1}
  let sNext := {p with source := p.source + 1}
  let cNext := {p with contact := p.contact + 1}
  let onlyRef :=
    if rf && referenceFits nextEven b r f then [⟨.reference, rNext, refSign f⟩] else []
  let onlyContact :=
    if c && contactFits p.source p.source j b r f then
      [⟨.contact, cNext, readComparisonSigns b r f (some h)⟩] else []
  onlyRef ++ onlyContact ++
    match sourceChannels[p.source]? with
    | none => []
    | some ch =>
      let g := sourceSignsAt p.source ch
      let onlySource := if sourceFits ch b r f then
        [⟨.source, sNext, readComparisonSigns b r g⟩] else []
      let sharedRoot :=
        if rf && (nextEven == decide ((ch : ℕ) < 3)) && referenceFits nextEven b r f then
          [⟨.sharedRoot, {rNext with source := p.source + 1}, refSign g⟩] else []
      let sharedContact :=
        if c && sourceFits ch b r f && contactFits p.source (p.source + 1) j b r g then
          [⟨.sharedContact, {cNext with source := p.source + 1},
            readComparisonSigns b r g (some h)⟩] else []
      onlySource ++ sharedRoot ++ sharedContact

/-- The most recent known strict signs and accumulated sign changes. -/
structure SieveChanges where
  last : ComparisonSigns
  count : Fin 7 → ℕ

/-- Read one sign vector. The unknown entries leave the preceding sign in place. -/
def SieveChanges.read (c : SieveChanges) (s : ComparisonSigns) : SieveChanges where
  last i := if s i == .zero then c.last i else s i
  count i := c.count i +
    (if c.last i != .zero && s i != .zero && c.last i != s i then 1 else 0)

/-- The initial signs charged against the comparison degree budgets. -/
def startSigns (k : PhaseWordKind) : ComparisonSigns :=
  match k with
  | .origin => ![.pos, .pos, .zero, .zero, .pos, .zero, .pos]
  | _ => ![.pos, .pos, .pos, .pos, .pos, .zero, .pos]

/-- The terminal signs charged against the comparison degree budgets. -/
def tailSigns (k : PhaseWordKind) : ComparisonSigns :=
  match k with
  | .infinity => ![.zero, .zero, .neg, .neg, .pos, .neg, .neg]
  | _ => ![.neg, .neg, .neg, .neg, .pos, .neg, .neg]

/-- The degree budget for each of the seven comparison channels. -/
def degreeCaps (k : PhaseWordKind) : Fin 7 → ℕ :=
  match k with
  | .interior => ![10, 10, 10, 10, 13, 6, 6]
  | _ => ![9, 9, 9, 9, 12, 6, 6]

def SieveChanges.within (c : SieveChanges) (k : PhaseWordKind) : Bool :=
  (List.finRange 7).all fun i ↦ decide (c.count i ≤ degreeCaps k i)

/-- Read at an event and then in the next open interval. -/
def SieveChanges.advance (c : SieveChanges) (e : SieveEdge) : SieveChanges :=
  let (b, r) := quadrantSigns e.next.reference
  (c.read e.signs).read (readComparisonSigns b r (sourceSigns e.next.source))

private def boundedSearch {α : Type} (finish : α → Option Bool) (next : α → List α) :
    ℕ → α → Bool
  | 0, _ => false
  | fuel + 1, state =>
    match finish state with
    | some result => result
    | none => (next state).any (boundedSearch finish next fuel)

private abbrev SearchCache (κ : Type) [Ord κ] :=
  Std.TreeMap κ Bool

private def searchList {α κ : Type} [Ord κ]
    (search : α → SearchCache κ → Bool × SearchCache κ) :
    List α → SearchCache κ → Bool × SearchCache κ
  | [], cache => (false, cache)
  | state :: rest, cache =>
    let visited := search state cache
    if visited.1 then visited else searchList search rest visited.2

private theorem searchList_correct {α κ : Type} [Ord κ]
    {valid : SearchCache κ → Prop} {decideState : α → Bool}
    {search : α → SearchCache κ → Bool × SearchCache κ}
    (hsearch : ∀ s m, valid m → (search s m).1 = decideState s ∧ valid (search s m).2)
    (states : List α) (m : SearchCache κ) (hm : valid m) :
    (searchList search states m).1 = states.any decideState ∧
      valid (searchList search states m).2 := by
  induction states generalizing m with
  | nil => exact ⟨rfl, hm⟩
  | cons s rest ih =>
    obtain ⟨hresult, hvalid⟩ := hsearch s m hm
    cases h : (search s m).1
    · have he : decideState s = false := hresult.symm.trans h
      simp only [searchList, h, Bool.false_eq_true, if_false, List.any_cons, he, Bool.false_or]
      exact ih _ hvalid
    · have he : decideState s = true := hresult.symm.trans h
      simp only [searchList, h, if_true, List.any_cons, he, Bool.true_or]
      exact ⟨trivial, hvalid⟩

private def cachedSearch {α κ : Type} [Ord κ]
    (key : ℕ × α → κ) (finish : α → Option Bool) (next : α → List α) :
    ℕ → α → SearchCache κ → Bool × SearchCache κ
  | 0, _, cache => (false, cache)
  | fuel + 1, state, cache =>
    let k := key (fuel + 1, state)
    match cache[k]? with
    | some result => (result, cache)
    | none =>
      let visited := match finish state with
        | some result => (result, cache)
        | none => searchList (cachedSearch key finish next fuel) (next state) cache
      (visited.1, visited.2.insert k visited.1)

private def ValidSearchCache {α κ : Type} [Ord κ]
    (key : ℕ × α → κ) (finish : α → Option Bool) (next : α → List α)
    (m : SearchCache κ) : Prop :=
  ∀ fuel s b, m[key (fuel, s)]? = some b → b = boundedSearch finish next fuel s

private theorem valid_insert {α κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]
    {key : ℕ × α → κ} (hk : Function.Injective key)
    {finish : α → Option Bool} {next : α → List α} {m : SearchCache κ}
    (hm : ValidSearchCache key finish next m) (f : ℕ) (x : α) (v : Bool)
    (hv : v = boundedSearch finish next f x) :
    ValidSearchCache key finish next (m.insert (key (f, x)) v) := by
  intro g y b h
  rw [Std.TreeMap.getElem?_insert] at h
  split_ifs at h with he
  · have hxy := hk (Std.LawfulEqOrd.eq_of_compare he)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
    subst g
    subst y
    exact (Option.some.inj h).symm.trans hv
  · exact hm g y b h

private theorem cachedSearch_correct {α κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]
    {key : ℕ × α → κ} (hk : Function.Injective key)
    (finish : α → Option Bool) (next : α → List α) (fuel : ℕ) (s : α)
    (m : SearchCache κ) (hm : ValidSearchCache key finish next m) :
    (cachedSearch key finish next fuel s m).1 = boundedSearch finish next fuel s ∧
      ValidSearchCache key finish next (cachedSearch key finish next fuel s m).2 := by
  induction fuel generalizing s m with
  | zero => exact ⟨rfl, hm⟩
  | succ f ih =>
    simp only [cachedSearch, boundedSearch]
    cases h : m[key (f + 1, s)]? with
    | some b => exact ⟨hm _ _ _ h, hm⟩
    | none =>
      cases hend : finish s with
      | some result =>
        exact ⟨rfl, valid_insert hk hm _ _ _ (by simp only [boundedSearch, hend])⟩
      | none =>
        have hr := searchList_correct (ih · · ·) (next s) m hm
        exact ⟨hr.1, valid_insert hk hr.2 _ _ _ (by simpa only [boundedSearch, hend] using hr.1)⟩

private abbrev SieveState := SievePosition × SieveChanges

private def finishState (kind : PhaseWordKind) (word : List ℕ) (state : SieveState) : Option Bool :=
  let (p, c) := state
  if !c.within kind then some false
  else if p.reference == kind.lastCell && p.source == 18 && p.contact == word.length then
    some ((c.read (tailSigns kind)).within kind)
  else none

private def successorStates (kind : PhaseWordKind) (firstPositive : Bool)
    (word : List ℕ) (state : SieveState) : List SieveState :=
  (sieveEdges kind firstPositive word state.1).map fun e ↦ (e.next, state.2.advance e)

private def initialState (k : PhaseWordKind) : SieveState :=
  (⟨k.firstCell, 0, 0⟩, ⟨startSigns k, fun _ ↦ 0⟩)

private def EventSign.code : EventSign → ℕ
  | .zero => 0
  | .pos => 1
  | .neg => 2

private theorem EventSign.code_injective : Function.Injective EventSign.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [EventSign.code]

private abbrev SieveKey := List (List Nat)

private def sieveKey (p : ℕ × SieveState) : SieveKey :=
  let (fuel, position, changes) := p
  [[fuel], [position.reference], [position.source], [position.contact],
    List.ofFn (fun i ↦ (changes.last i).code), List.ofFn changes.count]

private theorem sieveKey_injective : Function.Injective sieveKey := by
  rintro ⟨f, ⟨r, s, j⟩, ⟨last, cnt⟩⟩ ⟨f', ⟨r', s', j'⟩, ⟨last', cnt'⟩⟩ h
  change [[f], [r], [s], [j], List.ofFn (fun i ↦ (last i).code), List.ofFn cnt] =
    [[f'], [r'], [s'], [j'], List.ofFn (fun i ↦ (last' i).code), List.ofFn cnt'] at h
  simp only [List.cons.injEq, List.ofFn_inj, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, hl, rfl⟩ := h
  have he : last = last' := funext fun i ↦ EventSign.code_injective (congrFun hl i)
  rw [he]

/-- The finite search accepts a word if an allowed event path meets all
seven sign-change budgets. Thirty-three steps cover the fully separate
case with eighteen physical roots, six reference roots and eight rows. -/
def phaseWordSurvives (k : PhaseWordKind) (firstPositive : Bool) (word : List ℕ) : Bool :=
  boundedSearch (finishState k word) (successorStates k firstPositive word) 33 (initialState k)

/-- The same search with exact memoization of the finite state. The
ordered tree and its key comparisons reduce in the kernel. -/
def phaseWordSurvivesCached (k : PhaseWordKind) (firstPositive : Bool) (word : List ℕ) : Bool :=
  (cachedSearch sieveKey (finishState k word) (successorStates k firstPositive word)
    33 (initialState k) ∅).1

theorem phaseWordSurvivesCached_eq (k : PhaseWordKind) (firstPositive : Bool) (word : List ℕ) :
    phaseWordSurvivesCached k firstPositive word = phaseWordSurvives k firstPositive word := by
  apply (cachedSearch_correct sieveKey_injective _ _ _ _ _ ?_).1
  intro f s v h
  simp at h

/-- A search state with its seven changes stored as data. The order is
the same as the comparison polynomial table. -/
structure MaterializedSieveState where
  position : SievePosition
  changes : List (EventSign × ℕ)
  deriving DecidableEq, BEq, Hashable, Repr

private def packSieveState (s : SieveState) : MaterializedSieveState :=
  ⟨s.1, List.ofFn fun i ↦ (s.2.last i, s.2.count i)⟩

private def unpackSieveState (s : MaterializedSieveState) : SieveState :=
  let atIndex (i : Fin 7) := (s.changes[i.val]?).getD (.zero, 0)
  ⟨s.position, ⟨fun i ↦ (atIndex i).1, fun i ↦ (atIndex i).2⟩⟩

private theorem unpack_packSieveState (s : SieveState) :
    unpackSieveState (packSieveState s) = s := by
  rcases s with ⟨p, c⟩
  cases c
  simp only [unpackSieveState, packSieveState, Prod.mk.injEq, SieveChanges.mk.injEq, true_and]
  constructor <;> funext i <;> fin_cases i <;> rfl

/-- Initial counters and signs in the materialized search. -/
def materializedStart (k : PhaseWordKind) : MaterializedSieveState :=
  packSieveState (initialState k)

/-- Terminal decision with the same degree caps and endpoint reads. -/
def materializedFinish (k : PhaseWordKind) (word : List ℕ)
    (s : MaterializedSieveState) : Option Bool :=
  finishState k word (unpackSieveState s)

/-- The same edges, evaluating the finite vector at each new state. -/
def materializedNext (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (s : MaterializedSieveState) : List MaterializedSieveState :=
  (successorStates k first word (unpackSieveState s)).map packSieveState

/-- Search from a specified state of the materialized system. -/
def materializedVisit (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (s : MaterializedSieveState) : Bool :=
  boundedSearch (materializedFinish k word) (materializedNext k first word) fuel s

private theorem materializedVisit_pack_eq (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (s : SieveState) :
    materializedVisit k first word fuel (packSieveState s) =
      boundedSearch (finishState k word) (successorStates k first word) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [materializedVisit, boundedSearch, materializedFinish, materializedNext,
      unpack_packSieveState]
    cases h : finishState k word s with
    | some b => rfl
    | none =>
      rw [List.any_map]
      apply List.any_congr rfl
      intro a
      exact ih a

/-- The materialized walk gives the same decision as the comparison
search used in the physical-trace proof. -/
theorem materializedVisit_eq (k : PhaseWordKind) (first : Bool) (word : List ℕ) :
    materializedVisit k first word 33 (materializedStart k) = phaseWordSurvives k first word :=
  materializedVisit_pack_eq k first word 33 (initialState k)

/-- One positive-fuel visit either returns its terminal decision or
tests the concrete list of successors. -/
theorem materializedVisit_succ (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (s : MaterializedSieveState) :
    materializedVisit k first word (fuel + 1) s =
      match materializedFinish k word s with
      | some b => b
      | none => (materializedNext k first word s).any (materializedVisit k first word fuel) :=
  rfl

private def SieveChanges.Below (smaller larger : SieveChanges) : Prop :=
  smaller.last = larger.last ∧ ∀ i, smaller.count i ≤ larger.count i

private theorem SieveChanges.Below.read {c d : SieveChanges} (h : c.Below d)
    (s : ComparisonSigns) : (c.read s).Below (d.read s) := by
  constructor
  · funext i
    simp only [SieveChanges.read, h.1]
  · intro i
    simp only [SieveChanges.read, h.1]
    exact Nat.add_le_add_right (h.2 i) _

private theorem SieveChanges.Below.advance {c d : SieveChanges} (h : c.Below d)
    (e : SieveEdge) : (c.advance e).Below (d.advance e) := by
  unfold SieveChanges.advance
  exact (h.read _).read _

private theorem SieveChanges.Below.within {c d : SieveChanges} (h : c.Below d)
    {k : PhaseWordKind} (hd : d.within k = true) : c.within k = true := by
  simp only [SieveChanges.within, List.all_eq_true, decide_eq_true_eq] at hd ⊢
  intro i hi
  exact (h.2 i).trans (hd i hi)

private theorem boundedSearch_sieve_counts {k : PhaseWordKind} {first : Bool} {word : List ℕ}
    {fuel : ℕ} {p : SievePosition} {small large : SieveChanges} (hle : small.Below large)
    (h : boundedSearch (finishState k word) (successorStates k first word) fuel (p, large) = true) :
    boundedSearch (finishState k word) (successorStates k first word) fuel (p, small) = true := by
  induction fuel generalizing p small large with
  | zero => simp [boundedSearch] at h
  | succ fuel ih =>
    have hlarge : large.within k = true := by
      cases hb : large.within k
      · simp [boundedSearch, finishState, hb] at h
      · rfl
    have hsmall := hle.within hlarge
    cases hp : (p.reference == k.lastCell && p.source == 18 && p.contact == word.length)
    · simp only [boundedSearch, finishState, hlarge, hsmall, Bool.not_true,
        Bool.false_eq_true, if_false, hp] at h ⊢
      obtain ⟨next, hnext, hvisit⟩ := List.any_eq_true.mp h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hnext
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩,
        ih (hle.advance e) hvisit⟩
    · simp only [boundedSearch, finishState, hlarge, hsmall, Bool.not_true,
        Bool.false_eq_true, if_false, hp, if_true] at h ⊢
      exact (hle.read _).within h

private theorem materializedVisit_unpack_eq (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (s : MaterializedSieveState) :
    materializedVisit k first word fuel s =
      boundedSearch (finishState k word) (successorStates k first word) fuel (unpackSieveState s) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [materializedVisit, boundedSearch, materializedFinish, materializedNext]
    cases finishState k word (unpackSieveState s) with
    | some v => rfl
    | none =>
      rw [List.any_map]
      apply List.any_congr rfl
      intro a
      exact materializedVisit_pack_eq k first word fuel a

/-- Tightening only the accumulated sign-change counts cannot make a
previously rejected continuation pass. -/
private theorem materializedVisit_rejected_of_le_counts (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (small large : MaterializedSieveState)
    (hpos : small.position = large.position)
    (hread : (unpackSieveState small).2.Below (unpackSieveState large).2)
    (hfalse : materializedVisit k first word fuel small = false) :
    materializedVisit k first word fuel large = false := by
  by_contra! h
  have htrue : materializedVisit k first word fuel large = true := Bool.eq_true_of_not_eq_false h
  rw [materializedVisit_unpack_eq] at htrue hfalse
  change boundedSearch (finishState k word) (successorStates k first word) fuel
    (large.position, (unpackSieveState large).2) = true at htrue
  change boundedSearch (finishState k word) (successorStates k first word) fuel
    (small.position, (unpackSieveState small).2) = false at hfalse
  rw [← hpos] at htrue
  rw [boundedSearch_sieve_counts hread htrue] at hfalse
  contradiction


/-- The states are at the same position with the same preceding signs,
and the first state's counts are bounded by the second state's counts. -/
def materializedCountsLE (small large : MaterializedSieveState) : Bool :=
  let c := (unpackSieveState small).2
  let d := (unpackSieveState large).2
  decide (small.position = large.position) &&
    (List.finRange 7).all (fun j ↦ decide (c.last j = d.last j ∧ c.count j ≤ d.count j))

/-- A checked count comparison transports a prior rejection to a state
with larger counts at the same position and with the same signs. -/
theorem materializedVisit_rejected_of_count_test (k : PhaseWordKind) (first : Bool)
    (word : List ℕ) (fuel : ℕ) (small large : MaterializedSieveState)
    (htest : materializedCountsLE small large = true)
    (hfalse : materializedVisit k first word fuel small = false) :
    materializedVisit k first word fuel large = false := by
  simp only [materializedCountsLE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htest
  refine materializedVisit_rejected_of_le_counts k first word fuel small large htest.1 ?_ hfalse
  exact ⟨funext (fun j ↦ (htest.2 j (List.mem_finRange j)).1),
    fun j ↦ (htest.2 j (List.mem_finRange j)).2⟩

/-- A path whose transitions are permitted by the sieve and whose
comparison counts satisfy the budget through the last tail reading. -/
inductive SievePath (k : PhaseWordKind) (firstPositive : Bool) (word : List ℕ) :
    SievePosition → SieveChanges → List SieveEdge → Prop
  | done {p c} (hb : c.within k = true)
      (hr : p.reference = k.lastCell) (hs : p.source = 18) (hw : p.contact = word.length)
      (ht : (c.read (tailSigns k)).within k = true) : SievePath k firstPositive word p c []
  | step {p c e es} (hb : c.within k = true)
      (hmore : ¬ (p.reference = k.lastCell ∧ p.source = 18 ∧ p.contact = word.length))
      (he : e ∈ sieveEdges k firstPositive word p)
      (hrest : SievePath k firstPositive word e.next (c.advance e) es) :
      SievePath k firstPositive word p c (e :: es)

private theorem SievePath.accepted {k : PhaseWordKind} {firstPositive : Bool} {word : List ℕ}
    {p : SievePosition} {c : SieveChanges} {es : List SieveEdge}
    (h : SievePath k firstPositive word p c es) {fuel : ℕ} (hfuel : es.length < fuel) :
    boundedSearch (finishState k word) (successorStates k firstPositive word) fuel (p, c) = true := by
  induction h generalizing fuel with
  | done hb hr hs hw ht =>
    cases fuel with
    | zero => simp at hfuel
    | succ f => simpa [boundedSearch, finishState, hb, hr, hs, hw] using ht
  | @step p c e es hb hmore he hrest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hn : (p.reference == k.lastCell && p.source == 18 && p.contact == word.length) =
          false := by
        apply Bool.eq_false_iff.mpr
        simpa [and_assoc] using hmore
      simp only [boundedSearch, finishState, hb, Bool.not_true, Bool.false_eq_true, if_false, hn]
      apply List.any_eq_true.mpr
      refine ⟨(e.next, c.advance e), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      apply ih
      simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hfuel

/-- Every budget-respecting path through at most 32 distinct locations
is found by the finite search from its initial state. -/
theorem phaseWordSurvives_of_path {k : PhaseWordKind} {firstPositive : Bool} {word : List ℕ}
    {es : List SieveEdge} (hsize : es.length ≤ 32)
    (h : SievePath k firstPositive word ⟨k.firstCell, 0, 0⟩ ⟨startSigns k, fun _ ↦ 0⟩ es) :
    phaseWordSurvives k firstPositive word = true := by
  exact h.accepted (Nat.lt_succ_of_le hsize)

/-- Candidate words left after the finite comparison-sign search. -/
def remainingPhaseWords (k : PhaseWordKind) (firstPositive : Bool) : List (List ℕ) :=
  (candidatePhaseWords k firstPositive).filter (phaseWordSurvivesCached k firstPositive)

/-- A remaining word is an initial candidate accepted by the underlying
bounded search. -/
theorem mem_remainingPhaseWords_iff {k : PhaseWordKind} {firstPositive : Bool} {word : List ℕ} :
    word ∈ remainingPhaseWords k firstPositive ↔
      word ∈ candidatePhaseWords k firstPositive ∧
        phaseWordSurvives k firstPositive word = true := by
  simp only [remainingPhaseWords, List.mem_filter, phaseWordSurvivesCached_eq]

end SPR.N7
