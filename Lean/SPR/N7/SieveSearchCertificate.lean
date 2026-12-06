import Lean
import SPR.N7.PhaseWordSieve

/-!
# Kernel certificates for a closed comparison search

A terminal node contains the exact terminal decision. At an internal
node the certificate identifies the exact successor list. A negative
decision covers every successor, and a positive decision stops at the
first successful one. Repeated nodes share proofs. Rejections can also
be reused with a checked comparison of accumulated counts.
-/

namespace SPR.N7

/-- The result of the left-to-right disjunction on a list of states. -/
inductive SieveDisjunction (visit : MaterializedSieveState → Bool) :
    List MaterializedSieveState → Bool → Prop
  | empty : SieveDisjunction visit [] false
  | headTrue (state : MaterializedSieveState) (rest : List MaterializedSieveState)
      (h : visit state = true) : SieveDisjunction visit (state :: rest) true
  | skipTrue (state : MaterializedSieveState) (rest : List MaterializedSieveState)
      (hr : SieveDisjunction visit rest true) : SieveDisjunction visit (state :: rest) true
  | headFalse (state : MaterializedSieveState) (rest : List MaterializedSieveState) (result : Bool)
      (h : visit state = false) (hr : SieveDisjunction visit rest result) :
      SieveDisjunction visit (state :: rest) result

private theorem SieveDisjunction.correct {visit : MaterializedSieveState → Bool}
    {states : List MaterializedSieveState} {result : Bool}
    (h : SieveDisjunction visit states result) : states.any visit = result := by
  induction h with
  | empty => rfl
  | headTrue _ _ h => simp [h]
  | skipTrue _ _ _ ih => simp [ih]
  | headFalse _ _ _ h _ ih => simp [h, ih]

/-- A terminal decision suffices when the fuel is positive. -/
theorem materializedVisit_certificate_terminal (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (state : MaterializedSieveState) (result : Bool)
    (h : materializedFinish k word state = some result) :
    materializedVisit k first word (fuel + 1) state = result := by
  rw [materializedVisit_succ, h]

/-- A nonterminal decision follows from the exact successor list and
its certified disjunction. -/
theorem materializedVisit_certificate_step (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (fuel : ℕ) (state : MaterializedSieveState) (result : Bool)
    (next : List MaterializedSieveState) (h : materializedFinish k word state = none)
    (hn : materializedNext k first word state = next)
    (hr : SieveDisjunction (materializedVisit k first word fuel) next result) :
    materializedVisit k first word (fuel + 1) state = result := by
  rw [materializedVisit_succ, h, hn]
  exact hr.correct

open Lean Meta Elab Tactic

private instance : ToExpr EventSign where
  toTypeExpr := mkConst ``EventSign
  toExpr
    | .neg => mkConst ``EventSign.neg
    | .pos => mkConst ``EventSign.pos
    | .zero => mkConst ``EventSign.zero

private instance : ToExpr MaterializedSieveState where
  toTypeExpr := mkConst ``MaterializedSieveState
  toExpr s :=
    let p := s.position
    mkApp2 (mkConst ``MaterializedSieveState.mk)
      (mkApp3 (mkConst ``SievePosition.mk) (toExpr p.reference) (toExpr p.source) (toExpr p.contact))
      (toExpr s.changes)

private structure SearchParameters where
  kind : PhaseWordKind
  first : Bool
  word : List ℕ
  terms : Array Expr

private abbrev FailureKey := ℕ × SievePosition × List EventSign

private structure Certificates where
  memo : Std.HashMap (ℕ × MaterializedSieveState) (Bool × Expr) := ∅
  failures : Std.HashMap FailureKey (List (MaterializedSieveState × Expr)) := ∅

private def dataEqRefl (type value : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) type value

private def certifyDisjunction (visit : MaterializedSieveState → StateM Certificates (Bool × Expr))
    (predicate : Expr) : List MaterializedSieveState → StateM Certificates (Bool × Expr)
  | [] => pure (false, mkApp (mkConst ``SieveDisjunction.empty) predicate)
  | state :: next => do
    let (head, proof) ← visit state
    if head then
      return (true, mkAppN (mkConst ``SieveDisjunction.headTrue)
        #[predicate, toExpr state, toExpr next, proof])
    else
      let (result, tail) ← certifyDisjunction visit predicate next
      if result then
        return (true, mkAppN (mkConst ``SieveDisjunction.skipTrue)
          #[predicate, toExpr state, toExpr next, tail])
      else
        return (false, mkAppN (mkConst ``SieveDisjunction.headFalse)
          #[predicate, toExpr state, toExpr next, toExpr false, proof, tail])

private def certifyVisit (p : SearchParameters) :
    ℕ → MaterializedSieveState → StateM Certificates (Bool × Expr)
  | 0, _ => pure (false, dataEqRefl (mkConst ``Bool) (toExpr false))
  | fuel + 1, state => do
    let key := (fuel + 1, state)
    let cache ← get
    if let some saved := cache.memo[key]? then
      return saved
    let failureKey := (fuel + 1, state.position, state.changes.map Prod.fst)
    let failures := cache.failures[failureKey]?.getD []
    if let some (small, h) := failures.find? (fun row ↦ materializedCountsLE row.1 state) then
      let test := dataEqRefl (mkConst ``Bool) (toExpr true)
      let proof := mkAppN (mkConst ``materializedVisit_rejected_of_count_test)
        (p.terms ++ #[toExpr (fuel + 1), toExpr small, toExpr state, test, h])
      let result := (false, proof)
      modify fun current ↦ {current with memo := current.memo.insert key result}
      return result
    let args := p.terms ++ #[toExpr fuel, toExpr state]
    let result ← match materializedFinish p.kind p.word state with
      | some value =>
        let decision := dataEqRefl (toTypeExpr (Option Bool)) (toExpr (some value))
        pure (value, mkAppN (mkConst ``materializedVisit_certificate_terminal)
          (args ++ #[toExpr value, decision]))
      | none => do
        let states := materializedNext p.kind p.first p.word state
        let predicate := mkAppN (mkConst ``materializedVisit) (p.terms.push (toExpr fuel))
        let (value, proof) ← certifyDisjunction (certifyVisit p fuel) predicate states
        let terminal := dataEqRefl (toTypeExpr (Option Bool)) (toExpr (none : Option Bool))
        let successors := dataEqRefl (toTypeExpr (List MaterializedSieveState)) (toExpr states)
        pure (value, mkAppN (mkConst ``materializedVisit_certificate_step)
          (args ++ #[toExpr value, toExpr states, terminal, successors, proof]))
    modify fun current ↦
      let memo := current.memo.insert key result
      if result.1 then
        {current with memo}
      else
        let prior := current.failures[failureKey]?.getD []
        let keep := prior.filter (fun row ↦ !materializedCountsLE state row.1)
        {memo, failures := current.failures.insert failureKey ((state, result.2) :: keep)}
    return result

private def closedKind (term : Expr) : MetaM PhaseWordKind := do
  match (← whnf term).constName? with
  | some ``PhaseWordKind.interior => pure .interior
  | some ``PhaseWordKind.origin => pure .origin
  | some ``PhaseWordKind.infinity => pure .infinity
  | _ => throwError "expected a closed phase-word kind"

private theorem certified_decision (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (result : Bool) (h : materializedVisit k first word 33 (materializedStart k) = result) :
    phaseWordSurvives k first word = result := (materializedVisit_eq k first word).symm.trans h

private theorem certified_cached_decision (k : PhaseWordKind) (first : Bool) (word : List ℕ)
    (result : Bool) (h : materializedVisit k first word 33 (materializedStart k) = result) :
    phaseWordSurvivesCached k first word = result :=
  (phaseWordSurvivesCached_eq k first word).trans (certified_decision k first word result h)

private def certifyDecision (p : SearchParameters) (desired cached : Bool) : MetaM Expr := do
  let ((result, certificate), _) := (certifyVisit p 33 (materializedStart p.kind)).run {}
  unless result == desired do
    throwError "computed decision {result} for {p.word}, expected {desired}"
  -- The interface lemmas specify the type of the complete certificate.
  -- Leave checking its internal term to the kernel.
  let bridge := if cached then ``certified_cached_decision else ``certified_decision
  return mkAppN (mkConst bridge) (p.terms ++ #[toExpr desired, certificate])

/-- The tactic computes a proof candidate and supplies a reflexivity
certificate for each terminal test and successor list. Its computation
does not justify any proposition until the kernel checks these proofs. -/
syntax "certify_sieve" : tactic

elab_rules : tactic
  | `(tactic| certify_sieve) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := target.eq? | throwError "expected a sieve decision equality"
    let (decision, args) := lhs.getAppFnArgs
    unless decision == ``phaseWordSurvives || decision == ``phaseWordSurvivesCached do
      throwError "expected a comparison-sieve decision"
    let k ← closedKind args[0]!
    let first : Bool ← reduceEval args[1]!
    let word : List ℕ ← reduceEval args[2]!
    let desired : Bool ← reduceEval rhs
    let proof ← certifyDecision ⟨k, first, word, args⟩ desired
      (decision == ``phaseWordSurvivesCached)
    goal.assign proof
    replaceMainGoal []

private abbrev DecisionRow := List ℕ × Bool

private instance : ReduceEval DecisionRow where
  reduceEval e := do
    let e ← whnf e
    unless e.isAppOfArity ``Prod.mk 4 do
      throwError "expected a closed sieve row"
    return (← reduceEval (e.getArg! 2), ← reduceEval (e.getArg! 3))

private theorem checked_cons (k : PhaseWordKind) (first : Bool) (row : DecisionRow)
    (rows : List DecisionRow) (h : phaseWordSurvivesCached k first row.1 = row.2)
    (hr : rows.map (fun r ↦ phaseWordSurvivesCached k first r.1) = rows.map Prod.snd) :
    (row :: rows).map (fun r ↦ phaseWordSurvivesCached k first r.1) =
      (row :: rows).map Prod.snd := by
  exact congrArg₂ List.cons h hr

private theorem checked_nil (k : PhaseWordKind) (first : Bool) :
    ([] : List DecisionRow).map (fun r ↦ phaseWordSurvivesCached k first r.1) =
      ([] : List DecisionRow).map Prod.snd := rfl

private def certifyRows (k : PhaseWordKind) (first : Bool) (ke fe : Expr) :
    List DecisionRow → MetaM Expr
  | [] => pure (mkApp2 (mkConst ``checked_nil) ke fe)
  | row :: rest => do
    let h ← certifyDecision ⟨k, first, row.1, #[ke, fe, toExpr row.1]⟩ row.2 true
    let hr ← certifyRows k first ke fe rest
    pure (mkAppN (mkConst ``checked_cons) #[ke, fe, toExpr row, toExpr rest, h, hr])

/-- Certify each static decision in a table. The list proof is assembled
without asking unification to reduce any of the search calls. -/
syntax "certify_sieve_table " term:max term:max term:max : tactic

elab_rules : tactic
  | `(tactic| certify_sieve_table $k $first $table) => withMainContext do
    let ke ← Term.elabTermEnsuringType k (mkConst ``PhaseWordKind)
    let fe ← Term.elabTermEnsuringType first (mkConst ``Bool)
    let te ← Term.elabTermEnsuringType table (toTypeExpr (List DecisionRow))
    let kv ← closedKind ke
    let fv : Bool ← reduceEval fe
    let rows : List DecisionRow ← reduceEval te
    let proof ← certifyRows kv fv ke fe rows
    (← getMainGoal).assign proof
    replaceMainGoal []

end SPR.N7
