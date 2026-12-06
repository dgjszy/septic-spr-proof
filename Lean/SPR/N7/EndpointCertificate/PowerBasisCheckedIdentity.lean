import Lean
import SPR.N7.EndpointCertificate.BernsteinClearDenominators

/-!
# Kernel-checked identities between fixed sparse expansions

Each polynomial arithmetic operation is evaluated on its
already verified operands. The resulting value is submitted
with a reflexivity proof. For an identity only the final zero
terms are discarded.
-/

namespace SPR.N7.EndpointCertificate

open Lean Meta Elab Tactic

private instance : ToExpr Term where
  toTypeExpr := mkConst ``Term
  toExpr t := mkApp2 (mkConst ``Term.mk) (toExpr t.index) (toExpr t.coeff)

private instance : ToExpr PowerBasis where
  toTypeExpr := mkConst ``PowerBasis
  toExpr p := mkApp (mkConst ``PowerBasis.mk) (toExpr p.terms)

private unsafe def proofOfValue (α : Type) [ToExpr α] (decl : Name) (e : Expr) :
    MetaM (Expr × Expr) := do
  let result ← evalExpr α (toTypeExpr (α := α)) e
  let value := toExpr result
  let lemmaName ← mkFreshUserName (decl ++ `_sparseArithmetic)
  addDecl (.thmDecl {
    name := lemmaName, levelParams := [], type := ← mkEq e value, value := ← mkEqRefl value
  })
  return (value, mkConst lemmaName)

private abbrev SparseStages := StateRefT (Std.HashMap Expr (Expr × Expr)) MetaM

private unsafe def expandSparse (decl : Name) (e : Expr) : SparseStages (Expr × Expr) := do
  if let some value := (← get)[e]? then
    return value
  let f := e.getAppFn
  let args := e.getAppArgs
  let isBinary := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].any f.isConstOf
  let isPower := f.isConstOf ``HPow.hPow
  let result ← if isBinary || isPower then do
    let (p, hp) ← expandSparse decl args[4]!
    let (q, hq) ← if isBinary then expandSparse decl args[5]!
      else proofOfValue ℕ decl args[5]!
    let op := mkAppN f (args.extract 0 4)
    let hh ← mkCongr (← mkCongrArg op hp) hq
    let (value, hv) ← proofOfValue PowerBasis decl (mkApp2 op p q)
    pure (value, ← mkEqTrans hh hv)
  else if f.isConstOf ``clearPower || f.isConstOf ``clearPowerTerm then do
    let some e' ← unfoldDefinition? e | throwError "cannot unfold the cleared sparse sum"
    let (value, hv) ← expandSparse decl e'
    pure (value, ← mkEqTrans (← mkEqRefl e) hv)
  else
    proofOfValue PowerBasis decl e
  modify fun memo ↦ memo.insert e result
  return result

/-- Remove zero terms after all the operations have been exactly checked. -/
syntax (name := verifySparseIdentity) "verify_sparse_identity" : tactic

@[tactic verifySparseIdentity]
unsafe def evalVerifySparseIdentity : Tactic := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq? | throwError "expected an equality of two trimmed power expansions"
  unless lhs.isAppOfArity ``PowerBasis.trim 1 && rhs.isAppOfArity ``PowerBasis.trim 1 do
    throwError "expected an equality of two trimmed power expansions"
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "expected a fixed polynomial identity"
  let trim := mkConst ``PowerBasis.trim
  let (lp, hp) ← (expandSparse decl (lhs.getArg! 0)).run' ∅
  let (rp, hq) ← (expandSparse decl (rhs.getArg! 0)).run' ∅
  let (lt, hlt) ← proofOfValue PowerBasis decl (mkApp trim lp)
  let (rt, hrt) ← proofOfValue PowerBasis decl (mkApp trim rp)
  unless ← isDefEq lt rt do throwError "the normalized power expansions differ"
  let hl ← mkEqTrans (← mkCongrArg trim hp) hlt
  let hr ← mkEqTrans (← mkCongrArg trim hq) hrt
  goal.assign (← mkEqTrans hl (← mkEqSymm hr))
  replaceMainGoal []

end SPR.N7.EndpointCertificate
