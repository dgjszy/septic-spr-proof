import Lean
import SPR.N7.EndpointCertificate.BernsteinDyadicCache

/-!
# Staged kernel evaluation of the exact dyadic comparison

The proposed intermediate tables and the sparse term list
are each compared by kernel reflexivity. The final row signs
are ordinary closed integer comparisons on those same values.
-/

namespace SPR.N7.EndpointCertificate

open Lean Meta Elab Tactic

private instance : ToExpr Term where
  toTypeExpr := mkConst ``Term
  toExpr t := mkApp2 (mkConst ``Term.mk) (toExpr t.index) (toExpr t.coeff)

/-- Check every row on the same cached transform matrix. -/
def checkCachedDyadicCube (M : DyadicTables) (deg : Index) (p : List Term) : Bool :=
  (List.range (deg.1 + 1)).all fun i ↦ checkCachedDyadicRow M deg i p

/-- The cached comparisons imply the original exact control signs. -/
theorem checkCachedDyadicCube_sound {D : DyadicCube} {deg : Index} {p : PowerBasis}
    (hd : degreesFit p deg.1 deg.2.1 deg.2.2 = true)
    (h : checkCachedDyadicCube (D.tables deg) deg p.trim.terms = true)
    (i : Fin (deg.1 + 1)) (j : Fin (deg.2.1 + 1)) (k : Fin (deg.2.2 + 1)) :
    dyadicCubeControl D deg (i, j, k) p.trim.terms ≤ 0 :=
  checkCachedDyadicRow_sound hd ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)) j k

private unsafe def kernelValue (α : Type) [ToExpr α] (decl : Name) (e : Expr) :
    MetaM (Expr × Expr) := do
  let result ← evalExpr α (toTypeExpr (α := α)) e
  let value := toExpr result
  let lemmaName ← mkFreshUserName (decl ++ `_kernelValue)
  addDecl (.thmDecl {
    name := lemmaName, levelParams := [], type := ← mkEq e value, value := ← mkEqRefl value
  })
  return (value, mkConst lemmaName)

/-- Calculate the fixed intermediate integer tables and prove
the goal by their exact kernel equality and an ordinary final check. -/
syntax (name := verifyCachedDyadicCube) "verify_cached_dyadic_cube" : tactic

@[tactic verifyCachedDyadicCube]
unsafe def evalVerifyCachedDyadicCube : Tactic := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, check, yes) := target.eq? | throwError "expected an equality of Boolean checks"
  unless check.isAppOfArity ``checkCachedDyadicCube 3 && yes.isConstOf ``Bool.true do
    throwError "expected an exact cached dyadic check"
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "expected a declared fixed certificate"
  let tables := check.getArg! 0
  let deg := check.getArg! 1
  let terms := check.getArg! 2
  let tableProduct := List (List ℕ) × List (List ℕ) × List (List ℕ)
  let (m, hm) ← kernelValue tableProduct decl tables
  let (p, hp) ← kernelValue (List Term) decl terms
  let op := mkConst ``checkCachedDyadicCube
  let h₁ ← withLocalDeclD `matrix (← inferType tables) fun M ↦ do
    let f ← mkLambdaFVars #[M] (mkApp3 op M deg terms)
    mkCongrArg f hm
  let h₂ ← mkCongrArg (mkApp2 op m deg) hp
  let h ← mkEqTrans h₁ h₂
  let last := mkExpectedPropHint (← mkEqRefl yes) (← mkEq (mkApp3 op m deg p) yes)
  goal.assign (← mkEqTrans h last)
  replaceMainGoal []

end SPR.N7.EndpointCertificate
