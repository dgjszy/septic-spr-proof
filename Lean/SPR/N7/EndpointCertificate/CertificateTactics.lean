import Lean
import SPR.N7.EndpointCertificate.BernsteinCube

/-!
# Staged kernel calculation for septic polynomial certificates

The elaborator proposes closed intermediate values for a fixed formula.
Each equality is submitted to the kernel with a reflexivity proof.
Separating the arithmetic operations and dividing each coordinate
transform into short blocks prevents repeated reduction of a long fold.
-/

namespace SPR.N7.EndpointCertificate

open Lean Meta Elab Tactic

private instance : ToExpr Term where
  toTypeExpr := mkConst ``Term
  toExpr t := mkApp2 (mkConst ``Term.mk) (toExpr t.index) (toExpr t.coeff)

private instance : ToExpr PowerBasis where
  toTypeExpr := mkConst ``PowerBasis
  toExpr p := mkApp (mkConst ``PowerBasis.mk) (toExpr p.terms)

private unsafe def checkedValue (α : Type) [ToExpr α] (decl : Name) (e : Expr) :
    MetaM (Expr × Expr) := do
  let result ← evalExpr α (toTypeExpr (α := α)) e
  let value := toExpr result
  let name ← mkFreshUserName (decl ++ `_arithmeticStep)
  addDecl <| .thmDecl {
    name, levelParams := [], type := ← mkEq e value, value := ← mkEqRefl value
  }
  return (value, mkConst name)

private abbrev Stages := StateRefT (Std.HashMap Expr (Expr × Expr)) MetaM

private unsafe def checkExpansion (decl : Name) (e : Expr) : Stages (Expr × Expr) := do
  if let some previous := (← get)[e]? then
    return previous
  let f := e.getAppFn
  let args := e.getAppArgs
  let binary := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul].any f.isConstOf
  let power := f.isConstOf ``HPow.hPow
  let result ← if binary || power then do
    let (a, ha) ← checkExpansion decl args[4]!
    let (b, hb) ← if binary then checkExpansion decl args[5]!
      else pure (args[5]!, ← mkEqRefl args[5]!)
    let op := mkAppN f (args.extract 0 4)
    let h ← mkCongr (← mkCongrArg op ha) hb
    let (value, hvalue) ← checkedValue PowerBasis decl (mkApp2 op a b)
    pure (value, ← mkEqTrans h hvalue)
  else
    checkedValue PowerBasis decl e
  modify fun memo ↦ memo.insert e result
  return result

private def transformOnto (axis : Axis) (n : ℕ) : List Term → List Term → List Term
  | [], acc => acc
  | a :: p, acc => merge (transform axis n [a]) (transformOnto axis n p acc)

private theorem merge_nil_right (p : List Term) : merge p [] = p := by
  cases p <;> rfl

private theorem transform_append_eq (axis : Axis) (n : ℕ) (p q : List Term) :
    transform axis n (p ++ q) = transformOnto axis n p (transform axis n q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append, transform, transformOnto, merge_nil_right, ih]

private unsafe def checkTransformChunks (decl : Name) (axis n : Expr) (p : List Term) :
    MetaM (Expr × Expr) := do
  let op := mkApp2 (mkConst ``transform) axis n
  let (front, rest) := p.splitAt 32
  if rest.isEmpty then
    return ← checkedValue (List Term) decl (mkApp op (toExpr front))
  let (tail, htail) ← checkTransformChunks decl axis n rest
  let g := mkApp3 (mkConst ``transformOnto) axis n (toExpr front)
  let step := mkApp4 (mkConst ``transform_append_eq) axis n (toExpr front) (toExpr rest)
  let (net, hnet) ← checkedValue (List Term) decl (mkApp g tail)
  let hstage ← mkEqTrans (← mkCongrArg g htail) hnet
  return (net, ← mkEqTrans step hstage)

private unsafe def checkTransform (decl : Name) (axis n : Expr)
    (p : Expr) (hp : Expr) : MetaM (Expr × Expr) := do
  let op := mkApp2 (mkConst ``transform) axis n
  let terms ← evalExpr (List Term) (toTypeExpr (α := List Term)) p
  let (net, hnet) ← checkTransformChunks decl axis n terms
  return (net, ← mkEqTrans (← mkCongrArg op hp) hnet)

private def checkTrue (op value hvalue : Expr) : MetaM Expr := do
  let h ← mkCongrArg op hvalue
  let htrue := mkExpectedPropHint (← mkEqRefl (toExpr true)) (← mkEq (mkApp op value) (toExpr true))
  mkEqTrans h htrue

private def degreesOp (n m l : Expr) : MetaM Expr :=
  withLocalDeclD `p (mkConst ``PowerBasis) fun p ↦
    mkLambdaFVars #[p] (mkApp4 (mkConst ``degreesFit) p n m l)

private def cubeOp (n m l : Expr) : MetaM Expr :=
  withLocalDeclD `p (toTypeExpr (α := List Term)) fun p ↦
    mkLambdaFVars #[p] (mkApp4 (mkConst ``positiveCube) p n m l)

private def trimTermsOp : MetaM Expr :=
  withLocalDeclD `p (mkConst ``PowerBasis) fun p ↦
    mkLambdaFVars #[p] (mkApp (mkConst ``PowerBasis.terms)
      (mkApp (mkConst ``PowerBasis.trim) p))

/-- Check the degree bounds and the Bernstein signs for a single closed
power expansion. The goal is the conjunction of the two Boolean tests. -/
syntax (name := verifyBernsteinNet) "verify_bernstein_net" : tactic

@[tactic verifyBernsteinNet]
unsafe def evalVerifyBernsteinNet : Tactic := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``And 2 do
    throwError "expected the conjunction of a degree test and a control test"
  let some (_, degree, _) := (target.getArg! 0).eq? |
    throwError "expected a degreesFit equality"
  unless degree.isAppOfArity ``degreesFit 4 do
    throwError "expected a degreesFit equality"
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "expected a declaration"
  let p := degree.getArg! 0
  let n := degree.getArg! 1
  let m := degree.getArg! 2
  let l := degree.getArg! 3
  let (power, hpower) ← (checkExpansion decl p).run' ∅
  let hdegrees ← checkTrue (← degreesOp n m l) power hpower
  let trim ← trimTermsOp
  let (p₀, hp₀) ← checkedValue (List Term) decl (mkApp trim power)
  let htrim ← mkEqTrans (← mkCongrArg trim hpower) hp₀
  let (p₁, hp₁) ← checkTransform decl (mkConst ``Axis.first) n p₀ htrim
  let (p₂, hp₂) ← checkTransform decl (mkConst ``Axis.second) m p₁ hp₁
  let (net, hnet) ← checkTransform decl (mkConst ``Axis.third) l p₂ hp₂
  let hsigns ← checkTrue (← cubeOp n m l) net hnet
  goal.assign (mkApp4 (mkConst ``And.intro) (target.getArg! 0) (target.getArg! 1) hdegrees hsigns)
  replaceMainGoal []

end SPR.N7.EndpointCertificate
