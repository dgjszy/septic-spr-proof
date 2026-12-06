import SPR
import Lean.Util.CollectAxioms
import Lean.PrivateName

/-!
# Build-time axiom audit for the seventh-order SPR synthesis proof

This module is a default library root. Every theorem under `SPR` imported by
`SPR.N7.robustSPR` is checked transitively; any unexpected axiom causes
`lake build` to fail. Only the three standard Lean/mathlib axioms
`propext`, `Classical.choice`, and `Quot.sound` are permitted.
-/

#check SPR.N7.robustSPR
#print axioms SPR.N7.robustSPR

set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  let mut seventhOrderChecked := 0
  for (name, info) in env.constants.toList do
    let userName := Lean.privateToUserName name
    if (`SPR).isPrefixOf userName && info.isTheorem then
      for axiomName in (← Lean.collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
      if (`SPR.N7).isPrefixOf userName then
        seventhOrderChecked := seventhOrderChecked + 1
  if seventhOrderChecked < 1000 then
    throwError "Incomplete seventh-order import: audited only {seventhOrderChecked} theorems"
  Lean.logInfo m!"SPR.N7 axiom audit passed: {checked} SPR theorems ({seventhOrderChecked} in SPR.N7); \
    only propext, Classical.choice, Quot.sound"
