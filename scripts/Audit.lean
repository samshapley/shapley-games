module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import Shapley

/-!
The driver expands the project import above to an `import all` for each compiled
module so we also see private declarations. Inspect generated lemmas and reject
new axioms even if no theorem uses them.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut numModules : Nat := 0
  let mut numProofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Shapley).isPrefixOf mod do continue
    numModules := numModules + 1
    for decl in data.constants do
      match decl with
      | .axiomInfo info => throwError "New axiom {info.name} in {mod}"
      | .thmInfo info =>
        numProofs := numProofs + 1
        for ax in ← collectAxioms info.name do
          unless allowed.contains ax do
            throwError "{info.name} in {mod} depends on {ax}"
      | _ => pure ()
  if numProofs == 0 then throwError "No project theorems found"
  logInfo m!"Audited {numProofs} theorem declarations across {numModules} project modules."
