module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import Shapley

/-!
The driver expands the project import above to an `import all` for each compiled
module so we also see private declarations. Check every declaration, including
unused definitions, generated lemmas and the statements of new types.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut numModules : Nat := 0
  let mut numProofs : Nat := 0
  let mut numDecls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Shapley).isPrefixOf mod do continue
    numModules := numModules + 1
    for decl in data.constants do
      numDecls := numDecls + 1
      match decl with
      | .axiomInfo info => throwError "New axiom {info.name} in {mod}"
      | .thmInfo _ => numProofs := numProofs + 1
      | _ => pure ()
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do
          throwError "{decl.name} in {mod} depends on {ax}"
  if numProofs == 0 then throwError "No project theorems found"
  logInfo m!"Checked dependencies of all {numDecls} project declarations."
  logInfo m!"Audited {numProofs} theorem declarations across {numModules} project modules."
