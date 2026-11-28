import Lean
import Triad

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for project in [`Photon, `Duplex, `Quartet, `Triad] do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      unless project.isPrefixOf (privateToUserName name) && info.isTheorem do continue
      count := count + 1
      for dep in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "Unexpected axiom {dep} in {name}"
    if count == 0 then throwError "Missing theorem inventory for {project}"
    logInfo m!"Audited {count} theorem declarations in {project}"
