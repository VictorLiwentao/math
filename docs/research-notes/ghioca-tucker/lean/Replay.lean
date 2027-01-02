import Lean.CoreM
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut newConstants := {}
  let mut imports : Array Import := #[]
  for arg in args do
    let name := arg.toName
    let filename ← findOLean name
    let parts ← readModuleDataParts #[filename]
    let some (m, _) := parts[0]? | throw <| IO.userError "Empty input"
    for imp in m.imports do
      if !(`DMM).isPrefixOf imp.module && !(imports.any fun x => x.module == imp.module) then
        imports := imports.push imp
    for nm in m.constNames, ci in m.constants do
      newConstants := newConstants.insert nm ci
  IO.println s!"Replaying {newConstants.size} declarations from {args.length} local modules against {imports.size} external imports"
  let env ← importModules imports {}
  discard <| env.toKernelEnv.replay newConstants
  IO.println "Kernel replay succeeded."
