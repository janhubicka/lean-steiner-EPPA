import Lean.Replay
import Lean.CoreM

/-! Audit-only entry point. The replay routines below are adapted from
Lean's `LeanChecker.lean` (Kim Morrison and Sebastian Ullrich, Apache-2.0).
We take an explicit list of modules instead of recursively scanning the
toolchain's directories. Both modes use Lean's kernel replay. -/

open Lean

def report (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

/-- Replay the module's constants, including the private data part, against
its imported environment. Each project dependency is replayed separately. -/
unsafe def replayModule (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"Missing object file for {module}: {mFile}"
  let mut files := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    files := files.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      files := files.push pFile
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "No module data"
  else
    let (mod, _) := parts[0]
    let (_, imports) ← importModulesCore mod.imports |>.run
    let env ← finalizeImport imports mod.imports {} 0 false false (isModule := true)
    let mut constants := {}
    for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
      constants := constants.insert name ci
    discard <| env.toKernelEnv.replay constants
    env.freeRegions

unsafe def main (args : List String) : IO Unit := do
  report "Starting kernel replay"
  initSearchPath (← findSysroot)
  if args == ["--fresh"] then
    report "Replaying SteinerEPPA and all imported constants into a fresh environment"
    Lean.withImportModules #[{module := `SteinerEPPA}] {} fun env => do
      discard <| (← mkEmptyEnvironment).toKernelEnv.replay env.constants.map₁
    report "Fresh kernel replay passed"
  else
    if args.isEmpty then throw <| IO.userError "Specify project modules or --fresh"
    for arg in args do
      report (s!"Replaying {arg}")
      replayModule arg.toName
    report (s!"Project-module kernel replay passed ({args.length} modules)")
