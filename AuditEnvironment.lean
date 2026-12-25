import AVCheck.CertificateR9
import Lean.Util.CollectAxioms

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let isProject (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => false
    | some i => (`AVCheck : Name).isPrefixOf modules[i.toNat]!
  let scan : Lean.CollectAxioms.M Nat := do
    let mut count := 0
    for (n, ci) in env.constants do
      if isProject n && !ci.isUnsafe then
        count := count + 1
        Lean.CollectAxioms.collect n
    pure count
  let (count, result) := (scan.run env).run {}
  let allowed : Array Name := #[`Classical.choice, `Quot.sound, `propext]
  let unexpected := result.axioms.filter (fun a => !(allowed.contains a))
  if count == 0 then
    throwError "No imported project declarations were found"
  if !unexpected.isEmpty then
    throwError "Unexpected assumptions among project declarations: {unexpected}"
  let projectModules := modules.filter (fun n => (`AVCheck : Name).isPrefixOf n)
  logInfo m!"Project modules in kernel environment: {projectModules.size}"
  logInfo m!"Environment-wide dependency audit: {count} imported safe project constants; assumptions {result.axioms}."
