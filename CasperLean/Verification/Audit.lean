import Lean

/- Verification tooling only; it supplies no mathematical axiom or proof. -/
namespace CasperLean.Verification
open Lean Elab Command

/-- Check that a declaration is a theorem and depends only on standard Lean axioms. -/
def auditTheorem (name : Name) : CommandElabM Json := do
  let info ← getConstInfo name
  unless info.isTheorem do throwError "Not a theorem: {name}"
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Forbidden transitive axiom {ax} in {name}"
  let env ← getEnv
  let module := match env.getModuleIdxFor? name with
    | some idx => env.header.moduleNames[idx.toNat]!.toString
    | none => "<current-file>"
  let names := axioms.toList.map Name.toString |>.mergeSort (· < ·)
  logInfo m!"CERTIFICATE_AXIOMS {name}: {names}"
  return Json.mkObj [
    ("name", toJson name.toString), ("module", toJson module),
    ("statement", toJson (reprStr info.type)),
    ("level_params", toJson (info.levelParams.map Name.toString)),
    ("axioms", toJson names)]

syntax (name := auditTheorems) "#audit_theorems " "[" str,* "]" : command
elab_rules : command
  | `(#audit_theorems [$items:str,*]) => do
    for item in items.getElems do
      discard <| auditTheorem item.getString.toName

end CasperLean.Verification
