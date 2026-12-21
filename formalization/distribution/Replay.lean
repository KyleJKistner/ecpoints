-- Adapted from Selmer_Point_Model/lean/Replay.lean for the new modules.
import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

/-- Import dependencies without our declarations, then ask the Lean kernel to
replay the safe, non-partial declarations in each new module. Also traverse
the dependencies of all the theorems, including private supporting lemmas. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `ECPoints }] {} 1024
  let ours := full.header.moduleNames.filter (fun n => (`ECPoints).isPrefixOf n)
  unless ours.size == 31 do throw (IO.userError s!"Unexpected module list {ours}")
  let mut deps : Array Import := #[]
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  let mut skipped := 0
  for n in ours do
    let mod := full.header.moduleData[(full.getModuleIdx? n).get!]!
    let mut cnt := 0
    for imp in mod.imports do
      if !(ours.contains imp.module) && !deps.any (fun d => d.module == imp.module) then
        deps := deps.push imp
    for c in mod.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw (IO.userError s!"Skipped theorem {c.name}")
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then throw (IO.userError s!"New axiom {c.name}")
      if let .thmInfo _ := c then
        proofs := proofs.push c.name
        cnt := cnt + 1
      if let some other := additions[c.name]? then
        unless other.type == c.type do throw (IO.userError s!"Conflicting signatures at {c.name}")
        IO.println s!"Repeated signature {c.name}"
      additions := additions.insert c.name c
    IO.println s!"{n}   theorem declarations {cnt}"
  let base ← importModules deps {} 0
  for n in ours do
    if (base.getModuleIdx? n).isSome then throw (IO.userError "Unexpected local dependency")
  let checked ← Environment.replay additions base
  let mut audit : CollectAxioms.State := {}
  for n in proofs do
    unless (checked.find? n).isSome do throw (IO.userError s!"Missing theorem {n}")
    audit := ((CollectAxioms.collect n |>.run checked).run audit).2
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in audit.axioms do
    unless allowed.contains n do throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"Kernel replay passed for {additions.size} safe declarations. Skipped {skipped} unsafe or partial declarations."
  IO.println s!"{proofs.size} theorem declarations including generated helpers. Dependencies {audit.axioms}"
