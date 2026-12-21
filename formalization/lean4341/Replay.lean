-- Adapted from the supplied Selmer_Point_Model/lean/Replay.lean.
import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Compute the transitive dependency closure from the kernel declarations.
This uses types and values, including opaque declarations and inductive families. -/
private def auditFrom (env : Kernel.Environment) (roots : Array Name) :
    IO (NameSet × NameSet) := do
  let mut pending := roots
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if let .axiomInfo _ := c then axioms := axioms.insert n
    for dep in c.getUsedConstantsAsSet do
      unless visited.contains dep do pending := pending.push dep
  return (visited, axioms)

/-- Import dependencies without our declarations, then ask the Lean kernel to
replay the safe, non-partial declarations in each new module. Also traverse
the dependencies of all the theorems, including private supporting lemmas. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args == ["Selmer"] || args == ["Bridge"] || args == ["Selmer", "Bridge"] ||
      args == ["Bridge.Simultaneous"] || args == ["Bridge.Density"] ||
      args == ["Bridge.InertiaTest"] || args == ["Added", "Bridge"] ||
      args == ["Added", "Bridge", "Bridge.InertiaTest"] ||
      args == ["Added", "Bridge", "Bridge.SignedTest"] ||
      args == ["Added", "Bridge", "Bridge.JointTest"] do
    throw (IO.userError "Use Selmer, Bridge, Selmer Bridge, Bridge.Simultaneous, Bridge.Density, Bridge.InertiaTest, Added Bridge, Added Bridge Bridge.InertiaTest, Added Bridge Bridge.SignedTest or Added Bridge Bridge.JointTest")
  let req : Array Import := args.toArray.map (fun n => { module := n.toName })
  let full ← importModules req {} 0
  let extra : Array Name := #[
    `ArithmeticTables,
    `CompactEquivalence,
    `FiniteCupAudit,
    `FrameCertificate,
    `GramAudit,
    `HalfLocal,
    `HyperbolicTests,
    `LocalPower,
    `LocalProjection,
    `MarkedSwitch,
    `NormCertificate,
    `NormalizedSwitch,
    `PowerCertificate,
    `PowerNorm,
    `PrimePowerSwitch,
    `PrimitiveCoefficient,
    `PrimitiveFrame,
    `PrimitiveInput,
    `PrimitiveQuotient,
    `PrimitiveTower,
    `ReducedTables,
    `SelmerAudit,
    `SwitchDifference,
    `TestConverse,
    `TestEuler,
    `Added]
  let ours := full.header.moduleNames.filter (fun n =>
    extra.contains n || (`Selmer).isPrefixOf n || (`Bridge).isPrefixOf n || (`ECPoints).isPrefixOf n)
  if args.contains "Added" then
    for n in extra do
      unless ours.contains n do throw (IO.userError s!"Missing module {n}")
  if args.contains "Selmer" || args.contains "Added" then
    unless (ours.filter ((`Selmer).isPrefixOf ·)).size == 434 do
      throw (IO.userError "Expected 433 Selmer modules plus the import root")
  for n in req do
    unless ours.contains n.module do throw (IO.userError s!"Missing module {n.module}")
  IO.println s!"Selected {ours.size} modules."
  let mut deps : Array Import := #[]
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  let mut skipped := 0
  for n in ours do
    let mod := full.header.moduleData[(full.getModuleIdx? n).get!]!
    for imp in mod.imports do
      if !(ours.contains imp.module) && !deps.any (fun d => d.module == imp.module) then
        deps := deps.push imp
    for c in mod.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw (IO.userError s!"Skipped theorem {c.name}")
        IO.println s!"Skipped unsafe or partial {n}  {c.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then throw (IO.userError s!"New axiom {c.name}")
      if let .thmInfo _ := c then
        proofs := proofs.push c.name
      if let some other := additions[c.name]? then
        unless other.levelParams == c.levelParams && other.type == c.type do throw (IO.userError s!"Conflicting signatures at {c.name}")
        unless other.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throw (IO.userError s!"Conflicting bodies at {c.name}")
        IO.println s!"Repeated identical declaration {c.name}"
      additions := additions.insert c.name c
  let base ← importModules deps {} 0
  for n in ours do
    if (base.getModuleIdx? n).isSome then throw (IO.userError "Unexpected local dependency")
  -- A generated theorem can also occur in a dependency. Lean's replay
  -- accepts duplicate theorem signatures. Recheck each such proof under a
  -- fresh name as well, and require the original base theorem to match.
  let mut checked := additions
  for (n,c) in additions.toList do
    if let some b := base.toKernelEnv.find? n then
      let .thmInfo t := c | throw (IO.userError s!"Non-theorem already in base {n}")
      let .thmInfo u := b | throw (IO.userError s!"Non-theorem collision in base {n}")
      unless t.levelParams == u.levelParams && t.type == u.type && t.all == u.all &&
          t.value == u.value && t.all == [n] do
        throw (IO.userError s!"Different theorem already in base {n}")
      let fresh := `PortReplay ++ n
      if checked.contains fresh || (base.toKernelEnv.find? fresh).isSome then
        throw (IO.userError s!"Replay alias already defined {fresh}")
      checked := checked.insert fresh (.thmInfo { t with name := fresh, all := [fresh] })
      IO.println s!"Identical base theorem also replayed under a fresh name {n}"
  let kernel ← Kernel.Environment.replay checked base.toKernelEnv
  for (n,c) in checked.toList do
    let some v := kernel.find? n | throw (IO.userError s!"Missing replay declaration {n}")
    unless v.levelParams == c.levelParams && v.type == c.type do
      throw (IO.userError s!"Changed replay signature {n}")
  for (n,c) in additions.toList do
    let some v := kernel.find? n | throw (IO.userError s!"Missing kernel declaration {n}")
    unless v.levelParams == c.levelParams && v.type == c.type do throw (IO.userError s!"Changed kernel signature {n}")
  IO.println s!"Verified all {additions.size} kernel signatures."
  let (reachable, axioms) ← auditFrom kernel (additions.toList.toArray.map Prod.fst)
  IO.println s!"Every safe project declaration contributes to the dependency graph of {reachable.size} declarations."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in axioms.toList do
    unless allowed.contains n do throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"Kernel replay passed for {additions.size} safe declarations. Skipped {skipped} unsafe or partial declarations."
  IO.println s!"{proofs.size} theorem declarations including generated helpers. Dependencies {axioms.toList}"
