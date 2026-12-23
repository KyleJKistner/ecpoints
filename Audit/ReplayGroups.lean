-- Adapted for MRField and MRChecks from the project replay checker.
import Lean
import Lean.Replay
import Lean.Compiler.Old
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
    if c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Untrusted dependency {n}")
    for dep in c.getUsedConstantsAsSet do
      unless visited.contains dep do pending := pending.push dep
  return (visited, axioms)

/-- Import dependencies without our declarations, then ask the Lean kernel to
replay the safe, non-partial declarations in each new module. Also traverse
the dependencies of all the theorems, including private supporting lemmas. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.isEmpty do throw (IO.userError "Pass no command-line arguments")
  let req : Array Import := #[{ module := `MRField }]
  let full ← importModules req {} 0
  let project := fun (n : Name) =>
    (`MRField).isPrefixOf n || (`MRChecks).isPrefixOf n
  let ours := full.header.moduleNames.filter project
  unless ours.contains `MRChecks && ours.contains `MRField do
    throw (IO.userError "Expected both project import roots")
  for mod in full.header.moduleNames do
    if project mod || (`OAI).isPrefixOf mod then
      IO.println s!"MRSOURCE {mod}"
  IO.println s!"Selected {ours.size} modules."
  let mut deps : Array Import := #[]
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut proofs : Array Name := #[]
  let mut helpers : Array DefinitionVal := #[]
  for n in ours do
    let mod := full.header.moduleData[(full.getModuleIdx? n).get!]!
    for imp in mod.imports do
      if !(ours.contains imp.module) && !deps.any (fun d => d.module == imp.module) then
        deps := deps.push imp
    for c in mod.constants do
      if c.isUnsafe then throw (IO.userError s!"Unexpected unsafe declaration {c.name}")
      -- Lean/Elab/PreDefinition/Basic.lean constructs these with DefinitionSafety.partial.
      if c.isPartial then
        let .defnInfo d := c | throw (IO.userError s!"Unexpected partial declaration {c.name}")
        let some parent := Compiler.isUnsafeRecName? d.name |
          throw (IO.userError s!"Unexpected partial name {d.name}")
        let some (.defnInfo q) := mod.constants.find? (·.name == parent) |
          throw (IO.userError s!"Missing recursive parent in {n} for {d.name}")
        unless q.safety == .safe && q.type == d.type && q.levelParams == d.levelParams do
          throw (IO.userError s!"Unexpected recursive companion {d.name}")
        helpers := helpers.push d
        IO.println s!"MRHELPER {n} {d.name} {parent}"
        continue
      if let .axiomInfo _ := c then throw (IO.userError s!"New axiom {c.name}")
      if let .thmInfo _ := c then
        proofs := proofs.push c.name
        IO.println s!"MRTHM {n} {c.name}"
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
      let fresh := `MRQuestionReplay ++ n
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
  -- Standard replay omits executable companions of recursive definitions.
  -- First verify that no safe declaration depends on them. Then ask the
  -- kernel to check their original bodies separately, in a new environment.
  for d in helpers do
    if reachable.contains d.name || (kernel.find? d.name).isSome then
      throw (IO.userError s!"Executable companion reached by safe replay {d.name}")
  let mut separate := kernel
  -- The compiler records each original recursion group in DefinitionVal.all.
  -- Different groups can have different universes. Keep each group intact.
  let mut seen : NameSet := {}
  for d in helpers do
    unless d.all.contains d.name do
      throw (IO.userError s!"Missing own name in recursion group for {d.name}")
    if seen.contains d.name then continue
    let mut defs : Array DefinitionVal := #[]
    for n in d.all do
      if seen.contains n then throw (IO.userError s!"Overlapping recursion groups at {n}")
      let some v := helpers.find? (·.name == n) |
        throw (IO.userError s!"Missing member {n} of the recursion group for {d.name}")
      unless v.all == d.all && v.levelParams == d.levelParams do
        throw (IO.userError s!"Inconsistent recursive companion group for {n}")
      defs := defs.push v
      seen := seen.insert n
    IO.println s!"MRGROUP {d.all}"
    match separate.addDeclCore 0 0 (.mutualDefnDecl defs.toList) none with
    | .ok env => separate := env
    | .error ex => throw (IO.userError (← ex.toMessageData {} |>.toString))
  for d in helpers do
    let some (.defnInfo r) := separate.find? d.name |
      throw (IO.userError s!"Missing executable companion {d.name}")
    unless r.name == d.name && r.type == d.type && r.value == d.value &&
        r.levelParams == d.levelParams && r.all == d.all && r.safety == .partial do
      throw (IO.userError s!"Changed executable companion {d.name}")
  IO.println s!"Checked {helpers.size} compiler companions separately after verifying dependency isolation."
  IO.println s!"Kernel replay passed for {additions.size} safe declarations."
  IO.println s!"{proofs.size} theorem declarations including generated helpers. Dependencies {axioms.toList}"
