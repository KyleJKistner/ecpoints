import MRField
import Lean.Util.FoldConsts

/- Read-only audit. Lists project declarations and edges within the project.
   The presence of an import does not count as a declaration reference.
   Inductive declarations include the structural edges in Lean's
   ConstantInfo.getUsedConstantsAsSet. -/
open Lean
set_option maxHeartbeats 25000000 in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let project := fun (n : Name) => (`MRChecks).isPrefixOf n || (`MRField).isPrefixOf n
  let isLocal := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => project names[i.toNat]!
    | none => false
  for modName in names, data in env.header.moduleData do
    if project modName then
      for c in data.constants do
        let allRefs := c.getUsedConstantsAsSet.toList.filter isLocal
        let tyRefs := c.type.getUsedConstantsAsSet.toList.filter isLocal
        let kind := match c with
          | .thmInfo _ => "thm"
          | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive"
          | .defnInfo _ => "def"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
        let j := Json.mkObj [
          ("module", toJson modName.toString),
          ("name", toJson c.name.toString),
          ("kind", toJson kind),
          ("refs", toJson (allRefs.map Name.toString)),
          ("typeRefs", toJson (tyRefs.map Name.toString))]
        IO.println ("MRDEP " ++ j.compress)
