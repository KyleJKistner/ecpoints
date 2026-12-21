import PrimitiveQuotient
import LocalPower
import PowerNorm
import PrimitiveInput
import PrimitiveCoefficient
import PrimitiveFrame
import PrimitiveTower
import NormalizedSwitch
import FiniteCupAudit
import MarkedSwitch
import Lean.Util.CollectAxioms

/-! Check all theorems in the supplemental modules, including generated declarations.
This uses Lean's dependency collector. It does not replay imported proofs. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := #[`GramAudit, `SelmerAudit, `FiniteCupAudit, `PrimePowerSwitch, `SwitchDifference, `MarkedSwitch, `NormalizedSwitch, `PrimitiveTower, `PrimitiveFrame, `PrimitiveCoefficient, `PrimitiveInput, `PowerNorm, `LocalPower, `PrimitiveQuotient]
  for mod in modules do
    unless (env.getModuleIdx? mod).isSome do
      throwError "Missing audit module: {mod}"
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains mod then
      for c in data.constants do
        if c.isTheorem then names := names.push c.name
  unless names.size > 0 do
    throwError "No audit theorems found"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, deps) := (visit.run env).run {}
  for ax in deps.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked {names.size} theorem declarations across {modules.size} modules. Transitive axioms: {deps.axioms}"

#print axioms Selmer.ArithDual.Audit.compact_of_tests
#print axioms ECPoints.PrimePowerSwitch.specialization_injective_iff
#print axioms ECPoints.PrimePowerSwitch.frame_family
#print axioms ECPoints.PrimePowerSwitch.Probe.extract_mono
#print axioms ECPoints.PrimePowerSwitch.bitdiff_of_readings
#print axioms ECPoints.PrimePowerSwitch.cyclotomic_bitdiff
#print axioms ECPoints.PrimePowerSwitch.normalized_family
#print axioms ECPoints.PrimePowerSwitch.norm_family_at_power
