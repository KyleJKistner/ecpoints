import ECPoints
import Lean.Util.CollectAxioms

/-!
Run from the directory containing this file with `lake env lean Audit.lean`.
Inspect all imported project theorems, including private and generated
theorems. Share the traversal of their transitive dependencies.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for file in ← System.FilePath.readDir "ECPoints" do
    if file.path.extension == some "lean" then
      let mod := Name.str `ECPoints (file.path.fileStem.getD "")
      unless (env.getModuleIdx? mod).isSome do
        throwError "Missing import: {mod}"
      count := count + 1
  unless count > 0 do
    throwError "No ECPoints sources found"
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ECPoints).isPrefixOf mod then
      for c in data.constants do
        if c.isTheorem then names := names.push c.name
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, s) := (visit.run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked imports of {count} source modules. Transitive axioms: {s.axioms}"

#check ECPoints.Lines.Line.uniform
#check ECPoints.Example.rank_gain
#check ECPoints.MassTransfer.cubic
#check ECPoints.MassTransfer.all_degrees
#check ECPoints.Lines.Line.primitive_rank_gain
#check ECPoints.Lines.Line.full_symmetric
#check ECPoints.Lines.fresh
#check ECPoints.Lines.infinitely_many
