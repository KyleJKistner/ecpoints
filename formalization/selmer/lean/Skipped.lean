import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Selmer}] {} 0
  for n in env.header.moduleNames.filter (fun n => (`Selmer).isPrefixOf n) do
    for c in env.header.moduleData[(env.getModuleIdx? n).get!]!.constants do
      if c.isUnsafe || c.isPartial then IO.println s!"{c.isUnsafe} {c.isPartial} {c.name}"
