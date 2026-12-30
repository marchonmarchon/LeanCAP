import GlobalCheck
open Lean
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut acc : CollectAxioms.State := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `GlobalCheck then
      for c in data.constants do
        if c.isAxiom then throwError "generated axiom"
        if let .thmInfo _ := c then
          acc := (((CollectAxioms.collect c.name).run env).run acc).2
          count := count+1
  for a in acc.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected dependency {a}"
  unless count > 0 do throwError "empty batch"
  IO.println s!"PASS batch audit ({count} entries)"
