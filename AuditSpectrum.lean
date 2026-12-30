import GlobalCheck
open Lean
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut found := false
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `GlobalCheck then
      for c in data.constants do
        if c.isAxiom then throwError "generated axiom"
        if let .thmInfo _ := c then
          let s := (((CollectAxioms.collect c.name).run env).run {}).2
          for a in s.axioms do
            unless #[`propext,`Classical.choice,`Quot.sound].contains a do
              throwError "unexpected dependency {a}"
          if c.name == `GlobalCheck.result then
            for dep in [`GlobalCheck.jacobian, `GlobalCheck.spectral,
                `GlobalCheck.equilibrium, `GlobalCheck.characteristic] do
              unless s.visited.contains dep do throwError "missing {dep}"
            found := true
  unless found do throwError "missing spectral result"
  IO.println s!"PASS spectral dependencies and axiom audit ({count} entries)"
