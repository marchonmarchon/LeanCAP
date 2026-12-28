import Generated
open Lean
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut found := false
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `Generated then
      for c in data.constants do
        if c.isAxiom then throwError "generated axiom"
        if let .thmInfo _ := c then
          let s := (((CollectAxioms.collect c.name).run env).run {}).2
          for a in s.axioms do
            unless #[`propext,`Classical.choice,`Quot.sound].contains a do
              throwError "unexpected dependency {a}"
          count := count+1
          if c.name == (c.name.getPrefix ++ `fold) then
            for n in [`LeanCAP.Engine.fold,`LeanCAP.Cert.matches_auto,`LeanCAP.Cert.regularZero,
                      `LeanCAP.simpleFold,c.name.getPrefix ++ `checked,c.name.getPrefix ++ `translation] do
              unless s.visited.contains n do throwError "missing dependency {n}"
            found := true
  unless found do throwError "missing fold"
  logInfo m!"PASS generated fold dependencies and axiom audit ({count} entries)"
