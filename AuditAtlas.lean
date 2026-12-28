import Generated
open Lean
run_cmd do
  let env ← getEnv
  let mut entries := 0
  let mut folds := 0
  let mut found := false
  let mut state : CollectAxioms.State := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `Generated then
      for c in data.constants do
        if c.isAxiom then throwError "generated axiom"
        if let .thmInfo _ := c then
          state := (((CollectAxioms.collect c.name).run env).run state).2
          entries := entries+1
          let branch := c.name == (c.name.getPrefix ++ `branch)
          let isolated := c.name.toString.splitOn "." |>.getLast! |>.startsWith "isolated"
          if branch || isolated then
            let s := (((CollectAxioms.collect c.name).run env).run {}).2
            let expected := if branch then
              [`LeanCAP.Atlas.traces,`LeanCAP.Atlas.cachedTest,c.name.getPrefix ++ `translation]
              else [`LeanCAP.Atlas.isolate,`LeanCAP.Cert.matches_auto,`LeanCAP.simpleFold]
            for n in expected do
              unless s.visited.contains n do throwError "missing dependency {n}"
            if branch then found := true else folds := folds+1
  unless found do throwError "missing connected branch"
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected dependency {a}"
  logInfo m!"PASS connected branch, {folds} fold proofs, {entries} generated entries audited"
