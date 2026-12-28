import Generated
open Lean
run_cmd do
  let env ← getEnv
  let root ← IO.getEnv "LEANCAP_EXPECTED"
  let num ← IO.getEnv "LEANCAP_FOLDS"
  let exactMode ← IO.getEnv "LEANCAP_COUNT"
  let degreeMode ← IO.getEnv "LEANCAP_DEGREE"
  let mut names : Array String := #[]
  let mut entries := 0
  let mut folds := 0
  let mut found := false
  let mut state : CollectAxioms.State := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `Generated then
      for c in data.constants do
        if c.isAxiom then throwError "generated axiom"
        if let .thmInfo _ := c then
          names := names.push c.name.toString
          state := (((CollectAxioms.collect c.name).run env).run state).2
          entries := entries+1
          if degreeMode == some "yes" && some c.name.toString == root.map (· ++ ".exactCount") then
            let seen := (((CollectAxioms.collect c.name).run env).run {}).2.visited
            unless seen.contains `LeanCAP.GraphCount.exhaust do throwError "missing degree proof"
            if num != some "0" then
              unless seen.contains `LeanCAP.GraphCount.critical_of_turn do throwError "missing tangent proof"
              for i in [:((num.getD "0").toNat?.getD 0)] do
                unless seen.contains (c.name.getPrefix ++ Name.mkSimple ("isolated" ++ toString i)) do
                  throwError "missing isolated witness {i}"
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
  if let some r := root then
    unless names.contains (r ++ ".branch") && num == some (toString folds) do
      throwError "wrong branch or fold count"
    for i in [:folds] do
      unless names.contains (r ++ ".isolated" ++ toString i) do throwError "missing fold {i}"
      for j in [:i] do
        unless names.contains (r ++ ".separate" ++ toString j ++ "_" ++ toString i) do
          throwError "missing separation proof"
    if exactMode == some "yes" then
      for suffix in [".exactCount",".graphExact",".critical",".curvature"] do
        unless names.contains (r ++ suffix) do throwError "missing count proof {suffix}"
  for a in state.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected dependency {a}"
  logInfo m!"PASS connected branch, {folds} fold proofs, {entries} generated entries audited"
