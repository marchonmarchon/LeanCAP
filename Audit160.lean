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
          count := count + 1
          let s := (((CollectAxioms.collect c.name).run env).run {}).2
          for a in s.axioms do
            unless #[`propext,`Classical.choice,`Quot.sound].contains a do
              throwError "unexpected dependency {a}"
          if c.name == `GlobalCheck.result then
            if env.contains `LeanCAP.Robust.cubicBox then
              unless s.visited.contains `LeanCAP.Robust.cubicBox || s.visited.contains `LeanCAP.Robust.cubicGrowth ||
                  s.visited.contains `LeanCAP.Robust.separatedGrowth || s.visited.contains `LeanCAP.Robust.quietBox do
                throwError "missing cubic interval proof"
            else if env.contains `GlobalCheck.M then
              if env.contains `GlobalCheck.spectralP && !(s.visited.contains `LeanCAP.Enclose.exactSpectrum) then
                throwError "missing exact spectrum proof"
              for dep in [`GlobalCheck.jacobian,`GlobalCheck.equilibrium,`LeanCAP.Enclose.enclose,
                  `LeanCAP.Enclose.disc] do
                unless s.visited.contains dep do throwError "missing {dep}"
            else
              unless s.visited.contains `GlobalCheck.identity0 do throwError "missing identity"
              unless [`LeanCAP.NormalForms.transcritical,`LeanCAP.NormalForms.pitchfork,
                  `LeanCAP.NormalForms.hopf].any (fun dep => s.visited.contains dep) do
                throwError "missing normal form theorem"
            found := true
  unless found do throwError "missing result"
  IO.println s!"PASS spectral dependencies and axiom audit ({count} entries)"
