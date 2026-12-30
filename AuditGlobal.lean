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
          count := count+1
          if c.name == `GlobalCheck.result then
            let family := s.visited.contains `LeanCAP.Classification.certified
            let compact := s.visited.contains `LeanCAP.Classification.closedCount
            if family == compact then throwError "expected exactly one classification method"
            let required := if family then
              [`LeanCAP.Classification.threePieces, `LeanCAP.Classification.countTransfer,
               `LeanCAP.Classification.reduction]
            else [`LeanCAP.Classification.reduceRational]
            if env.contains `GlobalCheck.model then
              if env.contains `GlobalCheck.region then
                for n in [`LeanCAP.Elimination.restricted, `GlobalCheck.selection] do
                  unless s.visited.contains n do throwError "missing region dependency {n}"
              for n in [`LeanCAP.Elimination.transfer, `LeanCAP.Elimination.consequence,
                        `GlobalCheck.leftBound, `GlobalCheck.rightBound,
                        `GlobalCheck.equivalence, `GlobalCheck.scalarCount] do
                unless s.visited.contains n do throwError "missing planar dependency {n}"
            for n in required do
              unless s.visited.contains n do throwError "missing dependency {n}"
            found := true
  unless found do throwError "missing result"
  logInfo m!"PASS generated classification dependencies and axiom audit ({count} entries)"
