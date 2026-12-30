import LeanCAP.Chemotaxis
open Lean
run_cmd do
  let env ← getEnv
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot == `LeanCAP then
      for c in d.constants do
        if c.isAxiom then throwError "axiom {c.name}"
        if let .thmInfo _ := c then
          let s := (((CollectAxioms.collect c.name).run env).run {}).2
          for a in s.axioms do
            unless #[`propext, `Classical.choice, `Quot.sound].contains a do
              throwError "unexpected {a}"
          count := count + 1
  unless count > 0 do throwError "empty audit"
  IO.println s!"PASS {count} theorem entries checked"
#print axioms LeanCAP.Chemotaxis.jacobian
#print axioms LeanCAP.Chemotaxis.reversal
#print axioms LeanCAP.Chemotaxis.noTaxis
#print axioms LeanCAP.Chemotaxis.archived
#print axioms LeanCAP.Spectral.hurwitz
#print axioms LeanCAP.Chemotaxis.lowChi
