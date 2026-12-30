import LeanCAP.Robust
import LeanCAP.Enclose
import LeanCAP.NormalForms
open Lean
run_cmd do
  let env ← getEnv
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `LeanCAP.Enclose || m == `LeanCAP.NormalForms || m == `LeanCAP.Robust then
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
#print axioms LeanCAP.Enclose.witness
#print axioms LeanCAP.Enclose.enclose
#print axioms LeanCAP.NormalForms.hopf
#print axioms LeanCAP.NormalForms.transcritical
#print axioms LeanCAP.NormalForms.pitchfork
#print axioms LeanCAP.Robust.lorenzOrigin
