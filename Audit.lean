import LeanCAP.Dynamics
import LeanCAP.Robust
import LeanCAP.Enclose
import LeanCAP.NormalForms
import LeanCAP.Chemotaxis
import LeanCAP.Elimination
import LeanCAP.Classification
import LeanCAP.GraphCount
import LeanCAP.GridMaximum
import LeanCAP.Atlas
import LeanCAP.Engine
import LeanCAP.B32Fold
import LeanCAP.RDFold
import LeanCAP.Strict
import LeanCAP.Both
import LeanCAP.Through
import LeanCAP.Consequences
import LeanCAP.FullFold
import LeanCAP.SmallFold
import LeanCAP.Bratu16
import LeanCAP.SparseTest
import LeanCAP.GlobalBratu
import LeanCAP.BratuBounds
import LeanCAP.Discovered
import LeanCAP.Found3
import LeanCAP.Benchmark
import LeanCAP.Mixed
import LeanCAP.Rectangular
import LeanCAP.Fredholm
import LeanCAP.Backtrack
import LeanCAP.Generated
import LeanCAP.Banach
import LeanCAP.Cubic
import LeanCAP.Example
#print axioms LeanCAP.quantitativeFold
#print axioms LeanCAP.Tube.validate
#print axioms LeanCAP.jacobianTest
#print axioms LeanCAP.Branch.injective
#print axioms LeanCAP.Branch.count
#print axioms LeanCAP.Example.parabola
#print axioms LeanCAP.jets
#print axioms LeanCAP.localMinimum
#print axioms LeanCAP.simpleFold
#print axioms LeanCAP.Arc.attach
#print axioms LeanCAP.Branch.glue
#print axioms LeanCAP.Cubic.cert
#print axioms LeanCAP.Cubic.throughBoth
#print axioms LeanCAP.regularSection
#print axioms LeanCAP.Branch.jetsAt

#print axioms LeanCAP.inverseBound
#print axioms LeanCAP.SimpleData.border
#print axioms LeanCAP.fredholmFold
#print axioms LeanCAP.Arc.switch
#print axioms LeanCAP.Implicit.Check.tube
#print axioms LeanCAP.Implicit.Check.run
#print axioms LeanCAP.Implicit.halve
#print axioms LeanCAP.Implicit.adaptiveStep
#print axioms LeanCAP.Implicit.polyCheck
#print axioms LeanCAP.Imported.validated
#print axioms LeanCAP.FoldData.validated
#print axioms LeanCAP.Mixed.validated
#print axioms LeanCAP.Rectangular.bounds
#print axioms LeanCAP.Turn.benchmark
#print axioms LeanCAP.Formula.system
#print axioms LeanCAP.Formula.mixed
#print axioms LeanCAP.Bratu.critical_row
#print axioms LeanCAP.Bratu.window
#print axioms LeanCAP.Bratu.peakBound
#print axioms LeanCAP.Bratu.crossing
#print axioms LeanCAP.Run.continueN
#print axioms LeanCAP.Discovered.validated
#print axioms LeanCAP.Found3.validated
#print axioms LeanCAP.Bratu.globalFold
#print axioms LeanCAP.B16.fold
#print axioms LeanCAP.Sparse.Code.jacobian
open Lean
run_cmd do
  let env ← getEnv
  for (target, needed) in [
      (`LeanCAP.B16.fold,[`LeanCAP.B16.centerCert,`LeanCAP.B16.wideCert,`LeanCAP.B16.transport,
        `LeanCAP.B16.unique,`LeanCAP.B16.derivatives,`LeanCAP.Fixed.Holds.exp]),
      (`LeanCAP.Sparse.Code.jacobian,[`LeanCAP.Sparse.Code.omitted,`LeanCAP.Sparse.Code.sound]),
      (`LeanCAP.Bratu.globalFold,[`LeanCAP.Bratu.trap,`LeanCAP.Bratu.symmetric,`LeanCAP.quantitativeFold]),
      (`LeanCAP.Bratu.crossing,[`LeanCAP.Bratu.symmetric,`LeanCAP.quantitativeFold,
        `LeanCAP.Run.continueN,`LeanCAP.Arc.switch,`LeanCAP.Implicit.halve]),
      (`LeanCAP.Formula.system,[`LeanCAP.Formula.second,`LeanCAP.Interval.Has.times]),
      (`LeanCAP.Discovered.validated,[`LeanCAP.Box.solve]),
      (`LeanCAP.Found3.validated,[`LeanCAP.Box.solve])] do
    let s := (((CollectAxioms.collect target).run env).run {}).2
    for n in needed do
      unless s.visited.contains n do throwError "missing dependency {n}"
      logInfo m!"PASS: {target} depends on {n}"
run_cmd do
  let env ← getEnv
  let s := (((CollectAxioms.collect `LeanCAP.Turn.benchmark).run env).run {}).2
  for n in [`LeanCAP.fredholmFold,`LeanCAP.inverseBound,`LeanCAP.Implicit.halve,
    `LeanCAP.Arc.switch,`LeanCAP.Tube.validate,`LeanCAP.FoldData.row1] do
    unless s.visited.contains n do throwError "missing dependency {n}"
    logInfo m!"PASS: benchmark depends on {n}"
run_cmd do
  let env ← getEnv
  let mut k := 0
  let mut state : CollectAxioms.State := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`LeanCAP).isPrefixOf name then
      for c in data.constants do
        let n := c.name
        if c.isAxiom then throwError "unexpected axiom {n}"
        if let .thmInfo _ := c then
          state := (((CollectAxioms.collect n).run env).run state).2
          for a in state.axioms do
            unless #[`propext, `Classical.choice, `Quot.sound].contains a do
              throwError "unexpected dependency {n} on {a}"
          k := k + 1
  if k == 0 then throwError "no theorems found"
  logInfo m!"PASS: checked transitive axioms of {k} theorem entries."
#print axioms LeanCAP.Cert.fullFold
#print axioms LeanCAP.Cert.small_fold
run_cmd do
  let env ← getEnv
  let s := (((CollectAxioms.collect `LeanCAP.Cert.fullFold).run env).run {}).2
  for n in [`LeanCAP.Cert.verify,`LeanCAP.Cert.regularZero,`LeanCAP.Cert.augmented,
      `LeanCAP.Cert.grid_matches,`LeanCAP.Cert.cells,`LeanCAP.Cert.rows,
      `LeanCAP.Cert.cached,`LeanCAP.Cert.location,`LeanCAP.simpleFold,
      `LeanCAP.Sparse.Code.omitted,`LeanCAP.Fixed.Holds.exp] do
    unless s.visited.contains n do throwError "missing dependency {n}"
    logInfo m!"fullFold uses {n}"
  for n in s.visited do
    if (`LeanCAP.B16).isPrefixOf n || (`LeanCAP.Bratu).isPrefixOf n then
      throwError "old Bratu dependency {n}"
  logInfo "PASS no old Bratu namespace in fullFold proof"
#print axioms LeanCAP.PAL.CubicData.through
#print axioms LeanCAP.PAL.BratuData.through
run_cmd do
  let env ← getEnv
  for (target,needed) in [
    (`LeanCAP.PAL.CubicData.through,[`LeanCAP.PAL.CubicData.accepted,`LeanCAP.Cubic.throughBoth]),
    (`LeanCAP.PAL.BratuData.through,[`LeanCAP.PAL.BratuData.accepted,`LeanCAP.Cert.fullFold,
      `LeanCAP.PAL.BratuData.contained])] do
    let s := (((CollectAxioms.collect target).run env).run {}).2
    for n in needed ++ [`LeanCAP.PAL.stitch,`LeanCAP.PAL.uniform,`LeanCAP.PAL.estimates,
        `LeanCAP.PAL.joinBox,`LeanCAP.Cert.regularZero] do
      unless s.visited.contains n do throwError "missing dependency {n}"
      logInfo m!"PASS {target} uses {n}"
    for n in s.visited do
      if (`LeanCAP.B16).isPrefixOf n || (`LeanCAP.Bratu).isPrefixOf n then
        throwError "old Bratu dependency {n}"
    logInfo m!"PASS {target} excludes old Bratu proofs"
#print axioms LeanCAP.PAL.BratuData.maximum
run_cmd do
  let env ← getEnv
  let s := (((CollectAxioms.collect `LeanCAP.PAL.BratuData.maximum).run env).run {}).2
  for n in [`LeanCAP.PAL.BratuData.through,`LeanCAP.PAL.green,`LeanCAP.PAL.positive,
    `LeanCAP.PAL.top,`LeanCAP.PAL.null_eq,`LeanCAP.Cert.fullFold,`Real.add_one_lt_exp] do
    unless s.visited.contains n do throwError "missing dependency {n}"
    logInfo m!"PASS maximum uses {n}"
  for n in s.visited do
    if (`LeanCAP.B16).isPrefixOf n || (`LeanCAP.Bratu).isPrefixOf n then
      throwError "old Bratu dependency {n}"
  logInfo "PASS maximum excludes both earlier Bratu proofs"
#print axioms LeanCAP.Scale.B32.fold
#print axioms LeanCAP.Scale.RD.fold
run_cmd do
  let env ← getEnv
  for (target,needed) in [
    (`LeanCAP.Scale.B32.fold,[`LeanCAP.Scale.B32.pattern_ok,`LeanCAP.Scale.B32.cells,
      `LeanCAP.Scale.B32.rows,`LeanCAP.Scale.B32.enclosure]),
    (`LeanCAP.Scale.RD.fold,[`LeanCAP.Scale.RD.pattern_ok,`LeanCAP.Scale.RD.cells,
      `LeanCAP.Scale.RD.rows,`LeanCAP.Scale.RD.enclosure])] do
    let s := (((CollectAxioms.collect target).run env).run {}).2
    for n in needed ++ [`LeanCAP.Scale.autoFold,`LeanCAP.Scale.compress_eq,
        `LeanCAP.Scale.sparseCheck,`LeanCAP.Cert.matches_auto,`LeanCAP.Cert.regularZero,
        `LeanCAP.Cert.augmented,`LeanCAP.simpleFold] do
      unless s.visited.contains n do throwError "missing dependency {n}"
      logInfo m!"PASS {target} uses {n}"
    for n in s.visited do
      if (`LeanCAP.B16).isPrefixOf n || (`LeanCAP.Bratu).isPrefixOf n ||
         (`LeanCAP.PAL).isPrefixOf n || n == `LeanCAP.Cert.fullFold then
        throwError "unexpected model dependency {n}"
    logInfo m!"PASS {target} excludes the old Bratu and continuation proofs"
#print axioms LeanCAP.Engine.fold
#print axioms LeanCAP.Atlas.step
#print axioms LeanCAP.Atlas.traces
#print axioms LeanCAP.Atlas.cachedTest
#print axioms LeanCAP.Atlas.isolate
#print axioms LeanCAP.Atlas.seam
#print axioms LeanCAP.Scale.GridMaximum.maximum32
#print axioms LeanCAP.GraphCount.critical_of_turn
#print axioms LeanCAP.GraphCount.exhaust
