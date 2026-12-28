import LeanChecker.Replay
open Lean
unsafe def main : IO Unit := do
  let names := [`LeanCAP.Fold,`LeanCAP.Tube,`LeanCAP.Crossing,`LeanCAP.Example,`LeanCAP.Chain,`LeanCAP.Banach,`LeanCAP.Cubic,
    `LeanCAP.Inverse,`LeanCAP.Fredholm,`LeanCAP.Adaptive,`LeanCAP.Implicit,
    `LeanCAP.Polynomial,`LeanCAP.Backtrack,`LeanCAP.Generated,
    `LeanCAP.Box,`LeanCAP.FoldData,`LeanCAP.Mixed,`LeanCAP.Rectangular,`LeanCAP.Geometry,`LeanCAP.Enclosure,`LeanCAP.Track,`LeanCAP.Benchmark,
    `LeanCAP.Interval,`LeanCAP.Jet,`LeanCAP.Bratu,`LeanCAP.JetTests,`LeanCAP.Run,`LeanCAP.Discovered,`LeanCAP.Found3,`LeanCAP.BratuRun,`LeanCAP.BratuBounds,`LeanCAP.GlobalBratu,
    `LeanCAP.Fixed,`LeanCAP.Stencil,`LeanCAP.Checks,`LeanCAP.Shoot,`LeanCAP.Transport,
    `LeanCAP.Concave,`LeanCAP.Peak,`LeanCAP.Bratu16,`LeanCAP.Sparse,`LeanCAP.SparseTest,
    `LeanCAP.Regular,`LeanCAP.CheckSystem,`LeanCAP.Dot,`LeanCAP.System,`LeanCAP.Augmented,`LeanCAP.Consequences,`LeanCAP.Pack,`LeanCAP.CertFold,`LeanCAP.Auto,`LeanCAP.SmallFold,`LeanCAP.Grid,`LeanCAP.BratuModel,`LeanCAP.Witness,`LeanCAP.Location,`LeanCAP.Cached,`LeanCAP.Table,`LeanCAP.Cells,`LeanCAP.Rows,`LeanCAP.GridCheck,`LeanCAP.FullFold]
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for n in names do
    let parts ← readModuleDataParts #[← findOLean n]
    if h : parts.size = 0 then throw (IO.userError "empty module") else
    let m := parts[0].1
    for d in m.imports do
      unless names.contains d.module || deps.any (fun i => i.module == d.module) do
        deps := deps.push d
    for c in m.constants do
      if c.isAxiom then throw (IO.userError s!"axiom {c.name}")
      cs := cs.insert c.name c
  let env ← importModules deps {} 0
  for n in names do
    if env.header.moduleNames.contains n then throw (IO.userError "preloaded")
  let out ← env.replay' cs
  let mut k := 0
  for (n,c) in cs do
    if let .thmInfo _ := c then
      if (out.toKernelEnv.find? n).isNone then throw (IO.userError s!"missing {n}")
      k := k+1
  IO.println s!"PASS: {names.length} modules, {k} theorem entries replayed."
