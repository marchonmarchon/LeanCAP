import LeanCAP.Dynamics
import LeanCAP.Robust
import LeanCAP.Enclose
import LeanCAP.NormalForms
import LeanCAP.Chemotaxis
import LeanCAP.Elimination
import LeanCAP.Classification
import LeanCAP.GraphCount
import LeanCAP.GridMaximum
import LeanCAP.Adaptive
import LeanCAP.Atlas
import LeanCAP.Augmented
import LeanCAP.Auto
import LeanCAP.B32Cells
import LeanCAP.B32Data
import LeanCAP.B32Fold
import LeanCAP.B32Rows
import LeanCAP.B32Table
import LeanCAP.BPass
import LeanCAP.BPath
import LeanCAP.Backtrack
import LeanCAP.Banach
import LeanCAP.Bench
import LeanCAP.Benchmark
import LeanCAP.Both
import LeanCAP.Box
import LeanCAP.Bratu
import LeanCAP.Bratu16
import LeanCAP.BratuBounds
import LeanCAP.BratuModel
import LeanCAP.BratuRun
import LeanCAP.CPass
import LeanCAP.CPath
import LeanCAP.Cached
import LeanCAP.Cells
import LeanCAP.CertFold
import LeanCAP.Chain
import LeanCAP.CheckSystem
import LeanCAP.Checks
import LeanCAP.Columns
import LeanCAP.Concave
import LeanCAP.Consequences
import LeanCAP.Crossing
import LeanCAP.Cubic
import LeanCAP.Discovered
import LeanCAP.Dot
import LeanCAP.Enclosure
import LeanCAP.Engine
import LeanCAP.Example
import LeanCAP.Fixed
import LeanCAP.Fold
import LeanCAP.FoldData
import LeanCAP.Found3
import LeanCAP.Fredholm
import LeanCAP.FullFold
import LeanCAP.Generated
import LeanCAP.Geometry
import LeanCAP.GlobalBratu
import LeanCAP.Grid
import LeanCAP.GridCheck
import LeanCAP.Implicit
import LeanCAP.Interval
import LeanCAP.Inverse
import LeanCAP.Jet
import LeanCAP.JetTests
import LeanCAP.Located
import LeanCAP.Location
import LeanCAP.Maximum
import LeanCAP.Mixed
import LeanCAP.Models
import LeanCAP.Pack
import LeanCAP.Peak
import LeanCAP.Polynomial
import LeanCAP.RDCells
import LeanCAP.RDData
import LeanCAP.RDFold
import LeanCAP.RDRows
import LeanCAP.RDTable
import LeanCAP.Reaction
import LeanCAP.Rectangular
import LeanCAP.Regular
import LeanCAP.Rows
import LeanCAP.Run
import LeanCAP.Section
import LeanCAP.Shoot
import LeanCAP.SmallFold
import LeanCAP.Sparse
import LeanCAP.SparseTest
import LeanCAP.Stencil
import LeanCAP.Stitch
import LeanCAP.Strict
import LeanCAP.System
import LeanCAP.Table
import LeanCAP.Through
import LeanCAP.Track
import LeanCAP.Transport
import LeanCAP.Tube
import LeanCAP.Uniform
import LeanCAP.Witness
open Lean
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut acc : CollectAxioms.State := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot == `LeanCAP then
      modules := modules+1
      IO.println s!"MODULE {m}"
      for c in d.constants do
        if c.isAxiom then throwError "axiom {c.name}"
        if let .thmInfo _ := c then
          acc := (((CollectAxioms.collect c.name).run env).run acc).2
          IO.println s!"THM {m} {c.name}"
  for n in acc.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains n do
      throwError "unexpected {n}"
  IO.println s!"MODULES {modules} axioms {acc.axioms}"
