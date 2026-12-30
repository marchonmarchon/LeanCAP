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
import LeanCAP.Banach
import LeanCAP.Cubic
import LeanCAP.Fredholm
import LeanCAP.Backtrack
import LeanCAP.Generated
import LeanCAP.Benchmark
import LeanCAP.Mixed
import LeanCAP.Rectangular
import LeanCAP.BratuBounds
import LeanCAP.Discovered
import LeanCAP.Found3
open Lean
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashMap Name Name := {}
  let mut count := 0
  let mut batches : Std.HashSet (Nat × Name) := {}
  let batch (m : Name) : Nat :=
    if m == `LeanCAP.GraphCount then 10
    else if m == `LeanCAP.GridMaximum then 9
    else if m == `LeanCAP.Atlas then 8
    else if m == `LeanCAP.Engine then 7
    else if [`LeanCAP.Section,`LeanCAP.Uniform,`LeanCAP.Stitch,`LeanCAP.Models,`LeanCAP.BPath,
      `LeanCAP.BPass,`LeanCAP.Through].contains m then 1
    else if [`LeanCAP.CPath,`LeanCAP.CPass,`LeanCAP.Both].contains m then 2
    else if [`LeanCAP.Maximum,`LeanCAP.Strict].contains m then 3
    else if [`LeanCAP.Bench,`LeanCAP.Columns,`LeanCAP.Located,`LeanCAP.B32Data,
      `LeanCAP.B32Table,`LeanCAP.B32Cells].contains m then 4
    else if [`LeanCAP.B32Rows,`LeanCAP.B32Fold].contains m then 5
    else if [`LeanCAP.Reaction,`LeanCAP.RDData,`LeanCAP.RDTable,`LeanCAP.RDCells,
      `LeanCAP.RDRows,`LeanCAP.RDFold].contains m then 6 else 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`LeanCAP).isPrefixOf name then
      for c in data.constants do
        if let .thmInfo _ := c then
          if let some prior := seen[c.name]? then
            logInfo m!"repeated {c.name} in {prior} and {name}"
          seen := seen.insert c.name name
          batches := batches.insert (batch name,c.name)
          count := count+1
  logInfo m!"entries={count} distinct names={seen.size} per-batch total={batches.size}"
