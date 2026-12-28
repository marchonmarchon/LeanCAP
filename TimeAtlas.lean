import LeanChecker.Replay
open Lean
unsafe def main : IO Unit := do
  let names := [`Generated]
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
  let t ← IO.monoNanosNow
  let out ← env.replay' cs
  let elapsed := (← IO.monoNanosNow) - t
  IO.println s!"kernel_ns {elapsed}"
  let mut k := 0
  for (n,c) in cs do
    if let .thmInfo _ := c then
      if (out.toKernelEnv.find? n).isNone then throw (IO.userError s!"missing {n}")
      k := k+1
  IO.println s!"PASS: {names.length} modules, {k} theorem entries replayed."
