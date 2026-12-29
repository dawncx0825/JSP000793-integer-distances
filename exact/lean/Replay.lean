import Lean
import Lean.Replay

open Lean

/-- Load the compiled project solely as the source of declarations. Replay its
safe declarations in a fresh kernel environment containing the dependencies
but no project module. Use the Lean distribution matching lean-toolchain. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Paper}] {} (trustLevel := 0)
  let names := src.header.moduleNames
  let own := fun (n : Name) => (`JSP793).isPrefixOf n || n == `Paper
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  let mut count := 0
  for i in [:names.size] do
    let mod := names[i]!
    if !own mod then continue
    count := count + 1
    let data := src.header.moduleData[i]!
    for imp in data.imports do
      unless own imp.module || deps.any (·.module == imp.module) do
        deps := deps.push imp
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skip := skip + 1
      else
        if let .axiomInfo _ := c then throw <| IO.userError s!"Project axiom {c.name}"
        decls := decls.insert c.name c
  let base ← importModules deps {} (trustLevel := 0)
  if base.header.moduleNames.any own then throw <| IO.userError "Unexpected project module in base"
  IO.println s!"Replaying {decls.size} safe declarations from {count} project modules. Unsafe/partial skipped: {skip}."
  for (n,_) in decls.toList do
    if base.contains n then throw <| IO.userError s!"Already in base: {n}"
  let checked ← Lean.Environment.replay decls base
  if skip != 0 then throw <| IO.userError "Incomplete kernel replay"
  for target in [`JSP793.Paper.maximum, `JSP793.Paper.squares, `JSP793.Paper.realization, `JSP793.Paper.uniform, `JSP793.Max.maximizing_compact, `JSP793.small_any_disk, `JSP793.Paper.double_value, `JSP793.Paper.sum_eq] do
    unless decls.contains target && checked.contains target do
      throw <| IO.userError s!"Missing declaration {target}"
    IO.println s!"Kernel replay OK: {target}"
