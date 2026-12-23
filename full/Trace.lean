import ReviewAll
import Lean

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := NameSet.ofList ((← IO.FS.lines "modules.txt").toList.map String.toName)
  let mods := env.header.moduleNames
  let mut focus : NameSet := {}
  for mod in mods, data in env.header.moduleData do
    if targets.contains mod then
      for c in data.constants do
        focus := focus.insert c.name
  for mod in mods, data in env.header.moduleData do
    if targets.contains mod then
      for c in data.constants do
        let refs := c.getUsedConstantsAsSet.toList.filter (fun n => focus.contains n)
        let loc := (← findDeclarationRanges? c.name).map (·.selectionRange.pos.line) |>.getD 0
        let kind := if c.isTheorem then "thm" else if c.isUnsafe then "unsafe" else "decl"
        IO.println (toJson ([mod.toString,toString loc,kind,c.name.toString] ++ refs.map Name.toString)).compress
