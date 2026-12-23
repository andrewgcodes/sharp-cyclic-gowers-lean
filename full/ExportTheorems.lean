import Export

/-! Run the pinned exporter on every theorem of the specified modules,
including internal lemmas. The module inventory comes from the source build. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ReviewAll }] {}
  let requested := NameSet.ofList ((← IO.FS.lines "modules.txt").toList.map String.toName)
  let mut found := 0
  let mut roots : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if requested.contains mod then
      found := found + 1
      for c in data.constants do
        if c.isTheorem then
          if c.isUnsafe then throw <| IO.userError s!"Unsafe theorem: {c.name}"
          roots := roots.insert c.name
  if found != requested.size || roots.isEmpty then
    throw <| IO.userError s!"Incomplete inventory: {found} of {requested.size} modules"
  let names := roots.toList.toArray.qsort Name.lt
  IO.FS.writeFile "theorems.txt" (String.join (names.toList.map fun n => s!"{n}\n"))
  M.run env do
    let _ ← initState env []
    dumpMetadata
    for c in names do
      modify (fun st => { st with noMDataExprs := {} })
      dumpConstant c
    for c in names do
      unless (← get).visitedConstants.contains c do
        throw <| IO.userError s!"Missing theorem: {c}"
  IO.eprintln s!"Exported {names.size} theorem roots in {found} modules"
