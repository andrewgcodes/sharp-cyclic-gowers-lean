import ReviewAll
import Lean

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := NameSet.ofList ((← IO.FS.lines "modules.txt").toList.map String.toName)
  let mods := env.header.moduleNames
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut alternates := #[]
  let mut checked := 0
  let mut found := 0
  for mod in mods, data in env.header.moduleData do
    unless targets.contains mod do continue
    found := found + 1
    for c in data.constants do
      let some info := env.find? c.name | throwError "missing constant {c.name}"
      unless c.type == info.type && c.levelParams == info.levelParams do
        throwError "different types for {c.name} in {mod}"
      -- Lean can generate the same equation theorem independently in several modules.
      -- Check the proof discarded by the import merge under a fresh name.
      if c.value? (allowOpaque := true) != info.value? (allowOpaque := true) then
        let .thmInfo thm := c | throwError "different definitions for {c.name} in {mod}"
        unless info.isTheorem do throwError "unexpected declaration kind for {c.name}"
        let key := Name.num `AlternateProof alternates.size
        let decl := Declaration.thmDecl { thm with name := key, all := [key] }
        match env.toKernelEnv.addDeclCore 0 0 decl none with
        | .error _ => throwError "kernel rejected {c.name} from {mod}"
        | .ok _ => pure ()
        for dep in c.getUsedConstantsAsSet do
          let deps ← collectAxioms dep
          unless deps.all (allowed.contains ·) do
            throwError "unexpected axioms for {c.name} via {dep}: {deps}"
        alternates := alternates.push s!"{mod}\t{c.name}\n"
      if seen.contains c.name then continue
      seen := seen.insert c.name
      let axs ← collectAxioms c.name
      unless axs.all (allowed.contains ·) do
        throwError "unexpected axioms for {c.name}: {axs}"
      if c.isTheorem then checked := checked + 1
      if let some range ← findDeclarationRanges? c.name then
        IO.println s!"{mod}\t{range.selectionRange.pos.line}\t{c.name}\t{axs}"
  unless found == targets.size do throwError "missing modules ({found}/{targets.size})"
  IO.FS.writeFile "alternate-proofs.tsv" ("Module\tTheorem\n" ++ String.join alternates.toList)
  IO.println s!"Checked {seen.size} constants including {checked} theorems in {found} modules"
