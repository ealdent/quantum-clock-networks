import Lean
-- INSERT PROJECT IMPORTS

/-!
verify.py imports fresh objects together under distinct module names.
Inspect the kernel dependencies of *all* constants in each direct project import.
Report the positions of theorem declarations, including private helpers, so the
caller can match them to the source without parsing namespace or section scope.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let direct := env.header.imports.map (·.module)
  -- Only project theorems enter the reader's proof links. Keep the
  -- compiler's auxiliary proofs until the source declarations are known.
  let mut project : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Lean || mod == `Init || !direct.contains mod then continue
    for c in data.constants do
      if let .thmInfo info := c then project := project.insert info.name
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Lean || mod == `Init || !direct.contains mod then continue
    let checkAll := data.constNames.forM CollectAxioms.collect
    let (_, state) := (checkAll.run env).run {}
    for dep in state.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "unexpected dependency in {mod}: {dep}"
    for c in data.constants do
      if let .thmInfo info := c then
        let refs := (c.getUsedConstantsAsSet.toList.filter project.contains).map Name.toString
        if !refs.isEmpty then
          IO.println s!"R\t{info.name}\t{String.intercalate "\t" refs}"
        let n := privateToUserName info.name
        if n.isInternalDetail then continue
        let some r ← findDeclarationRanges? info.name | continue
        let deps ← collectAxioms info.name
        let names := String.intercalate "," (deps.toList.map toString)
        let sig ← Elab.Command.liftTermElabM do
          let statement ← PrettyPrinter.ppSignature info.name
          return (statement.fmt.pretty 96).replace "\n" "\\n"
        IO.println s!"T\t{mod}\t{n}\t{r.selectionRange.pos.line}\t{r.range.endPos.line}\t{names}\t{sig}\t{info.name}"
