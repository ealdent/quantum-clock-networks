import Lean
open Lean

/- Replay every logical declaration over external imports only. Lean 4.24's
   Environment.replay deliberately omits partial and unsafe code. Count generated executable
   recursors separately and require the safe parent definition to replay. -/
set_option maxHeartbeats 0 in
run_cmd do
  let full ← importModules #[{ module := `Frontiers }] {}
  let mut outside : Array Import := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut generated := #[]
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if !(`Frontiers).isPrefixOf mod then continue
    for imp in data.imports do
      unless (`Frontiers).isPrefixOf imp.module do outside := outside.push imp
    let mut count := 0
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      if c.isPartial || c.isUnsafe then
        unless c.name.getString! == "_unsafe_rec" do throwError "unsafe constant {c.name}"
        generated := generated.push c.name
      else
        if let some previous := project[c.name]? then
          -- Sibling modules in the clock study can independently generate
          -- the same equation lemma. Demand identical theorem declarations
          -- and submit every repeated proof again under a fresh replay name.
          let (.thmInfo a, .thmInfo b) := (previous, c) | throwError "duplicate {c.name}"
          unless (`Formal).isPrefixOf mod && c.name.getString! == "eq_1" &&
              a == b && b.all == [c.name] do throwError "duplicate {c.name}"
          let fresh := `_clockReplay ++ mod ++ c.name
          if project.contains fresh then throwError "replay name collision {fresh}"
          project := project.insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
          IO.println s!"E\t{mod}\t{c.name}"
        else
          project := project.insert c.name c
        count := count + 1
    IO.println s!"R\t{mod}\t{count}"
  let base ← importModules outside {}
  for (n, _) in project do
    if base.contains n then throwError "external collision {n}"
  let checked ← base.replay project
  for (n, _) in project do
    unless checked.contains n do throwError "unreplayed declaration {n}"
  for n in generated do
    unless project.contains n.getPrefix do throwError "missing safe parent of {n}"
    IO.println s!"G\t{n}"
