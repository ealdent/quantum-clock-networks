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
  let mut simpOwners : Std.HashMap Name Name := {}
  let mut generated := #[]
  let mut normalized : NameSet := {}
  let mut renamed : NameSet := {}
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
        -- Lean 4.24 indexes private names without the exporting module when
        -- replaying in one environment. Two modules can each independently
        -- generate the same private matcher helpers. Keep both bodies and
        -- types unchanged. Only an unreferenced, non-mutual helper can be
        -- given a distinct name without changing any reference (checked below).
        let user := privateToUserName c.name
        if user != c.name && normalized.contains user && !project.contains c.name then
          let fresh := `_clockReplay ++ mod ++ c.name
          if project.contains fresh then throwError "replay name collision {fresh}"
          unless c.name.getString! ∈ ["eq_1", "eq_2", "splitter"] do
            throwError "unexpected private name collision {c.name}"
          let tagged ← match c with
            | .thmInfo a => do
              unless a.all == [c.name] do throwError "mutual theorem {c.name}"
              pure (ConstantInfo.thmInfo { a with name := fresh, all := [fresh] })
            | .defnInfo a => do
              unless a.all == [c.name] do throwError "mutual definition {c.name}"
              pure (ConstantInfo.defnInfo { a with name := fresh, all := [fresh] })
            | _ => throwError "unexpected private helper {c.name}"
          project := project.insert fresh tagged
          renamed := renamed.insert c.name
          IO.println s!"P\t{mod}\t{c.name}"
        else if let some previous := project[c.name]? then
          -- Sibling modules can independently generate the same equation
          -- or simp congruence lemma. Require identical theorem declarations,
          -- including the proof, and replay every copy under a fresh name.
          let (.thmInfo a, .thmInfo b) := (previous, c) | throwError "duplicate {c.name}"
          unless (`Frontiers).isPrefixOf mod && c.name.getString! ∈ ["eq_1", "congr_simp"] &&
              a == b && b.all == [c.name] do throwError "duplicate {c.name}"
          let fresh := `_clockReplay ++ mod ++ c.name
          if project.contains fresh then throwError "replay name collision {fresh}"
          project := project.insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
          IO.println s!"E\t{mod}\t{c.name}"
        else
          project := project.insert c.name c
          if c.name.getString! == "congr_simp" then simpOwners := simpOwners.insert c.name mod
        normalized := normalized.insert user
        count := count + 1
    IO.println s!"R\t{mod}\t{count}"
  let base ← importModules outside {}
  -- An unrelated Mathlib import may already supply a generated congruence
  -- theorem. Require identical declarations, including proof bodies. Keep
  -- references to that exact theorem and replay the local copy as well.
  for (n, owner) in simpOwners do
    if let some old := base.find? n then
      let some (.thmInfo a) := project[n]? | throwError "expected theorem {n}"
      let .thmInfo b := old | throwError "external collision {n}"
      unless a == b && a.all == [n] do throwError "external collision {n}"
      let fresh := `_clockReplay ++ owner ++ n
      if project.contains fresh then throwError "replay name collision {fresh}"
      project := (project.erase n).insert fresh (.thmInfo { a with name := fresh, all := [fresh] })
      IO.println s!"C\t{owner}\t{n}"
  for (n, _) in project do
    if base.contains n then throwError "external collision {n}"
  if !renamed.isEmpty then
    for (_, c) in project do
      for dep in c.getUsedConstantsAsSet.toList do
        if renamed.contains dep then throwError "cannot rename {dep}, used by {c.name}"
  let checked ← base.replay project
  for (n, _) in project do
    unless checked.contains n do throwError "unreplayed declaration {n}"
  for n in generated do
    unless project.contains n.getPrefix do throwError "missing safe parent of {n}"
    IO.println s!"G\t{n}"
