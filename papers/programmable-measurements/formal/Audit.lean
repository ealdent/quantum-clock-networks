import Lean
import ProgMeas

/-!
Inspect the transitive axioms of every local declaration in `ProgMeas` and its
submodules, including definitions, instances and generated helpers. The compact
lines for named theorems are for the standalone verifier and the theorem-to-paper index.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`ProgMeas).isPrefixOf mod then continue
    let (_, state) := ((data.constNames.forM CollectAxioms.collect).run env).run {}
    for dep in state.axioms do
      unless permitted.contains dep do
        throwError "unexpected axiom {dep} in {mod}"
    IO.println s!"M\t{mod}\t{data.constants.size}"
    for c in data.constants do
      if let .axiomInfo info := c then
        throwError "local axiom {info.name}"
      if let .thmInfo info := c then
        let n := privateToUserName info.name
        if n.isInternalDetail then continue
        let some r ← findDeclarationRanges? info.name | continue
        let deps ← collectAxioms info.name
        let names := String.intercalate "," (deps.toList.map toString)
        let sig ← Elab.Command.liftTermElabM do
          let statement ← PrettyPrinter.ppSignature info.name
          return (statement.fmt.pretty 96).replace "\n" "\\n"
        IO.println s!"T\t{mod}\t{n}\t{r.selectionRange.pos.line}\t{r.range.endPos.line}\t{names}\t{sig}"
