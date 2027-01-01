import Lean
import SignalInfo

/-!
Inspect all project constants, including definitions, instances and helpers.
Report source locations, signatures and proof references for the verifier.
-/
open Lean

-- Proof irrelevance makes rfl possible when the full statements, including
-- all hypotheses, are definitionally equal.
example : @SignalRead.Extension.goldenRigidity = @SignalRead.Extension.rigidity := rfl

-- Wide 1 × 4 factor, two singular diagonal blocks of trace 1/2.
-- The former positive-definite input condition would exclude this density.
section
open SignalInfo SignalRead SignalRead.GMT Matrix
open scoped ComplexOrder MatrixOrder

example :
    let A : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ := Matrix.of fun _ _ => 1 / 2
    let X := Aᴴ * A
    ¬ X.PosDef ∧ (∀ i, ¬ (blk X i i).PosDef) ∧
    ∃ (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) (R : Ensemble 2 (Fin 1)) (Q : Ensemble 2 (Fin 2)),
      (∀ i, p i = 1 / 2) ∧ R.mix p = A * Aᴴ ∧
      R.chi hp = vNEntropy (posSemidef_conjTranspose_mul_self A).isHermitian -
        ∑ i, p i * vNEntropy (Q.ps i).isHermitian ∧
      ∀ i j, nuclear (blk X i j) = Real.sqrt (p i * p j) * fidelities R i j := by
  intro A X
  have entry (x y : Fin 2 × Fin 2) : X x y = 1 / 4 := by
    norm_num [X,A,Matrix.mul_apply,Fin.sum_univ_one]
  have tr : X.trace = 1 := by
    norm_num [Matrix.trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two,entry]
  have mass (i : Fin 2) : (blk X i i).trace.re = 1 / 2 := by
    norm_num [blk,Matrix.trace,diag_apply,Fin.sum_univ_two,entry]
  have singular (i : Fin 2) : ¬ (blk X i i).PosDef := by
    intro h
    apply h.det_pos.ne'
    apply Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide)
    funext b
    simp only [blk,of_apply,entry]
  obtain ⟨p,hp,R,Q,_,d,_,_,mix,chi,cross⟩ := representFactor
    (posSemidef_conjTranspose_mul_self A) tr (fun i => by rw [mass]; norm_num) A rfl
  exact ⟨fun h => singular 0 (blockDef h 0),singular,p,hp,R,Q,
    fun i => (d i).symm.trans (mass i),mix,chi,cross⟩
end

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`SignalInfo).isPrefixOf mod then continue
    for c in data.constants do
      if let .axiomInfo info := c then throwError "local axiom {info.name}"
      localNames := localNames.insert c.name
    IO.println s!"M\t{mod}\t{data.constants.size}"
  -- Share the visited set across modules for the complete axiom check.
  let (_, state) := ((localNames.toList.forM CollectAxioms.collect).run env).run {}
  for dep in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected axiom {dep}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`SignalInfo).isPrefixOf mod then continue
    for c in data.constants do
      let uses := c.getUsedConstantsAsSet.toList.filter localNames.contains
      if !uses.isEmpty then
        IO.println s!"R\t{c.name}\t{String.intercalate "\t" (uses.map Name.toString)}"
      if let .thmInfo info := c then
        let n := privateToUserName info.name
        if n.isInternalDetail then continue
        let some r ← findDeclarationRanges? info.name | continue
        let deps ← collectAxioms info.name
        let names := String.intercalate "," (deps.toList.map toString)
        let sig ← Elab.Command.liftTermElabM do
          let statement ← PrettyPrinter.ppSignature info.name
          return (statement.fmt.pretty 96).replace "\n" "\\n"
        IO.println s!"T\t{mod}\t{n}\t{r.selectionRange.pos.line}\t{r.range.endPos.line}\t{names}\t{sig}\t{info.name}"

-- Appendix B has the same hypotheses and conclusions, including null blocks
-- and priors with zero entries. Lean checks definitional equality of the types.
example : @SignalRead.Sharp.directInformation = @SignalRead.Sharp.informationBound := rfl
example : @SignalRead.Sharp.directDephasing = @SignalRead.Sharp.dephasingBound := rfl

-- The independent reductions recover the same unrestricted, exact-level
-- statements. The weighted specialization discharges the trace hypothesis.
example : @SignalRead.Sharp.varianceInformation = @SignalRead.Sharp.informationBound := rfl
example : @SignalRead.Sharp.varianceDephasing = @SignalRead.Sharp.dephasingBound := rfl
example : @SignalRead.Sharp.weightedViaSeparation = @SignalRead.Sharp.weightedVariational := rfl
