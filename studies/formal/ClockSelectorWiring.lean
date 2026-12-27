import Formal.ClockSelectorPairs

/-!
Reindex the complete free energy operator, not just its value
on one vector. The new selector in bank coordinates can then
be compared with precisely the generator used by both clocks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

open scoped ComplexConjugate

omit [Fintype X] in
theorem wire_update (x : Paired m X) (i : Fin m) (z : X) :
    unpair m X (Function.update x i (z,(x i).2)) =
      (Function.update (unpair m X x).1 i z,(unpair m X x).2) ∧
    unpair m X (Function.update x i ((x i).1,z)) =
      ((unpair m X x).1,Function.update (unpair m X x).2 i z) := by
  have a (w : Paired m X) : (unpair m X w).1 = fun j => (w j).1 := rfl
  have b (w : Paired m X) : (unpair m X w).2 = fun j => (w j).2 := rfl
  constructor <;> apply Prod.ext <;> funext j
  all_goals
    change Fin m at j
    simp only [a,b,Function.update_apply]
    split
    · subst j; rfl
    rfl

variable (u v : Sides m X → ℂ)
theorem wire_dot : dot (wire m X u) (wire m X v) = dot u v :=
  Equiv.sum_comp (unpair m X) (fun x => conj (u x) * v x)

variable (G : Operator X)
def freeEnergy (G : Operator X) (m : ℕ) := independentOp (copies G (Slots (m+1)))

omit [Fintype X] in
theorem rewire :
    copies (independentOp G) (Fin m) (wire m X u) = wire m X (freeEnergy G m u) := by
  funext x
  let z := unpair m X x
  change copies (independentOp G) (Fin m) (u ∘ unpair m X) x =
    copies G (Fin m) (fun p => u (p,z.2)) z.1 + copies G (Fin m) (fun q => u (z.1,q)) z.2
  rw [copies_apply,copies_apply,copies_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [independentOp,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
    (wire_update x i _).1,(wire_update x i _).2]
  rfl

variable {G} {δ : ℝ} (P : Pair G δ)

def parent (m : ℕ) : Operator (Sides m X) :=
  (wire m X).symm.toLinearMap.comp ((selector (cell P) m).comp (wire m X).toLinearMap)

theorem parent_wire : wire m X (parent P m u) = selector (cell P) m (wire m X u) :=
  (wire m X).apply_symm_apply _

theorem parent_sym (m : ℕ) : SymmetricOp (parent P m) := by
  intro a b
  rw [← wire_dot a,← wire_dot (parent P m a),parent_wire,parent_wire,selector_sym]

theorem parent_conserves (s : SymmetricOp G) (m : ℕ) :
    Commute (parent P m) (freeEnergy G m) := by
  apply LinearMap.ext
  intro w
  apply (wire m X).injective
  change wire m X (parent P m (freeEnergy G m w)) = wire m X (freeEnergy G m (parent P m w))
  rw [parent_wire,← rewire,← rewire,parent_wire]
  exact DFunLike.congr_fun (conserved (cell P) _ (pair_sym G s) _ (cell_energy P) m).eq _

end ClockNetwork.Selection
