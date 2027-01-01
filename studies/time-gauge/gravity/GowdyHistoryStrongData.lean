import GowdyHistoryGenerator

/-! # Regular paths for a prescribed family of instantaneous graphs -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def strongPaths (G : ℝ → Submodule ℂ (E × E)) : Submodule ℂ (ℝ → E) where
  carrier := {x | Differentiable ℝ x ∧ ∀ b, (x b,Complex.I • deriv x b) ∈ G b}
  zero_mem' := by
    refine ⟨differentiable_const _,fun b => ?_⟩
    change (0,Complex.I • deriv (fun _ : ℝ => (0:E)) b) ∈ G b
    rw [deriv_const,smul_zero]
    exact (G b).zero_mem
  add_mem' := by
    intro x y hx hy
    refine ⟨hx.1.add hy.1,fun b => ?_⟩
    rw [Pi.add_apply,((hx.1 b).hasDerivAt.add (hy.1 b).hasDerivAt).deriv,smul_add]
    exact (G b).add_mem (hx.2 b) (hy.2 b)
  smul_mem' := by
    intro z x hx
    refine ⟨hx.1.const_smul z,fun b => ?_⟩
    rw [Pi.smul_apply,((hx.1 b).hasDerivAt.const_smul z).deriv,smul_comm Complex.I]
    exact (G b).smul_mem z (hx.2 b)

def solutionMap (D : Dynamics E) (a : ℝ) : E →ₗ[ℂ] ℝ → E where
  toFun x b := D.U a b x
  map_add' x y := funext fun t => map_add (D.U a t) x y
  map_smul' z x := funext fun t => map_smul (D.U a t) z x

def strongData (D : Dynamics E) (G : ℝ → Submodule ℂ (E × E)) (a : ℝ) : Submodule ℂ E :=
  (strongPaths G).comap (D.solutionMap a)

#print axioms strongPaths
#print axioms solutionMap
#print axioms strongData

end ADM.Gowdy.History.Dynamics
