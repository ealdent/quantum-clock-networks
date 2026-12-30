import OrderProjection

/-! # Decomposing finite spectra without a topological completion -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

variable {T : ℝ → Op} {d : ℝ} {P : ℤ → Prop} {p : Wave}

theorem Flow.split (h : Flow T d) (W : Submodule ℂ Wave) (hw : ∀ p ∈ W, T 1 p ∈ W)
    (hp : p ∈ W) (e : Spectrum d P (fun t => forget (T t p)))
    {R' : Wave → Prop} (zero : R' 0) (add : ∀ {v w}, R' v → R' w → R' (v+w))
    (term : ∀ i, P i → ∀ v ∈ W, Eigen T d i v → R' v) : R' p := by
  have k : Projection.Flow T d := ⟨h.unit,h.add,h.nonzero⟩
  exact k.split forget forget_inj W hw hp e zero (fun a b => add a b) term

theorem pre_flow : Flow pre (-1/3) where
  unit := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    exact congrArg p.val (path_zero z)
  add s t := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    exact congrArg p.val (path_add s t z).symm
  nonzero := by norm_num

theorem scalar_flow : Flow rho 1 := ⟨rho_zero,rho_add,one_ne_zero⟩

def stabilizer (T : ℝ → Op) (d : ℝ) (j : ℤ) : Submodule ℂ Wave where
  carrier := Eigen T d j
  zero_mem' := by intro t; rw [map_zero,smul_zero]
  add_mem' := fun a b => Eigen.add a b
  smul_mem' := fun b _ h => Eigen.scale h b

theorem Eigen.comm {i : ℤ} (e : Eigen T d i p) {A : Op} (k : ∀ t, T t * A = A * T t) :
    Eigen T d i (A p) := by
  intro t
  rw [← Module.End.mul_apply,k,Module.End.mul_apply,e t,map_smul]

#print axioms Flow.split
#print axioms pre_flow
#print axioms scalar_flow
#print axioms Eigen.comm
end Order

end ADM.Quantum.Response
