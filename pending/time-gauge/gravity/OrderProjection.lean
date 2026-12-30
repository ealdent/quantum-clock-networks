import OrderGeneric

/-! # Dilation separates grades inside the original wave domain -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

abbrev Values := Q → ℂ
def forget : Wave →ₗ[ℂ] Values := Submodule.subtype _

theorem forget_inj : Function.Injective forget := fun _ _ h => Subtype.ext h

def Eigen (T : ℝ → Op) (d : ℝ) (j : ℤ) (p : Wave) :=
  ∀ t, T t p = character d j t • p

variable {T : ℝ → Op} {d : ℝ} {i j : ℤ} {p q : Wave}

theorem Eigen.scale (h : Eigen T d i p) (b : ℂ) : Eigen T d i (b • p) := by
  intro t
  rw [map_smul,h t,smul_comm]

theorem Eigen.add (h : Eigen T d i p) (k : Eigen T d i q) : Eigen T d i (p+q) := by
  intro t
  rw [map_add,h t,k t,smul_add]

structure Flow (T : ℝ → Op) (d : ℝ) : Prop where
  unit : T 0 = 1
  add : ∀ s t, T (s+t) = T s * T t
  nonzero : d ≠ 0

variable (h : Flow T d) (W : Submodule ℂ Wave) (hw : ∀ p ∈ W, T 1 p ∈ W)

include h hw in
theorem Flow.extract (s : Finset ℤ) (hi : i ∈ s) (a : ℤ → Values)
    (hp : p ∈ W) (e : ∀ t, forget (T t p) = ∑ j ∈ s, character d j t • a j) :
    ∃ q ∈ W, Eigen T d i q ∧ forget q = a i := by
  have k : Projection.Flow T d := ⟨h.unit,h.add,h.nonzero⟩
  exact k.extract forget forget_inj W hw s hi a hp e

#print axioms Flow.extract
end Order

end ADM.Quantum.Response
