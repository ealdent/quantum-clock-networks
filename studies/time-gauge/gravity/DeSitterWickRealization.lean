import DeSitterWickVertex
import DeSitterWickOperator

/-! # The actual finite-cutoff spatial cubic on the whole physical core -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open Triad (Side)
variable (e : Catalog) (c t : ℝ)

def instantaneous : Coeffs e := fun g => instant c t g.val

variable (g : Triad)

def positions (a b d : Side) : ↥(core e c t) →ₗ[ℂ] Space :=
  (Finsupp.linearCombination ℂ (fun w : Balanced e => triple e c t g a b d w.val)).comp
    (prepared_orthonormal e c t).linearIndependent.repr

theorem positions_test (a b d : Side) (w : Balanced e) :
    positions e c t g a b d (test e c t w) = triple e c t g a b d w.val := by
  have h := congrArg (Finsupp.linearCombination ℂ
    (fun v : Balanced e => triple e c t g a b d v.val))
    ((prepared_orthonormal e c t).linearIndependent.repr_eq_single w (test e c t w) rfl)
  rw [Finsupp.linearCombination_single,one_smul] at h
  exact h

theorem realized (a b d : Side) (x : core e c t) :
    chain e c t g a b d x.val.val (positions e c t g a b d x) := by
  refine core_induction e c t (P := fun x =>
    chain e c t g a b d x.val.val (positions e c t g a b d x)) x ?_ ?_ ?_ ?_
  · intro w
    rw [positions_test]
    exact triple_graph e c t g a b d w.val
  · simp only [map_zero]
    exact ⟨0,0,Submodule.zero_mem _,Submodule.zero_mem _,Submodule.zero_mem _⟩
  · rintro u v ⟨a₁,b₁,ha,hb,hd⟩ ⟨a₂,b₂,ha',hb',hd'⟩
    rw [map_add]
    exact ⟨a₁+a₂,b₁+b₂,Submodule.add_mem _ ha ha',Submodule.add_mem _ hb hb',
      Submodule.add_mem _ hd hd'⟩
  · rintro z u ⟨a₁,b₁,ha,hb,hd⟩
    rw [map_smul]
    exact ⟨z • a₁,z • b₁,Submodule.smul_mem _ z ha,Submodule.smul_mem _ z hb,
      Submodule.smul_mem _ z hd⟩

def einstein : ↥(core e c t) →ₗ[ℂ] Space :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
    (HJ.TensorCubic.coefficient g i j l : ℂ) •
      positions e c t g (HJ.TensorCubic.side i) (HJ.TensorCubic.side j) (HJ.TensorCubic.side l)

theorem einstein_eq (x : core e c t) :
    einstein e c t g x = vertex g (fun a b d => positions e c t g a b d x) := by
  simp only [einstein,LinearMap.sum_apply,LinearMap.smul_apply,vertex]

theorem local_instantaneous (h : Ordered e) (x : core e c t) :
    (localOp e c t (instantaneous e c t) h x).val = einstein e c t h.val x := by
  refine core_induction e c t (P := fun x =>
    (localOp e c t (instantaneous e c t) h x).val = einstein e c t h.val x) x ?_ ?_ ?_ ?_
  · intro w
    rw [local_test,einstein_eq]
    simp only [positions_test,vertex_on_basis]
    rfl
  · simp
  · intro u v hu hv
    rw [map_add,map_add,Submodule.coe_add,hu,hv]
  · intro z u hu
    rw [map_smul,map_smul,Submodule.coe_smul_of_tower,hu]

theorem cutoff_instantaneous (s : Finset Site) (x : core e c t) :
    (truncate e c t (instantaneous e c t) s x).val =
      ∑ h ∈ cutoff e s, einstein e c t h.val x := by
  simp only [truncate,LinearMap.sum_apply,Submodule.coe_sum,local_instantaneous]

#print axioms realized
#print axioms local_instantaneous
#print axioms cutoff_instantaneous
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
