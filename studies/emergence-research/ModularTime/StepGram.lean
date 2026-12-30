import ModularTime.BackStationary
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable {I : Type*} [Fintype I]

theorem same_gram (e : Module.Basis I 𝕜 H) (y : I → K)
    (h : ∀ i j, ⟪e i,e j⟫_𝕜 = ⟪y i,y j⟫_𝕜) :
    ∃ W : H →ₗᵢ[𝕜] K, ∀ i, W (e i) = y i := by
  let L := e.constr 𝕜 y
  have he (i) : L (e i) = y i := e.constr_basis 𝕜 y i
  have hi (x v : H) : ⟪L x,L v⟫_𝕜 = ⟪x,v⟫_𝕜 := by
    rw [← e.sum_repr x,← e.sum_repr v]
    simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_right,
      inner_smul_left,he,h]
  exact ⟨L.isometryOfInner hi,he⟩

theorem saturate (e : Module.Basis I 𝕜 H) (W : H →ₗᵢ[𝕜] K) (x : H) (y : K)
    (size : ‖x‖ = ‖y‖)
    (h : ∀ i, ⟪x,e i⟫_𝕜 = ⟪y,W (e i)⟫_𝕜) : W x = y := by
  have eq (z : H) : ⟪x,z⟫_𝕜 = ⟪y,W z⟫_𝕜 := by
    rw [← e.sum_repr z]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,h]
  have r : ⟪W x,y⟫_𝕜 = ⟪x,x⟫_𝕜 := by
    rw [← inner_conj_symm,← eq,inner_conj_symm]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=𝕜)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,W.inner_map_map,r,← eq,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,size]
  simp

end ModularTime.ReturnSteps

