import TorusAntiWickPhysical
import TorusAntiWickProjection
import TorusBoundaryCoordinates

/-! # Finite occupations are dense in the physical charge sector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open AntiWick (project project_coeff project_apply basis)
open AntiWick.Infinite (AllOcc AllMode neutral mem_neutral)

def particles : Submodule ℂ ↥neutral where
  carrier := {x | ∃ F : Finset AllOcc, ∀ μ, μ ∉ F → x.val μ = 0}
  zero_mem' := ⟨∅,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F ∪ G,?_⟩
    intro μ hμ
    change x.val μ + y.val μ = 0
    rw [hF μ (fun h => hμ (Finset.mem_union_left _ h)),
      hG μ (fun h => hμ (Finset.mem_union_right _ h)),add_zero]
  smul_mem' := by
    rintro c x ⟨F,hF⟩
    refine ⟨F,?_⟩
    intro μ hμ
    change c • x.val μ = 0
    rw [hF μ hμ,smul_zero]

theorem particles_dense : Dense (particles : Set ↥neutral) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have ht : Tendsto (fun F => AntiWick.project F x.val) atTop (𝓝 x.val) := by
    simp only [AntiWick.project_apply]
    exact (basis AllMode).hasSum_repr x.val
  obtain ⟨F,hF⟩ := (ht.eventually (Metric.ball_mem_nhds x.val he)).exists
  have hm : AntiWick.project F x.val ∈ neutral := by
    intro μ hμ
    rw [AntiWick.project_coeff,(mem_neutral x.val).mp x.property μ hμ,ite_self]
  refine ⟨⟨AntiWick.project F x.val,hm⟩,⟨F,?_⟩,?_⟩
  · intro μ hμ
    exact (AntiWick.project_coeff F x.val μ).trans (if_neg hμ)
  · change dist x.val (AntiWick.project F x.val) < ε
    rw [dist_comm]
    exact hF

#print axioms particles_dense

end ADM.Quantum.TorusAtlas.Clip.Boundary
