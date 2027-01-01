import GowdyVolumeUVFlowBase
import GowdyVolumeUVWordDense

/-! # Density from approximations to simple momentum packets -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}

section Tensor
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def attach (f : Weyl.H) : E →L[ℂ] Kin E :=
  LinearMap.mkContinuous
    { toFun := tensor f
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [tensor_ae f (x+y),tensor_ae f x,tensor_ae f y,
          Lp.coeFn_add (tensor f x) (tensor f y)] with p ha hx hy hp
        rw [ha,hp,Pi.add_apply,hx,hy,smul_add]
      map_smul' := by
        intro z x
        change tensor f (z • x) = z • tensor f x
        apply Lp.ext
        filter_upwards [tensor_ae f (z • x),tensor_ae f x,Lp.coeFn_smul z (tensor f x)]
          with p ha hx hp
        rw [ha,hp,Pi.smul_apply,hx,smul_comm] }
    ‖f‖ (fun x => (tensor_norm f x).le)

theorem attach_apply (f : Weyl.H) (v : E) : attach f v = tensor f v := rfl
end Tensor

theorem packet_dense (D : Submodule ℂ State)
    (h : ∀ v : Product.Word ground, (∀ n, ∃ z, v.val n = ray z) →
      ∀ f : Weyl.H, ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
        ∀ N, tensor (g N) (Product.ket v) ∈ D) :
    Dense (D : Set State) := by
  let C := D.topologicalClosure
  have hc : IsClosed (C : Set State) := isClosed_closure
  intro x
  change x ∈ C
  refine ArealFourier.tensor_induction (fun x => x ∈ C) hc
    (fun _ _ hx hy => C.add_mem hx hy) ?_ x
  intro f v
  let T : Radiation →L[ℂ] State := attach f
  change T v ∈ C
  refine ray_word_induction (fun y => T y ∈ C) (hc.preimage T.continuous)
    (by change T 0 ∈ C; rw [map_zero]; exact C.zero_mem) ?_ ?_ ?_ v
  · intro y z hy hz
    rw [map_add]
    exact C.add_mem hy hz
  · intro z y hy
    rw [map_smul]
    exact C.smul_mem z hy
  · intro w hw
    obtain ⟨g,hg,hm⟩ := h w hw f
    exact mem_closure_of_tendsto ((ArealFourier.tensor_continuous
      (Product.ket w)).continuousAt.tendsto.comp hg) (Eventually.of_forall hm)

#print axioms attach
#print axioms attach_apply
#print axioms packet_dense

end ADM.Gowdy.VolumeUV
