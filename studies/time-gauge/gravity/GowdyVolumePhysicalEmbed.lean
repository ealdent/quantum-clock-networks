import GowdyVolumeGraph
import GowdyVolumeRotor
import GowdyVolumeCrossing

/-! # Cyclic reduction commutes with propagation and Borel crossing measurements -/
noncomputable section
namespace ADM.Gowdy.VolumePhysical
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeGraph VolumeRotor
open ArealFourier (tensor fourier tensor_induction tensor_ae fourier_tensor)
open VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem embed_history (a b : ℝ) (x : Kin (fixed A)) :
    embed A ((history (physical A)).U a b x) =
      (history (model A)).U a b (embed A x) := by
  change embed A (total (physical A) a b x) = total (model A) a b (embed A x)
  apply Lp.ext
  filter_upwards [embed_ae A (total (physical A) a b x),total_ae (physical A) a b x,
    total_ae (model A) a b (embed A x),embed_ae A x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,Submodule.coe_smul_of_tower,physical_U]

theorem embed_tensor (f : Weyl.H) (v : fixed A) :
    embed A (tensor f v) = tensor f (v:E) := by
  apply Lp.ext
  filter_upwards [embed_ae A (tensor f v),tensor_ae f v,tensor_ae f (v:E)]
    with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

theorem embed_fourier (x : Kin (fixed A)) :
    embed A (fourier x) = fourier (embed A x) := by
  refine tensor_induction (fun y => embed A (fourier y) = fourier (embed A y))
    (isClosed_eq ((embed A).continuous.comp fourier.continuous)
      (fourier.continuous.comp (embed A).continuous)) ?_ ?_ x
  · intro y z hy hz
    rw [map_add,map_add,map_add,map_add,hy,hz]
  · intro f v
    rw [fourier_tensor,embed_tensor,embed_tensor,fourier_tensor]

theorem embed_slice (b : ℝ) (x : Kin (fixed A)) :
    embed A (slice (physical A) b x) = slice (model A) b (embed A x) := by
  rw [slice_apply,slice_apply,embed_fourier,embed_history]

theorem embed_event {S : Set ℝ} (hS : MeasurableSet S) (x : Kin (fixed A)) :
    embed A (ArealWindow.event hS x) = ArealWindow.event hS (embed A x) := by
  apply Lp.ext
  filter_upwards [embed_ae A (ArealWindow.event hS x),ArealWindow.event_ae hS x,
    ArealWindow.event_ae hS (embed A x),embed_ae A x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  by_cases h : k ∈ S
  · rw [indicator_of_mem h,indicator_of_mem h,h₄]
  rw [indicator_of_notMem h,indicator_of_notMem h]
  rfl

theorem embed_passed (c b : ℝ) (x : Kin (fixed A)) :
    embed A (passed (physical A) c b x) = passed (model A) c b (embed A x) := by
  apply (slice (model A) b).injective
  rw [← embed_slice,slice_passed,slice_passed,← embed_slice]
  exact embed_event A _ _

theorem embed_crossing (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin (fixed A)) :
    embed A ((crossing (physical A) c).event hS x) =
      (crossing (model A) c).event hS (embed A x) :=
  (crossing (physical A) c).intertwine (crossing (model A) c)
    (embed A).toContinuousLinearMap (embed_passed A c) hS x

theorem law (c : ℝ) (x : Kin (fixed A)) :
    (crossing (physical A) c).μ x = (crossing (model A) c).μ (embed A x) := by
  ext S hS
  rw [VolumeSpectral.Family.event_law _ hS,VolumeSpectral.Family.event_law _ hS,
    ← embed_crossing,LinearIsometry.norm_map]

#print axioms embed_history
#print axioms embed_tensor
#print axioms embed_fourier
#print axioms embed_slice
#print axioms embed_event
#print axioms embed_passed
#print axioms embed_crossing
#print axioms law

end ADM.Gowdy.VolumePhysical
