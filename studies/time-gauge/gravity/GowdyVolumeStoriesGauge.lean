import GowdyVolumeEntangled
import GowdyVolumeBandTest
import GowdyVolumeBranch
import GowdyVolumeMaxTrack

/-! # Scalar cuts preserve all clock and radiation distances to product vectors -/
noncomputable section
namespace ADM.Gowdy.VolumeStories
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumeChannel VolumeEntangled
open ArealFourier (tensor tensor_norm fourier)
open VolumeRotor (separation le_separation separation_le lattice)
open VolumeSequence (Matches)
open VolumeStrong (Budget Concentrates)
open VolumeFloor (primitive)
open VolumePhase (μ)
open VolumeGraph (Refines)
open scoped InnerProductSpace ENNReal

section Gauge
open VolumeSubtract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem scalar_le (r : ℝ) (x : Kin E) :
    separation (run r x) ≤ separation x := by
  apply le_separation
  rintro y ⟨f,v,rfl⟩
  have hp : VolumeRotor.Product (run r (tensor f v)) :=
    ⟨run r f,v,(VolumeBandTest.tensor_run _ _ _).symm⟩
  have h := separation_le (run r x) hp
  rwa [← map_sub,LinearIsometryEquiv.norm_map] at h

theorem scalar (r : ℝ) (x : Kin E) :
    separation (run r x) = separation x := by
  refine le_antisymm (scalar_le r x) ?_
  have h := scalar_le (-r) (run r x)
  rwa [run_cancel] at h

/-- Exact at finite cutoff. Neither the cut size nor the state is restricted. -/
theorem cut {A : Model E} (D : Cut A) (b : ℝ) (x : Kin E) :
    separation (VolumeFlow.slice D.model b x) = separation (VolumeFlow.slice A b x) := by
  rw [VolumeFlow.slice_apply,VolumeFlow.slice_apply,fourier_separation,fourier_separation,
    D.history_eq,scalar]

end Gauge

theorem disjoint {d e r : ℝ} (h : |r|/2 < |d-e|) :
    ⟪Weyl.W 0 d (packet r 0), Weyl.W 0 e (packet r 0)⟫_ℂ = 0 := by
  rw [← Weyl.fourier.inner_map_map, Weyl.fourier_W, Weyl.fourier_W, neg_zero]
  unfold packet
  dsimp only
  rw [sub_zero,LinearIsometryEquiv.apply_symm_apply,map_smul,map_smul,inner_smul_left,
    inner_smul_right,box_orthogonal h,mul_zero,mul_zero]

#print axioms scalar_le
#print axioms scalar
#print axioms cut
#print axioms disjoint

end ADM.Gowdy.VolumeStories
