import GowdyVolumeCutTrackUniform
import GowdyVolumeSequencePredict

/-! # Strong histories for scalar-subtracted models

The hypotheses involve the uncut tracking errors and the scalar actions only.
Every finite sequence of sharp tests can then use the corrected displacement. -/
noncomputable section
namespace ADM.Gowdy.VolumeCutTrack
open Filter Set VolumeProp VolumeChannel VolumeSubtract
open Weyl (phase)
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
open VolumeSequence

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ}
  (D : ∀ n, Cut (A n))
  {d f : ℝ → ℝ}

/-- All fixed finite histories follow already from pointwise convergence. -/
theorem matches_of_pointwise
    (ht : ∀ b, Tracks A v s (fun _ => b) (fun _ => d b))
    (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hu : ∀ b, Tendsto (fun n => (D n).action 0 b / (s n)^2) atTop (𝓝 (f b))) :
    Matches (fun n => (D n).model) v s (d - f) :=
  matches_of_tracking (fun b => (at_time_iff D hv hs (hu b)).mpr (ht b)) hv

/-- Transfer arbitrary strong histories through locally uniform scalar cuts. -/
theorem matches_of_local (ht : ∀ I, IsCompact I → TracksOn A v s d I)
    (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hu : TendstoLocallyUniformly (fun n b => (D n).action 0 b / (s n)^2) f atTop) :
    Matches (fun n => (D n).model) v s (d - f) :=
  matches_of_compact (fun I hi => tracksOn D (ht I hi) hv hs hu hi) hv

#print axioms matches_of_pointwise
#print axioms matches_of_local

end ADM.Gowdy.VolumeCutTrack
