import GowdyVolumeSequenceBase
import GowdyVolumeChannelLaw
import GowdyVolumePhaseBase
import GowdyVolumeSubtractRelative

/-! # Phase tracking for signed reciprocal corrections

The coefficient may have either sign. Its quotient by the square
of the carrier is the only quantity required to have a finite limit.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRunTrack
open Filter Set History VolumeProp VolumeChannel VolumeFlow MeasureTheory
open ArealFourier (fourier)
open ArealWindow (law event)
open Weyl (phase)
open VolumeSubtract (scalar run)
open VolumeSequence (encode above window)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem reciprocal {s q : ℕ → ℝ} {r : ℝ} (hs : Tendsto s atTop atTop)
    (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r)) (p : ℝ) :
    Tendsto (fun n => q n / (s n+p) - (p*(-r) + q n / s n)) atTop (𝓝 0) := by
  have hp := tendsto_atTop_add_const_right _ p hs
  have h := (hq.mul ((tendsto_const_nhds (x:=p^2)).div_atTop hp)).add
    ((tendsto_const_nhds (x:=r)).sub hq |>.const_mul p)
  rw [sub_self,mul_zero,mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hp.eventually (eventually_gt_atTop 0)] with n hn hn'
  field_simp
  ring

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s q : ℕ → ℝ} {r : ℝ}

theorem scalar_tracks (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hq : Tendsto (fun n => q n / (s n)^2) atTop (𝓝 r)) :
    Tracks (fun n => scalar (E n)) v s (fun n => -q n) (fun _ => -r) := by
  intro p
  have h := (reciprocal hs hq p).abs
  rw [abs_zero] at h
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro n
  rw [VolumeSubtract.scalar_fibre,VolumeSubtract.scalar_fibre,neg_neg,smul_smul,
    ← Weyl.phase_add,← sub_smul,norm_smul,hv,mul_one]
  exact VolumePhase.phase_lipschitz _ _

#print axioms reciprocal
#print axioms scalar_tracks
end ADM.Gowdy.VolumeRunTrack
