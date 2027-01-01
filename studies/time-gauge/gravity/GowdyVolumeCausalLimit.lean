import GowdyVolumeCausal
import GowdyVolumeSequence

/-! # High carrier pulses in any fixed model approach maximum area speed -/
noncomputable section
namespace ADM.Gowdy.VolumeCausal
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {a b c d : ℝ}
open VolumeSequence VolumeChannel
open ArealFourier (tensor)
variable (A : Model E)

theorem high_carrier (v : E) (b p : ℝ) :
    Tendsto (fun n : ℕ => evolution A ((n:ℝ)+p)⁻¹ 0 b v) atTop (𝓝 (evolution A 0 0 b v)) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+p)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ p (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hc : Continuous (fun r : ℝ => evolution A r 0 b v) :=
    ((evolution_joint A).comp (continuous_id.prodMk (continuous_const (y := (0,b))))).clm_apply
      continuous_const
  have hz := (hc.tendsto 0).comp ht
  exact hz

theorem fixed_tracks (v : E) (b : ℝ) :
    @Tracks (fun _ => E) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => A) (fun _ => v) (fun n => (n:ℝ)) (fun _ => b) (fun _ => 0) := by
  intro p
  have ht := ((high_carrier A v b p).sub (high_carrier A v b 0)).norm
  simp only [add_zero,sub_self,norm_zero] at ht
  simp only [mul_zero,Weyl.phase_zero,one_smul]
  exact ht

theorem fixed_matches {v : E} (hv : ‖v‖ = 1) :
    @Matches (fun _ => E) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => A) (fun _ => v) (fun n => (n:ℝ)) (0 : ℝ → ℝ) :=
  matches_of_tracking (fixed_tracks A v) (fun _ => hv)

#print axioms high_carrier
#print axioms fixed_tracks
#print axioms fixed_matches

end ADM.Gowdy.VolumeCausal
