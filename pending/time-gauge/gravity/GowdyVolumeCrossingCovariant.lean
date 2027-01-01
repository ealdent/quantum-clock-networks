import GowdyVolumeCrossingEffects

/-! # Translate the volume dial for every Borel event of log area -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

open ArealFree (W W_ae W_mul W_shift W_joint)

theorem commute (a b r : ℝ) (x : Kin E) :
    (history A).U a b (W 0 r x) = W 0 r ((history A).U a b x) := by
  change total A a b _ = W 0 r (total A a b x)
  apply Lp.ext
  filter_upwards [total_ae A a b (W 0 r x),total_ae A a b x,W_ae 0 r x,
    W_ae 0 r (total A a b x)] with k h₁ h₂ h₃ h₄
  simp only [h₁,h₄,zero_div,sub_zero,h₂,h₃,map_smul]
  exact smul_comm _ _ _

theorem passed_move (c b r : ℝ) (x : Kin E) :
    W 0 r (passed A c b x) = passed A (c+r) b (W 0 r x) := by
  apply ((history A).U 0 b).injective
  rw [commute,transport_Q,transport_Q,commute,VolumeCompress.Q_modulate]

theorem move (c r : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin E) :
    W 0 r ((crossing A c).event hS x) = (crossing A (c+r)).event hS (W 0 r x) :=
  (crossing A c).intertwine (crossing A (c+r)) (W 0 r).toLinearIsometry.toContinuousLinearMap
    (fun b x => passed_move A c b r x) hS x

theorem law_move (c r : ℝ) (x : Kin E) :
    (crossing A (c+r)).μ (W 0 r x) = (crossing A c).μ x := by
  ext S hS
  rw [VolumeSpectral.Family.event_law _ hS,VolumeSpectral.Family.event_law _ hS,
    ← move,LinearIsometryEquiv.norm_map]

#print axioms commute
#print axioms passed_move
#print axioms move
#print axioms law_move

end ADM.Gowdy.VolumeCrossing
