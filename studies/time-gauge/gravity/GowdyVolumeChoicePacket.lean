import GowdyVolumeDetectLaw
import GowdyVolumeTight
import GowdyVolumeCrossingOrientation

/-! # The relative reciprocal action applies to the evolved input of either subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeChoice
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeTight VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)} {a b : ℝ}
  (d e : ∀ i, Cut (A i))

theorem preserved_scale (A : ∀ i, Model (E i)) (b : ℝ) :
    ScaleTight u (fun i => (history (A i)).U 0 b (X i)) ↔ ScaleTight u X := by
  simp only [ScaleTight,cut,← preserve_event,← map_sub,LinearIsometryEquiv.norm_map]

def actionDiff (d e : ∀ i, Cut (A i)) (b : ℝ) (i : ι) :=
  (d i).action 0 b - (e i).action 0 b

def packet (d : ∀ i, Cut (A i)) (b : ℝ) (X : ∀ i, Kin (E i)) (i : ι) :=
  (history (d i).model).U 0 b (X i)

theorem packet_norm (i : ι) : ‖packet d b X i‖ = ‖X i‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem change_packet (b : ℝ) (X : ∀ i, Kin (E i)) (i : ι) :
    packet e b X i = run (actionDiff d e b i) (packet d b X i) :=
  congrFun (relative d e b X) i

theorem relative_mass (b c : ℝ) (X : ∀ i, Kin (E i)) (i : ι) :
    below (e i).model (X i) b c = mass c (run (actionDiff d e b i) (packet d b X i)) := by
  rw [← change_packet]
  rfl

#print axioms preserved_scale
#print axioms actionDiff
#print axioms packet
#print axioms packet_norm
#print axioms change_packet
#print axioms relative_mass

end ADM.Gowdy.VolumeChoice
