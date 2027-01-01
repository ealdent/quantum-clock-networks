import GowdyVolumeCrossingLaw
import GowdyVolumeCompress

/-! # Orientation is preserved by evolution but can be mixed by a threshold projection -/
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

open ArealHardy (pos neg)

theorem preserve_event {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ) (x : Kin E) :
    (history A).U a b (ArealWindow.event hS x) =
      ArealWindow.event hS ((history A).U a b x) := by
  change total A a b _ = ArealWindow.event hS (total A a b _)
  apply Lp.ext
  filter_upwards [total_ae A a b (ArealWindow.event hS x),total_ae A a b x,
    ArealWindow.event_ae hS x,ArealWindow.event_ae hS (total A a b x)] with k ho hi hp hq
  by_cases hk : k ∈ S
  · rw [ho,hq,hp,indicator_of_mem hk,indicator_of_mem hk,hi]
  · rw [ho,hq,hp,indicator_of_notMem hk,indicator_of_notMem hk,map_zero,smul_zero]

theorem transport_Q (c b : ℝ) (x : Kin E) :
    (history A).U 0 b (passed A c b x) = VolumeCompress.Q c ((history A).U 0 b x) := by
  apply (ArealFourier.fourier (E := E)).injective
  rw [VolumeCompress.Q_apply,LinearIsometryEquiv.apply_symm_apply]
  exact slice_passed A c b x

def orientation (s : Bool) : Kin E →L[ℂ] Kin E := if s then pos else neg

theorem orientation_preserved (s : Bool) (a b : ℝ) (x : Kin E) :
    (history A).U a b (orientation s x) = orientation s ((history A).U a b x) := by
  cases s
  · exact preserve_event A measurableSet_Iio a b x
  · exact preserve_event A measurableSet_Ioi a b x

def effect (s : Bool) (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :=
  (orientation s).comp (((crossing A c).event hS).comp (orientation s))

def localEffect (s : Bool) (c : ℝ) : Kin E →L[ℂ] Kin E :=
  (orientation s).comp ((VolumeCompress.Q c).comp (orientation s))

theorem effect_by (s : Bool) (c b : ℝ) (x : Kin E) :
    (history A).U 0 b (effect A s c (measurableSet_Iic (a := b)) x) =
      localEffect s c ((history A).U 0 b x) := by
  unfold effect localEffect
  rw [VolumeSpectral.Family.event_Iic]
  change (history A).U 0 b (orientation s (passed A c b (orientation s x))) = _
  rw [orientation_preserved,transport_Q,orientation_preserved]
  rfl

#print axioms preserve_event
#print axioms transport_Q
#print axioms orientation
#print axioms orientation_preserved
#print axioms effect
#print axioms localEffect
#print axioms effect_by

end ADM.Gowdy.VolumeCrossing
