import GowdyVolumeFlowHistory
import GowdyArealWindowShift

/-! # Removing the carrier of a dynamical packet

The initial envelope can be any scalar L² vector. A pointwise identity
for the norm error absorbs both the carrier phase and the free drift. -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


def evolved (A : Model E) (v : E) (s t : ℝ) (f : Weyl.H) : Kin E :=
  (history A).U 0 t (shift s (tensor f v))

def output (A : Model E) (v : E) (s t : ℝ) (f : Weyl.H) : Kin E :=
  shift (-s) (evolved A v s t f)

def target (A : Model E) (v : E) (s t d : ℝ) (f : Weyl.H) : Kin E :=
  phase (3/4*t*s) • tensor (W 0 (d+3/4*t) f) (U A s 0 t v)

variable (A : Model E) (v : E) (s t d : ℝ) (f : Weyl.H)

theorem output_ae :
    ⇑(output A v s t f) =ᵐ[volume] fun p =>
      phase (3/4*t*(s+p)) • f p • U A (s+p) 0 t v := by
  change ⇑(shift (-s) (total A 0 t (shift s (tensor f v)))) =ᵐ[volume] _
  filter_upwards [shift_ae (-s) (total A 0 t (shift s (tensor f v))),
    Weyl.shift_ae (-s) (total_ae A 0 t (shift s (tensor f v))),
    Weyl.shift_ae (-s) (shift_ae s (tensor f v)),ArealFourier.tensor_ae f v]
    with p hp hu hx hv
  rw [hp,hu,hx,sub_zero,sub_neg_eq_add,add_sub_cancel_right,hv,map_smul,add_comm p s]

theorem target_ae :
    ⇑(target A v s t d f) =ᵐ[volume] fun p =>
      phase (3/4*t*(s+p)) • f p • phase (p*d) • U A s 0 t v := by
  unfold target
  filter_upwards [Lp.coeFn_smul (phase (3/4*t*s))
    (tensor (W 0 (d+3/4*t) f) (U A s 0 t v)),
    ArealFourier.tensor_ae (W 0 (d+3/4*t) f) (U A s 0 t v),
    Weyl.W_ae 0 (d+3/4*t) f] with p hp hu hx
  rw [hp,Pi.smul_apply,hu,hx,Weyl.action,zero_div,sub_zero,
    ← smul_assoc,smul_eq_mul,← mul_assoc,← Weyl.phase_add,
    show 3/4*t*s+(d+3/4*t)*p = 3/4*t*(s+p)+p*d by ring,Weyl.phase_add,
    mul_assoc,mul_comm (phase (p*d)),smul_smul,smul_smul,mul_assoc (phase _)]

theorem distance_ae :
    ∀ᵐ p : ℝ, ‖(output A v s t f - target A v s t d f) p‖ =
      ‖f p‖ * ‖U A (s+p) 0 t v - phase (p*d) • U A s 0 t v‖ := by
  filter_upwards [Lp.coeFn_sub (output A v s t f) (target A v s t d f),
    output_ae A v s t f,target_ae A v s t d f] with p hp hx hy
  rw [hp,Pi.sub_apply,hx,hy,← smul_sub,← smul_sub,norm_smul,Weyl.phase_norm,
    one_mul,norm_smul]

theorem output_norm : ‖output A v s t f‖ = ‖f‖ * ‖v‖ := by
  rw [output,evolved,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,ArealFourier.tensor_norm]

theorem target_norm : ‖target A v s t d f‖ = ‖f‖ * ‖v‖ := by
  rw [target,norm_smul,Weyl.phase_norm,one_mul,ArealFourier.tensor_norm,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]

theorem restore :
    ‖evolved A v s t f - shift s (target A v s t d f)‖ =
      ‖output A v s t f - target A v s t d f‖ := by
  rw [← (shift (-s)).norm_map (evolved A v s t f - shift s (target A v s t d f)),
    map_sub,← shift_add,neg_add_cancel,shift_zero,output]

#print axioms evolved
#print axioms output
#print axioms target
#print axioms output_ae
#print axioms target_ae
#print axioms distance_ae
#print axioms output_norm
#print axioms target_norm
#print axioms restore

end ADM.Gowdy.VolumeChannel
