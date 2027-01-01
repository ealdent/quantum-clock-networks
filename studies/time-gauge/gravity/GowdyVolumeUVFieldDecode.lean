import GowdyVolumeUVFieldRecord
import GowdyVolumeUVFieldPropagation

/-! # One measurable decoder and its full law -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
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
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

/-- A fixed Borel function of the bits, with totalized values on exceptional records. -/
def decoder (ω : Stream) : ℝ := limsup (fun N => result N ω) atTop

theorem decoder_measurable : Measurable decoder := Measurable.limsup result_measurable

theorem decode (b : ℝ) (x : State) : ∀ᵐ ω ∂law b x, decoder ω = b :=
  (result_limit b x).mono fun _ ht => ht.limsup_eq

theorem law_decode (b : ℝ) (x : State) :
    (law b x).map decoder = (law b x) univ • Measure.dirac b :=
  (Measure.map_congr (show decoder =ᵐ[law b x] fun _ => b from decode b x)).trans
    (Measure.map_const (law b x) b)

theorem decoded_unit (b : ℝ) (hx : ‖x‖ = 1) : (law b x).map decoder = Measure.dirac b := by
  haveI := law_prob b hx
  rw [law_decode,measure_univ,one_smul]

theorem law_frame (b a : ℝ) (x : State) : law b (frame a x) = law b x := by
  apply Binary.record_ext
  intro n S
  rw [law_finite,law_finite]
  exact mass_comm b (frame a) (frame_comm b a) x S

theorem law_invariant {V : ℝ → ℝ → Op State} (hv : Propagates V) (a b : ℝ) (x : State) :
    law b (V a b x) = law b (flow (fun _ => 0) a b x) := by
  apply Binary.record_ext
  intro n S
  rw [law_finite,law_finite]
  exact mass_invariant hv a b x S

#print axioms decoder_measurable
#print axioms decode
#print axioms law_decode
#print axioms decoded_unit
#print axioms law_frame
#print axioms law_invariant

end ADM.Gowdy.VolumeUV.Field
