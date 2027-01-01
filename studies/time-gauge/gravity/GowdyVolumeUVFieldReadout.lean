import GowdyVolumeUVFieldBranch
import GowdyArealWindow

/-! # The decoded record has exactly the spectral law of the area coordinate -/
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

open Coherence (scalarTest Test)
variable {X Y : Book}


/-- All finite prefixes come from applying the actual instrument on the
clock plus gravity Hilbert space, including arbitrary correlations. -/
def record (X : Book) : Measure Stream := Binary.recordLaw meter X

instance record_finite (X : Book) : IsFiniteMeasure (record X) :=
  Binary.record_finite _ _

theorem record_prob (hX : ‖X‖ = 1) : IsProbabilityMeasure (record X) :=
  Binary.record_prob meter_comm hX

theorem record_mass (X : Book) (N : ℕ) (S : Finset (Fin N → Bool)) :
    (record X).real {ω | Bits.prefix N ω ∈ S} = (Binary.joint meter N).mass X S :=
  Binary.record_mass meter_comm _ _ _

theorem law_total (b : ℝ) (x : State) :
    law b x univ = ENNReal.ofReal (‖x‖^2) := by
  have h : (law b x).real univ = ‖x‖^2 := Binary.record_total (commute b) _
  rw [← h,ofReal_measureReal (measure_ne_top _ _)]

/-- The exact POVM of the infinite decoder is the clock PVM. -/
theorem record_decode (X : Book) :
    (record X).map decoder = ArealWindow.law X := by
  rw [record,disintegrate,Binary.map_bind_decoder (measurable_fiber X) decoder_measurable
    (ae_of_all _ (fun b => decode b (X b)))]
  simp only [ArealWindow.law,law_total]

theorem decoded_event {S : Set ℝ} (hS : MeasurableSet S) (X : Book) :
    (record X).real (decoder ⁻¹' S) = ‖ArealWindow.event hS X‖^2 := by
  rw [measureReal_def,← Measure.map_apply decoder_measurable hS,record_decode,
    ArealWindow.law_apply hS,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem record_converges (X : Book) :
    ∀ᵐ ω ∂record X, Tendsto (fun N => result N ω) atTop (𝓝 (decoder ω)) := by
  rw [record,disintegrate]
  have hs : MeasurableSet {ω | ¬ Tendsto (fun N => result N ω) atTop (𝓝 (decoder ω))} :=
    (measurableSet_tendsto_fun (l := atTop) result_measurable decoder_measurable).compl
  rw [ae_iff, Measure.bind_apply hs (measurable_fiber X).aemeasurable]
  refine (lintegral_congr_ae (g := fun _ => 0) (ae_of_all _ fun b => ?_)).trans lintegral_zero_fun
  change law b (X b) {ω | ¬ Tendsto (fun N => result N ω) atTop (𝓝 (decoder ω))} = 0
  rw [← ae_iff]
  filter_upwards [decode b (X b),result_limit b (X b)] with ω hb ht
  rwa [hb]

#print axioms record_prob
#print axioms record_mass
#print axioms law_total
#print axioms record_decode
#print axioms decoded_event
#print axioms record_converges

end ADM.Gowdy.VolumeUV.Field
