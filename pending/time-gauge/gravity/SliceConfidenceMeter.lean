import SliceCell
import SliceMesh
import SliceResolveBase

/-! # Finite positive-energy detectors and error probability controlled by concentration -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy Shift Cell Resolve
open MeasureTheory
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas)
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {α δ t s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

def sensor (value : ι → ℝ) (tag : ℝ → ι) (hm : Measurable tag) :
    Detector ι Space where
  value := value
  effect i := compress embed (proj tag hm i)
  total := sum_compress tag hm
  positive i x := (Cell.effect_bounds tag hm i x).1
  self := effect_self tag hm

omit [Fintype ι] in
theorem event_residual {tag : ℝ → ι} (hm : Measurable tag) (S : Finset ι) (x : H) :
    ‖x - event hm S x‖^2 = ‖x‖^2 - ‖event hm S x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖x‖^2 - 2 * (⟪x,event hm S x⟫_ℂ).re + ‖event hm S x‖^2 = _
  rw [event_pairing]
  ring

theorem sensor_probability (v : ι → ℝ) {tag : ℝ → ι} (hm : Measurable tag)
    (d t : ℝ) (x : Space) :
    (sensor v tag hm).success d t x =
      ‖event hm ((sensor v tag hm).good d t) (embed x)‖^2 := by
  rw [← compress_pairing,compress_event]
  rfl

theorem sensor_good (v : ι → ℝ) {tag : ℝ → ι} (hm : Measurable tag)
    {x : Space} {ξ : H} {d t : ℝ} {K : Set ℝ}
    (hx : ‖x‖ = 1) (hs : Supported K ξ)
    (hd : ∀ r ∈ K, |v (tag r)-t| ≤ d) (he : ‖embed x-ξ‖ ≤ α) :
    1 - α^2 ≤ (sensor v tag hm).success d t x := by
  let S := (sensor v tag hm).good d t
  have hfix : event hm S ξ = ξ := event_fix hm S hs
    (fun r hr => ((sensor v tag hm).mem_good).mpr (hd r hr))
  have hw := event_residual hm S (embed x - ξ)
  rw [map_sub,hfix,sub_sub_sub_cancel_right,event_residual,embed.norm_map,hx,one_pow] at hw
  rw [sensor_probability]
  change 1 - α^2 ≤ ‖event hm S (embed x)‖^2
  linarith [sq_nonneg ‖event hm S (embed x) - ξ‖,
    pow_le_pow_left₀ (norm_nonneg _) he 2]

#print axioms event_residual
#print axioms sensor_probability
#print axioms sensor_good

end Confidence

end ADM.Slice
