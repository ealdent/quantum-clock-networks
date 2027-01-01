import SliceOrbitNoiseTrade
import SlicePulseRate

/-! # One pulse ensemble witnesses every time, interval and instantaneous rate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}

/-- No lower cutoff on the time separation and no dependence on the apparatus. -/
theorem detection (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ ∀ t : ℝ, |t| ≤ T →
      Detects a ρ j h p (L*|t|) (future β ρ w j h t) ∧
      Detects a ρ j h p L (rate β ρ w j h t) ∧
      ∀ r : ℝ, |r| ≤ T → Detects a ρ j h p (L*|t-r|)
        (future β ρ w j h t - future β ρ w j h r) := by
  filter_upwards [self_mem_nhdsWithin,all_times q w hb β ρ hL,
    rate_floor q w hb β ρ hL,intervals q w hb β ρ hL] with h hh h1 h2 h3
  exact ⟨hh,fun t ht => ⟨(h1 t ht).1,(h2 t ht).trans (le_abs_self _),
    fun r hr => (h3 r t hr ht).1⟩⟩
#print axioms detection

end Kick

end ADM.Slice
