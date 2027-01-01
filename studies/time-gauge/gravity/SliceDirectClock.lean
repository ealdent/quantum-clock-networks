import SliceDirectTick
import SliceShiftPacket

/-! # One physical solution distinguishes a continuum of events -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}


open Family
open Quantum.Motion.Readout (speed speed_pos)

abbrev QuotientAt {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (F : Y →ₗ[ℂ] Shift.H) :=
  Y ⧸ LinearMap.ker F

abbrev Sector (b : Bundle) (S : Finset X) (h : ℝ) (R : Surface) :=
  QuotientAt (Y := ↥(solutions b S h)) (evaluate b S h R)

/-- Evaluation transfers the Hilbert norm and the Born pairing to this quotient. -/
def weight (D : Bundle) (S : Finset X) (h : ℝ) (R : Surface)
    (X : Sector D S h R) (L : Module.End ℂ (Sector D S h R)) : ℝ :=
  (⟪physical D S h R X,physical D S h R (L X)⟫_ℂ).re

variable (q : Launch u a j p T ε γ)

theorem tick_weight (D : Bundle) (S : Finset X) (h : ℝ) (R : Surface)
    (X : Sector D S h R) (t : ℝ) :
    weight D S h R X ((tick_observable q D S t).onPhysical h R) =
      probability q (physical D S h R X) t := by
  rw [weight,Observable.physical_action,tick_mean]

/-- The actual tensor components also descend to the same solution quotient. -/
theorem event_descends (b : Gauge u) (S : Finset X) (t : ℝ) (x : X)
    (i k : TiltIndex) :
    let D := atlasBundle b (segment q) q.duration
    Observable D S (Family.tensor b (segment q) q.duration t x i k) ∧
      Observable D S (tiltMatrix (spacetime b (segment q) q.duration t x) i k) := by
  constructor
  · exact observable_multiplier _ _ (Fiber.symbol _ (lower_bounds b (segment q) q.duration x) t i k)
  · rw [spacetime,Family.field,Fiber.inverse_entry]
    exact observable_multiplier _ _ (Fiber.symbol _ (upper_bounds b (segment q) q.duration x) t i k)

theorem dirac_clock (b : Gauge u) (S : Finset X) (h : ℝ) (R : Surface) :
    let D := atlasBundle b (segment q) q.duration
    ∃ X : Sector D S h R, ‖physical D S h R X‖ = 1 ∧
      Supported (center T) (physical D S h R X) ∧
      ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r < t →
        0 < Quantum.Motion.Readout.speed u a j p * (t-r) ∧
        Quantum.Motion.Readout.speed u a j p * (t-r) ≤
          weight D S h R X ((tick_observable q D S t).onPhysical h R) -
          weight D S h R X ((tick_observable q D S r).onPhysical h R) := by
  intro D
  obtain ⟨n,hn⟩ := (center_packet q.duration).exists
  obtain ⟨X,hX⟩ := (physical D S h R).surjective (packet n)
  refine ⟨X,hX.symm ▸ packet_norm n,hX.symm ▸ hn,fun r t hr ht hrt => ?_⟩
  rw [tick_weight,tick_weight,hX]
  exact ⟨mul_pos (speed_pos (Signal.radius_pos q) q.clock) (sub_pos.mpr hrt),
    probability_rate q (packet_norm n) hn hr ht hrt.le⟩

#print axioms tick_weight
#print axioms event_descends
#print axioms dirac_clock

end Direct

end ADM.Slice
