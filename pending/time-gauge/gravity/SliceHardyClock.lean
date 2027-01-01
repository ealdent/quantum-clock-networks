import SliceHardyLeak
import SliceDirectClock
import SliceHardyRate

/-! # Exact binary readings, inevitable leakage, and positive energy -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family
variable {x : X} {R : Surface}


variable (q : Launch u a j p T ε γ)

def tick (t : ℝ) : Op Space := compress embed (Direct.tick q t)

theorem tick_self (t : ℝ) : IsSelfAdjoint (tick q t) :=
  compress_selfAdjoint _ (Direct.tick_self q t)

theorem tick_mean (t : ℝ) (y : Space) :
    (⟪y,tick q t y⟫_ℂ).re = probability q (embed y) t := by
  rw [tick,pairing,Direct.tick_mean]

theorem tick_bounds (t : ℝ) (y : Space) :
    1/4 * ‖y‖^2 ≤ (⟪y,tick q t y⟫_ℂ).re ∧
      (⟪y,tick q t y⟫_ℂ).re ≤ 3/4 * ‖y‖^2 := by
  rw [tick,pairing]
  simpa only [embed.norm_map] using Direct.tick_bounds q t (embed y)

theorem tick_full (t : ℝ) :
    Direct.tick q t = unitary (-t) * effect q * unitary t := by
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,unitary_apply,
    unitary_apply,← Direct.tick_intertwines,← U_add,neg_add_cancel,U_zero]

theorem tick_orbit : Orbit flow (compress embed (effect q)) (tick q) := by
  have he : tick q = fun t => flow (-t) * compress embed (effect q) * flow t := by
    funext t
    rw [tick,tick_full,sandwich]
  rw [he]
  exact group.orbits (compress_selfAdjoint _ (Direct.tick_self q 0))

#print axioms tick_self
#print axioms tick_mean
#print axioms tick_bounds
#print axioms tick_full
#print axioms tick_orbit

end Hardy

end ADM.Slice
