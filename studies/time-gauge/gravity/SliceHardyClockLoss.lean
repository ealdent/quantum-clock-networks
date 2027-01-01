import SliceHardyClock
import SliceHardyTangent

/-! # Intrinsic noise and noncommuting translations of the moving shear -/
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


theorem meter_leaks (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ u, |f u| ≤ C)
    {r t : ℝ} (hne : f t ≠ f r) :
    0 < ‖intrinsic embed (meter f hf hb)‖ := by
  refine mobile_leaks (D := fun z => Shift.view z f hf hb) (s := t-r)
    (meter_selfAdjoint _ _ _) (fun z => Shift.view_selfAdjoint z _ _ _)
    (fun z => ?_) (view_orbit _ _ _) ?_
  · simpa [Shift.view] using Shift.view_commute 0 z f hf hb f hf hb
  · intro he
    have h : compress embed (Shift.view (t-r) f hf hb) =
        compress embed (Shift.view 0 f hf hb) := by simpa [Shift.view] using he
    have hh := (Shift.view_eq_iff _ _ _ _ _ _ _ _).mp (view_faithful h) r
    exact hne (by simpa using hh)

variable (q : Launch u a j p T ε γ)

theorem tick_moves (ht : 0 < t) (hu : t ≤ T/4) :
    tick q t ≠ compress embed (effect q) := by
  obtain ⟨y,_,he⟩ := exists_rate q (show (0:ℝ) < 1/2 by norm_num)
  have he' := he 0 t (by rw [abs_zero]; linarith) (by rwa [abs_of_pos ht]) ht.le
  rw [← tick_mean,← tick_mean,sub_zero] at he'
  intro h
  change tick q t = tick q 0 at h
  rw [h,sub_self] at he'
  have hp := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1-1/2) hp) ht).not_ge he'

theorem tick_leaks : 0 < ‖intrinsic embed (effect q)‖ := by
  refine mobile_leaks (D := Direct.tick q) (Direct.tick_self q 0) (Direct.tick_self q) ?_
    (tick_orbit q) (tick_moves q (t:=T/4) (by linarith [q.duration]) le_rfl)
  intro z
  change Commute (Direct.tick q 0) (Direct.tick q z)
  obtain ⟨f,hf⟩ := Direct.tick_mult q 0
  obtain ⟨g,hg⟩ := Direct.tick_mult q z
  rw [hf,hg]
  exact multiplier_commute _ _

theorem tick_noncentral : ∃ c : ℝ, 0 < c ∧ ∃ᶠ u in 𝓝[>] (0:ℝ),
    c*u ≤ ‖tick q 0 * tick q u - tick q u * tick q 0‖ :=
  mobile_noncentral (D := Direct.tick q) (tick_orbit q)
    (tick_moves q (t:=T/4) (by linarith [q.duration]) le_rfl)

#print axioms meter_leaks
#print axioms tick_moves
#print axioms tick_leaks
#print axioms tick_noncentral

end Hardy

end ADM.Slice
