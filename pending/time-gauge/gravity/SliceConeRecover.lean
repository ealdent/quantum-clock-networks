import SliceConeRecoverBase
import SliceSignalBase

/-! # Homogeneous normal and directional separation throughout a launch -/
noncomputable section
namespace ADM.Slice.Cone
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (Pure)
open Quantum.Motion (Launch)
open Quantum.Motion.Moving (Segment)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1100000

variable {s c a p t T ε : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- Only the single selected slice must be homogeneous. -/
theorem normal_pure (q : Segment u a T ε γ) (b : Gauge u)
    (ht : |t| ≤ T) (hp : Pure (γ t)) (x : X) :
    (Einstein.segmentFrame b q).n (jet (horizontal t) x) =
      ((Einstein.lapse b γ t x)⁻¹,0) := by
  rw [Einstein.segmentFrame,Einstein.normal_eq _ (q.in_time ht),
    hp.axisTime_eq (q.solution _ (q.in_time ht)).1 b]
  simp [Prod.smul_mk]

theorem normal (q : Launch u a j p T ε γ) (b : Gauge u)
    (ht : |t| ≤ T) (x : X) :
    (Einstein.segmentFrame b (Signal.segment q)).n (jet (horizontal t) x) =
      ((Einstein.lapse b γ t x)⁻¹,0) :=
  normal_pure (Signal.segment q) b ht (q.clock.pure _ (q.inside ht)) x

theorem pos (_q : Launch u a j p T ε γ) (b : Gauge u) (t : ℝ) (x : X) :
    0 < (Einstein.lapse b γ t x)⁻¹ :=
  inv_pos.mpr (Einstein.lapse_pos b γ t x)

/-- When the two rates coincide, a metric difference is necessarily detected
by a single nonzero direction of the inverse spatial metric. -/
theorem detect {f g : Frame} {z : Jet} {r : ℝ}
    (hz : z ∈ f.dom) (hz' : z ∈ g.dom)
    (hf : f.n z = (r,0)) (hg : g.n z = (r,0))
    (hne : f.g z.1 ≠ g.g z.1) :
    ∃ l : Cov, l ≠ 0 ∧ l (f.up z l) ≠ l (g.up z l) := by
  by_contra! h
  exact hne (recover hz hz' hf hg h)

#print axioms normal_pure
#print axioms normal
#print axioms pos
#print axioms detect

end ADM.Slice.Cone
