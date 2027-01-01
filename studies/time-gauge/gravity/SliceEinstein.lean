import SliceEinsteinInverse
import SliceBracket
import TorusMovingFlowSegment
import TorusNoether
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Frame and hypersurface deformation identities along Einstein segments -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

namespace Einstein
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (RegularAt axisTime)
open TorusSpace (eval)
variable {s c ε t : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → Quantum.TorusAtlas.State}

open Quantum.Motion.Moving (Segment)
open Quantum.TorusAtlas.Homogeneous (path_regular)

variable {a T : ℝ}

theorem horizontal_line (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t)
    (ht : t ∈ Ioo (-ε) ε) (r : ℝ) :
    line (horizontal t) (deform (frame b γ ε hr) (lapse b γ t) (shift b γ t)
      (horizontal t)) r = horizontal (t + r) := by
  funext x
  rw [line_apply,deform_eq hr ht]
  simp [horizontal]

/-- Holding the smearing fields fixed at the selected slice, the second
    embedding derivative is the actual coordinate-time derivative. -/
theorem clock_bracket (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t)
    (ht : t ∈ Ioo (-ε) ε) {x : X} {M : X → ℝ} {Y : X → X}
    (hm : ContDiffAt ℝ ∞ M x) (hy : ContDiffAt ℝ ∞ Y x) :
    let f := frame b γ ε hr
    deriv (fun r => deform f (lapse b γ t) (shift b γ t)
      (line (horizontal t) (deform f M Y (horizontal t)) r) x) 0 -
    deriv (fun r => deform f M Y (horizontal r) x) t =
      compose f (lapse b γ t) (shift b γ t) M Y (horizontal t) x := by
  have he := deform_bracket (horizontal_smooth t).contDiffAt (jet_mem hr ht x)
    (lapse_smooth (hr t ht) x) (shift_smooth (hr t ht) x) hm hy
  simp_rw [horizontal_line hr ht] at he
  have hd := deriv_comp_const_add (fun r => deform (frame b γ ε hr) M Y (horizontal r) x) t 0
  simp only [add_zero] at hd
  rw [hd] at he
  exact he

theorem segment_regular (b : Gauge u) (q : Segment u a T ε γ) :
    ∀ r ∈ Ioo (-ε) ε, RegularAt b γ r :=
  fun r hr => path_regular b (q.solution r hr).1 (q.smooth r hr)

def segmentFrame (b : Gauge u) (q : Segment u a T ε γ) : Frame :=
  frame b γ ε (segment_regular b q)

theorem segment_jet (b : Gauge u) (q : Segment u a T ε γ)
    (ht : |t| ≤ T) (x : X) : jet (horizontal t) x ∈ (segmentFrame b q).dom :=
  jet_mem (segment_regular b q) (q.in_time ht) x

theorem segment_time (b : Gauge u) (q : Segment u a T ε γ)
    (ht : |t| ≤ T) (x : X) :
    HasDerivAt (fun r => horizontal r x)
      (deform (segmentFrame b q) (lapse b γ t) (shift b γ t) (horizontal t) x) t :=
  time_derivative (segment_regular b q) (q.in_time ht) x

/-- Zero residual translation charges on the initial slice suffice. The
    Ricci tensor was computed with spacetime derivatives of this very metric. -/
theorem segment_einstein (b : Gauge u) (q : Segment u a T ε γ)
    (hv : u.charge (γ 0) = 0) (ht : t ∈ Ioo (-ε) ε) (x : X) (v w : V) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ t x v w = (3*c^2/16) * (segmentFrame b q).g (t,x) v w :=
  q.solution.of_charge b isOpen_Ioo isPreconnected_Ioo
    (fun r hr => (q.smooth r hr).contDiffWithinAt) (q.in_time q.zero) hv ht x v w

#print axioms clock_bracket
#print axioms segment_regular
#print axioms segment_jet
#print axioms segment_time
#print axioms segment_einstein

end Einstein
end ADM.Slice
