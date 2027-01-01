import TorusGravitonSurveyStability

/-! # One state of the exact continuum dynamics, with both endpoints unknown -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}

namespace Apparatus
variable (A : Apparatus K)

def protocol : Protocol K where
  index := A.index
  diverges := A.diverges
  le := A.le
  event := A.event
  event_range := A.event_range
  Reject := A.Reject
  bound := by
    intro _ _ _ _ _ he hd
    filter_upwards [A.bound he,A.vanishes.eventually (gt_mem_nhds hd)]
      with n hb hc x t _ _ hp y hy S hs
    exact (hb _ hp _ hy.1 hy.2.1 hy.2.2 S hs).trans_lt hc

def Accurate (w : Window u a) (ρ : TorusQuantum.Width) (h ε δ : ℝ) (y : Hilbert) : Prop :=
  ∀ β : ScaleTT.Frame, Matched s β →
    ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (scale s c,x,t) ∈ K →
    ∀ S, A.Reject (level h) (scale s c,x,t) ε S →
      ev (travel β ρ w h x y t) (A.event (level h) S) < δ

theorem uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, A.Accurate w ρ h ε δ y :=
  A.protocol.uniform w ρ hB hu he hd

#print axioms uniform

end Apparatus

end ADM.Quantum.Osgood.Pair.Survey
