import TorusCanonicalAutonomousPrepared
import TorusCanonicalAutonomousResource
import TorusCanonicalAutonomousConvergence
import TorusCanonicalAutonomousCycle
import TorusCanonicalAutonomousWitness
/-! # An autonomous implementation of the stopped gravitational clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 2650000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {radius : ℝ}

/-- One fixed calibrated phase menu, a single normalized physical state,
a single measurement on the exact kernel, and two statistical tests.
The readout and the controller do not depend on the unknown amplitudes. -/
theorem installed (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) (hr : 0 < radius) (hx : ‖x‖ = 1) :
    ∃ F : Plan P L d {x} radius (a/10), ∃ r t : Reading a,
    (r.val,t.val) ∈ F.bins ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ z : Preset (ticks F.protocol h) → ℂ, ∑ i, ‖z i‖^2 = 1 →
      let ξ := prepared F ha h β r t (preset a (ticks F.protocol h)) z x
      let table := histogram F ha h β r t (preset a (ticks F.protocol h)) ξ
      ‖ξ‖ = 1 ∧ table 0 bright + 1/24 < table 1 bright ∧
        1/4608 < minor (fun i j => table 2 {(i,j)}) := by
  obtain ⟨F,r,t,hb,hf⟩ := autonomous P L d ha hc hr (isCompact_singleton (x:=x))
  refine ⟨F,r,t,hb,?_⟩
  filter_upwards [hf,(ticks_large F.protocol).eventually (eventually_gt_atTop 0)]
    with h hh hk β hm z hz
  have hu := hh β hm x (mem_singleton x) hx _ (preset a _) z (preset_phase ha hk) hz .stationary
  refine ⟨prepared_unit F ha h β r t (preset a (ticks F.protocol h)) z x hz hx,?_,?_⟩
  · rw [histogram_eq,histogram_eq]
    exact hu.2.1
  · simp_rw [histogram_eq]
    exact hu.2.2

#print axioms installed

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
