import TorusCanonicalAutonomousReadout
import TorusCanonicalAutonomousEnergy
/-! # Cost of running the detector in a fixed time band -/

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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {φ : Type} [Fintype φ]
variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (ha : 0 < a) (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

theorem budget : ‖machine (controller R n q d y h β r t l v k ha θ)‖ ≤ (4*bits k:ℝ) :=
  stack_bound (by positivity) fun i => cube_norm_bound
    ((route R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k)).rewire
      (cable R h β k (baseline ha) (line ha (θ i) k 0))) _

theorem expected_cost (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    let u := input R h β k ha z x
    (⟪u,machine (controller R n q d y h β r t l v k ha θ) u⟫_ℂ).re =
      (2 * bits k : ℝ) := by
  dsimp only [machine,input]
  rw [cloud_ev]
  have he (i : φ) :
      (⟪blank R h k (R.live h β (baseline ha) x),constraint
        (controller R n q d y h β r t l v k ha θ i) (blank R h k (R.live h β (baseline ha) x))⟫_ℂ).re =
        (2 * bits k : ℝ) := by
    rw [←compiled_blank R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) (baseline ha) x]
    refine (entry_energy ((solved R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k)).rewire
      (cable R h β k (baseline ha) (line ha (θ i) k 0))) ((route R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k)).rewire _)
      (bits k) (R.live h β (line ha (θ i) k 0) x)).trans ?_
    rw [R.live_norm,hx,one_pow,mul_one]
  simp_rw [he,←Finset.sum_mul,hz,one_mul]

theorem launch_unit (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖input R h β k ha z x‖ = 1 := by
  have hh := powered_unit R 0 p b 0 h β (baseline ha) (baseline ha) 0 0 k ha
    (fun _ : φ => 0) z x 0 hz hx
  rw [powered,bend_zero] at hh
  exact hh

#print axioms budget
#print axioms expected_cost
#print axioms launch_unit

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
