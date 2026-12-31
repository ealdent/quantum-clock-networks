import TorusCanonicalAutonomousCommands
import TorusCanonicalAutonomousBudget
/-! # Unconditional port and order statistics in a single state -/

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
set_option maxHeartbeats 2200000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {radius τ : ℝ} (F : Plan P L d K radius τ) (ha : 0 < a)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a)
    {φ : Type} [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

open scoped Classical

/-- Joint outcome, including the command label. The orthogonal projectors
use neither the starting phase nor the time of interrogation. -/
def jointWeight (ψ : View) (j : Fin 3) (o : Ticket F.protocol h (ticks F.protocol h)) :=
  let ξ := jointState F ha h β r t θ z x ψ
  (⟪ξ,direct (Fin 3) φ (display F.protocol h (ticks F.protocol h)) (j,o) ξ⟫_ℂ).re

theorem jointWeight_eq (ψ : View) (j : Fin 3) (o : Ticket F.protocol h (ticks F.protocol h)) :
    jointWeight F ha h β r t θ z x ψ j o = (1:ℝ)/3 *
      image F.protocol h (ticks F.protocol h) (query F ha h β r t θ z x j ψ) o := by
  unfold jointWeight
  dsimp only
  rw [jointState_eq,direct,select_cloud,flat_third]
  rfl

theorem jointWeight_physical (j : Fin 3) (o : Ticket F.protocol h (ticks F.protocol h)) :
    let ξ := jointState F ha h β r t θ z x .stationary
    jointWeight F ha h β r t θ z x .stationary j o =
      (⟪ξ,joint (commands F ha h β r t θ) (display F.protocol h (ticks F.protocol h)) (j,o) ξ⟫_ℂ).re :=
  (joint_direct _ _ _ _ (jointState_zero F ha h β r t θ z x)).symm

def jointProb (ψ : View) (j : Fin 3) (B : Set (Fin 2 × Fin 2)) :=
  ∑ o : Reports F.protocol h (ticks F.protocol h),
    if (o.1.2,o.2.2) ∈ B then jointWeight F ha h β r t θ z x ψ j (some o) else 0

theorem jointProb_eq (ψ : View) (j : Fin 3) (B : Set (Fin 2 × Fin 2)) :
    jointProb F ha h β r t θ z x ψ j B =
    (1:ℝ)/3 * reading F ha h β θ z ψ (firstDial F r j) (lastDial F t j)
      (impulse F j) F.v (source F x j) B := by
  rw [jointProb,reading,portsRead,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact jointWeight_eq F ha h β r t θ z x ψ j (some i)
  rw [mul_zero]

theorem boot_unit (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖boot F ha h β z x‖ = 1 :=
  cloud_unit flat_mass (fun j =>
    launch_unit F.protocol h β (ticks F.protocol h) ha z (source F x j) hz (source_unit F x hx j))

theorem rack_bound :
    ‖rack (commands F ha h β r t θ)‖ ≤ (4 * bits (ticks F.protocol h) : ℝ) :=
  stack_bound (by positivity) fun j => budget F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ

theorem boot_energy (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    let ξ := boot F ha h β z x
    (⟪ξ,rack (commands F ha h β r t θ) ξ⟫_ℂ).re = (2 * bits (ticks F.protocol h) : ℝ) := by
  dsimp only [boot,rack]
  rw [cloud_ev]
  have he (j : Fin 3) :
      let ζ := input F.protocol h β (ticks F.protocol h) ha z (source F x j)
      (⟪ζ,machine (commands F ha h β r t θ j) ζ⟫_ℂ).re = (2 * bits (ticks F.protocol h) : ℝ) :=
    expected_cost F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ z (source F x j) hz (source_unit F x hx j)
  dsimp only at he
  simp_rw [he,←Finset.sum_mul,flat_mass,one_mul]

#print axioms jointWeight_eq
#print axioms jointWeight_physical
#print axioms jointProb_eq
#print axioms boot_unit
#print axioms rack_bound
#print axioms boot_energy

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
