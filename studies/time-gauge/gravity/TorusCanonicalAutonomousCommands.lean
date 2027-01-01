import TorusCanonicalAutonomousEffects
import TorusCanonicalAutonomousMenu
/-! # Three control values in the same autonomous apparatus -/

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

/-- Commands zero and one differ only by the strength of the first impulse.
Command two tests the dependence table at a second pair of thresholds. -/
def firstDial (j : Fin 3) : Reading a := if j = 2 then r else F.r
def lastDial (j : Fin 3) : Reading a := if j = 2 then t else F.t
def impulse (j : Fin 3) : ℝ := if j = 2 then F.v else if j = 0 then F.l else 0
def source (j : Fin 3) : Fock.Space := if j = 2 then F.z else x

theorem source_unit (hx : ‖x‖ = 1) (j : Fin 3) : ‖source F x j‖ = 1 := by
  unfold source
  split
  · exact F.trial.norm
  exact hx

theorem flat_third : ‖factor (Fin 3)‖^2 = (1:ℝ)/3 := by
  have h₀ := balance (0 : Fin 3)
  norm_num at h₀
  linarith

theorem flat_mass : ∑ _ : Fin 3, ‖factor (Fin 3)‖^2 = (1:ℝ) := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact balance (0 : Fin 3)

abbrev Console3 (φ : Type) := Deck (Fin 3) (Deck φ (Console F.protocol h (ticks F.protocol h)))

def commands (j : Fin 3) := controller F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ

/-- Initially no settings-dependent instructions have been applied.
The two arms of the impulse test start with identical neutral inputs. -/
def boot : Console3 F h φ :=
  cloud (fun _ : Fin 3 => factor (Fin 3))
    (fun j => input F.protocol h β (ticks F.protocol h) ha z (source F x j))

def query (j : Fin 3) (ψ : View) :=
  presented F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ z (source F x j) ψ

/-- For the running state this is the evolution of the blank apparatus.
The stationary state is the solution of that same apparatus's constraint. -/
def jointState : View → Console3 F h φ
  | .stationary => cloud (fun _ : Fin 3 => factor (Fin 3))
      (fun j => query F ha h β r t θ z x j .stationary)
  | .running u' _ => bend (rack (commands F ha h β r t θ)) (rack_self _) u' (boot F ha h β z x)

theorem jointState_eq (ψ : View) : jointState F ha h β r t θ z x ψ =
    cloud (fun _ : Fin 3 => factor (Fin 3)) (fun j => query F ha h β r t θ z x j ψ) := by
  cases ψ with
  | stationary => rfl
  | running u' h' =>
    exact stack_run (fun j => machine_self (commands F ha h β r t θ j))
      (fun _ : Fin 3 => factor (Fin 3))
      (fun j => input F.protocol h β (ticks F.protocol h) ha z (source F x j)) u'

theorem jointState_unit (ψ : View) (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ‖jointState F ha h β r t θ z x ψ‖ = 1 := by
  rw [jointState_eq]
  exact cloud_unit flat_mass fun j =>
    presented_norm F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ z (source F x j) ψ hz (source_unit F x hx j)

theorem jointState_zero :
    rack (commands F ha h β r t θ) (jointState F ha h β r t θ z x .stationary) = 0 := by
  rw [jointState_eq]
  exact cloud_zero (fun _ : Fin 3 => factor (Fin 3))
    (fun j => quiet_zero F.protocol (F.N h) F.q d F.y h β (firstDial F r j) (lastDial F t j) (impulse F j) F.v (ticks F.protocol h) ha θ z (source F x j))

theorem jointState_fixed (u' : ℝ) :
    bend (rack (commands F ha h β r t θ)) (rack_self _) u' (jointState F ha h β r t θ z x .stationary) =
      jointState F ha h β r t θ z x .stationary :=
  bend_fixed _ _ (jointState_zero F ha h β r t θ z x)

#print axioms source_unit
#print axioms flat_third
#print axioms flat_mass
#print axioms jointState_eq
#print axioms jointState_unit
#print axioms jointState_zero
#print axioms jointState_fixed

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
