import TorusCanonicalStations
import TorusCanonicalPatch

/-! # One initial displacement and the per-operation disturbance -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable (S : Scan p b) {B : Fin 5 → End} {n : ℕ}

variable (y : Fin 5 → X)

def Scan.tones (κ η : ℝ) (i : Fin 5) := κ * S.mean (y i) η

def Scan.ready (h R : ℝ) : ↥neutral := P.measurement.state h (S.beam R)

theorem Scan.ready_unit (h R : ℝ) : ‖S.ready P h R‖ = 1 := by
  rw [Scan.ready,LinearIsometry.norm_map,S.beam_unit]

def Scan.live (h R : ℝ) (β : ScaleTT.Frame) (t : Reading a) :=
  clockU (atPlanck β h) ρ w t.val (S.ready P h R)

theorem Scan.live_unit (h R : ℝ) (β : ScaleTT.Frame) (t : Reading a) :
    ‖S.live P h R β t‖ = 1 := by
  rw [Scan.live,LinearIsometryEquiv.norm_map,S.ready_unit]

theorem pull_norm (W : Physical) (T : End) (x : ↥neutral) (z : ℂ) :
    ‖T (W x) - z • W x‖ = ‖observe W T x - z • x‖ := by
  rw [observe_apply,← W.norm_map (W.symm _ - _),map_sub,LinearIsometryEquiv.apply_symm_apply,
    map_smul]

theorem Scan.step_error (N : ℕ) (h R l : ℝ) (β : ScaleTT.Frame) (t : Reading a) (x : Chip) :
    ‖step P p b y N h l x (S.live P h R β t) -
      amplitude (S.tones y (l*R) (epoch s c t)) x • S.live P h R β t‖ ≤
      P.measurement.fireGap N p b (y x.1) h β t l (S.beam R) + vacuumWidth p b * |l| := by
  refine (sampler_approx (station P p b y N h l) _ _ _).trans ?_
  rw [Scan.live,station,pull_norm,← P.fire_eq,Scan.tones,Scan.ready]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (P.measurement.state h (Fock.Pulse.localUnitary p b l (epoch s c t) (y x.1)
      (S.beam R))) _).trans (add_le_add le_rfl ?_)
  rw [← map_smul,← map_sub,LinearIsometry.norm_map,S.displacement_gap]
  exact ground_fluctuation _ _ _

#print axioms Scan.ready_unit
#print axioms Scan.live_unit
#print axioms pull_norm
#print axioms Scan.step_error

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
