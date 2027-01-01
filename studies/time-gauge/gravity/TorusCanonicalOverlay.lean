import TorusCanonicalOneSystem
import TorusCanonicalBornBall

/-! # Adding a coherent clock to arbitrary quantum data -/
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
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

/-- A clock excitation imposed on unknown radiative data. -/
def Scan.write (S : Scan p b) (R : ℝ) : Device :=
  Fock.Pulse.U S.driver S.summable_driver S.driver_zero R

theorem Scan.write_norm (S : Scan p b) (R : ℝ) (x : Fock.Space) :
    ‖S.write R x‖ = ‖x‖ := Fock.Pulse.U_norm ..

theorem Scan.write_gap (S : Scan p b) (l R t : ℝ) (y : X) (x : Fock.Space) :
    ‖localUnitary p b l t y (S.write R x) - phase (l*R*S.mean y t) • S.write R x‖ =
      ‖localUnitary p b l t y x - x‖ := by
  have hs := Fock.Pulse.exchange_sum (packet_sum p b t y) (packet_zero p b t y)
    S.summable_driver S.driver_zero (S.drive_sum t y) l R
  have heq : -(l:ℂ) * (R:ℂ) * (-Complex.I * S.mean y t) =
      ((l*R*S.mean y t : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hs
  have hw : localUnitary p b l t y (S.write R x) =
      phase (l*R*S.mean y t) • S.write R (localUnitary p b l t y x) :=
    DFunLike.congr_fun hs x
  rw [hw,← smul_sub,norm_smul,phase_norm,one_mul,← map_sub,S.write_norm]

/-- A follow-up is independent if it cannot detect the added coherent clock
    signal, at any strength or elapsed conformal time. -/
def Scan.Blind (S : Scan p b) (B : Device) : Prop :=
  ∀ R η : ℝ, ∀ x : Fock.Space,
    Apparatus.mean (Fock.flow η (S.write R x)) B = Apparatus.mean (Fock.flow η x) B

def responseAt (s c : ℝ) (x : Fock.Space) (B : Device) (t : ℝ) :=
  Apparatus.mean (Fock.flow (epoch s c t) x) B

theorem responseAt_continuous (s c : ℝ) (x : Fock.Space) (B : Device) :
    Continuous (responseAt s c x B) := by
  have hu : Continuous (fun t => Fock.flow (epoch s c t) x) :=
    Fock.flow_law.joint.comp (f:=fun t : ℝ => (epoch s c t,x))
      ((Kick.epoch_continuous s c).prodMk (continuous_const (y:=x)))
  unfold responseAt
  simp only [Apparatus.mean_eq]
  fun_prop

theorem responseAt_le (hx : ‖x‖ = 1) (hb : ‖B‖ ≤ 1) (s c t : ℝ) :
    |responseAt s c x B t| ≤ 1 := by
  simpa only [Fock.Line.flow_norm,hx,one_pow] using
    Apparatus.mean_le hb (Fock.flow (epoch s c t) x)

#print axioms Scan.write_norm
#print axioms Scan.write_gap
#print axioms responseAt_continuous
#print axioms responseAt_le

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
