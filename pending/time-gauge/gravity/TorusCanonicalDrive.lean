import TorusCanonicalPositions
import SliceWeylExchange
import SliceWeylPulse

/-! # A coherent two-mode displacement probes the same signal -/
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

open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary)
variable (S : Scan p b)

/-- Displace just two traveling modes. Commuting a curvature pulse through
this displacement will read the *real* four-position signal, including
its known normalization and sign. -/
def Scan.driver (k : Fock.Mode) : ℂ :=
  (if k = S.first.mode then -Complex.I/3 else 0) +
  (if k = S.second.mode then -Complex.I/3 else 0)

theorem Scan.summable_driver : Summable (fun k => ‖S.driver k‖^2) := by
  apply summable_of_ne_finset_zero (s := {S.first.mode,S.second.mode})
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simp [Scan.driver,hk.1,hk.2]

theorem Scan.driver_zero (i : Fin 2) : S.driver (0,i) = 0 := by
  have h {m : Fock.Mode} (hm : m.1 ≠ 0) : (0,i) ≠ m :=
    fun e => hm (congrArg Prod.fst e.symm)
  simp [Scan.driver,h S.first.allowed,h S.second.allowed]

theorem drive_sign (z : ℂ) :
    conj z * (-Complex.I/3) - conj (-Complex.I/3) * z =
      -Complex.I * (2/3) * z.re := by
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> ring

theorem Scan.drive_sum (t : ℝ) (y : X) :
    HasSum (fun k => conj (packet p b t y k) * S.driver k -
      conj (S.driver k) * packet p b t y k) (-Complex.I * S.mean y t) := by
  let g (k : Fock.Mode) : ℂ := -Complex.I * (2/3) * (packet p b t y k).re
  have hs : -Complex.I * (S.mean y t : ℂ) = g S.first.mode + g S.second.mode := by
    rw [Scan.mean,Scan.input,Fock.source_response]
    unfold g
    push_cast
    ring
  rw [hs]
  apply ((hasSum_ite_eq S.first.mode (g S.first.mode)).add
    (hasSum_ite_eq S.second.mode (g S.second.mode))).congr_fun
  intro k
  by_cases h : k = S.first.mode
  · subst k
    simp only [Scan.driver,S.distinct,g,↓reduceIte,add_zero,drive_sign]
  by_cases h' : k = S.second.mode
  · subst k
    simp only [Scan.driver,Ne.symm S.distinct,g,↓reduceIte,zero_add,drive_sign]
  simp [Scan.driver,h,h']

def Scan.beam (R : ℝ) : Fock.Space :=
  Fock.Pulse.U S.driver S.summable_driver S.driver_zero R (embed ground)

theorem Scan.beam_unit (R : ℝ) : ‖S.beam R‖ = 1 := by
  rw [Scan.beam,U_norm,Fock.ground_norm]

#print axioms Scan.summable_driver
#print axioms Scan.driver_zero
#print axioms drive_sign
#print axioms Scan.drive_sum
#print axioms Scan.beam_unit

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
