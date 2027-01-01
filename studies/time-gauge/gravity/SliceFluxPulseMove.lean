import SliceFluxFaithful
import SliceWeylPulseStrong

/-! # Faithful reconstruction using just the bounded pulses -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (embed)
variable {U : R} {F G : Data}

theorem vacuum_derivative (h : Spacelike T) (F : Data) :
    HasDerivAt (fun s => pulse h F s (embed Tidal.Fock.ground))
      (Complex.I • embed (observable h F Tidal.Fock.ground)) 0 := by
  have he := Tidal.Fock.Pulse.U_deriv (creator_sum h F) (creator_zero T F) Tidal.Fock.ground 0
  rw [Tidal.Fock.Pulse.U_zero,ContinuousLinearMap.one_apply] at he
  exact he

theorem pulse_iff (h : Spacelike T) (k : Spacelike U) :
    pulse h F = pulse k G ↔ ∀ i, coefficient T i F = coefficient U i G := by
  constructor
  · intro e
    have hd := vacuum_derivative h F
    rw [e] at hd
    have he := hd.unique (vacuum_derivative k G)
    exact from_ground h k (embed.injective ((smul_right_injective _ Complex.I_ne_zero) he))
  · intro e
    apply pulse_eq
    funext j
    simp only [creator,phasor,e]

#print axioms vacuum_derivative
#print axioms pulse_iff

end ADM.Slice.GraphFlux
