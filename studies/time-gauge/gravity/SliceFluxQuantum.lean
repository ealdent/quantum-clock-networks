import SliceFluxWedge
import SliceWeylExchangePulse

/-! # Curvature operators and full Hilbert-space pulses on spacelike graphs -/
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
open Tidal.Fock (Core Space embed ground radiation radiation_comm radiation_sym)
variable {U : R}

def observable (h : Spacelike T) (F : Data) : Module.End ℂ Core :=
  radiation (creator T F) (creator_sum h F) (creator_zero T F)

def pulse (h : Spacelike T) (F : Data) :=
  Tidal.Fock.Pulse.U (creator T F) (creator_sum h F) (creator_zero T F)

theorem symmetric (h : Spacelike T) (F : Data) (x y : Core) :
    ⟪embed (observable h F x),embed y⟫_ℂ =
      ⟪embed x,embed (observable h F y)⟫_ℂ :=
  radiation_sym (creator_sum h F) (creator_zero T F) x y

theorem pulse_unitary (h : Spacelike T) (F : Data) (s : ℝ) :
    pulse h F s ∈ unitary (Space →L[ℂ] Space) :=
  Tidal.Fock.Pulse.U_unitary (creator_sum h F) (creator_zero T F) s

theorem commutator (h : Spacelike T) (k : Spacelike U) (F G : Data) :
    observable h F * observable k G - observable k G * observable h F =
      (2 * Complex.I * (flux U (response h U F) G : ℂ)) • (1:Module.End ℂ Core) :=
  radiation_comm (creator_sum h F) (creator_sum k G) (creator_zero T F) (creator_zero U G)
    (creator_skew h U F G)

theorem pulse_exchange (h : Spacelike T) (k : Spacelike U) (F G : Data) (r t : ℝ) :
    pulse h F r * pulse k G t =
      Complex.exp (-(r:ℂ) * (t:ℂ) * (2 * Complex.I * (flux U (response h U F) G : ℂ))) •
        (pulse k G t * pulse h F r) :=
  Tidal.Fock.Pulse.exchange_sum (creator_sum h F) (creator_zero T F)
    (creator_sum k G) (creator_zero U G) (creator_skew h U F G) r t

#print axioms symmetric
#print axioms pulse_unitary
#print axioms commutator
#print axioms pulse_exchange

end ADM.Slice.GraphFlux
