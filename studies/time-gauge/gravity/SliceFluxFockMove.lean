import SliceFluxQuantum

/-! # The same Fock operators on every smooth spacelike graph -/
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
open Tidal.Fock (Core Space)
variable {U : R}

theorem same_creator (h : Spacelike T) (U : R) (F : Data) :
    creator U (move h U F) = creator T F := by
  funext j
  simp only [creator,phasor,move_read]

theorem observable_eq (h : Spacelike T) (k : Spacelike U) (F G : Data)
    (e : creator T F = creator U G) : observable h F = observable k G := by
  unfold observable
  congr 1

theorem pulse_eq (h : Spacelike T) (k : Spacelike U) (F G : Data)
    (e : creator T F = creator U G) : pulse h F = pulse k G := by
  unfold pulse
  congr 1

theorem same_operator (h : Spacelike T) (k : Spacelike U) (F : Data) :
    observable k (move h U F) = observable h F :=
  observable_eq _ _ _ _ (same_creator h U F)

theorem same_pulse (h : Spacelike T) (k : Spacelike U) (F : Data) :
    pulse k (move h U F) = pulse h F :=
  pulse_eq _ _ _ _ (same_creator h U F)

#print axioms same_creator
#print axioms observable_eq
#print axioms pulse_eq
#print axioms same_operator
#print axioms same_pulse

end ADM.Slice.GraphFlux
