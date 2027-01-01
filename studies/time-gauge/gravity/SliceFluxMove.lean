import SliceFluxRange

/-! # Exact transport, path independence and conservation on the radiative range -/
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
variable {a b : Index → ℝ}

theorem build_congr (T : R) (ha : Rapid a) (hb : Rapid b) (he : ∀ i, a i = b i) :
    build T ha = build T hb := by
  obtain rfl := funext he
  rfl

theorem build_pair (T : R) (ha : Rapid a) (hb : Rapid b) :
    HasSum (fun i => 2 * (a i * b i)) (flux T (build T ha) (build T hb)) := by
  refine (flux_build T T ha (build T hb)).congr_fun fun i => ?_
  have e := test_wave T (build T hb) i
  rw [test_apply,coefficient_build] at e
  rw [e,mul_left_comm]

theorem conserved (T U : R) (ha : Rapid a) (hb : Rapid b) :
    flux T (build T ha) (build T hb) = flux U (build U ha) (build U hb) :=
  (build_pair T ha hb).unique (build_pair U ha hb)

def move (h : Spacelike T) (U : R) (F : Data) : Data := build U (extracted h F)

theorem move_read (h : Spacelike T) (U : R) (F : Data) (i : Index) :
    coefficient U i (move h U F) = coefficient T i F :=
  coefficient_build U (extracted h F) i

theorem move_build (h : Spacelike T) (U : R) (ha : Rapid a) :
    move h U (build T ha) = build U ha :=
  build_congr _ _ _ (coefficient_build T ha)

theorem move_move {U : R} (h : Spacelike T) (k : Spacelike U) (V : R) (F : Data) :
    move k V (move h U F) = move h V F :=
  move_build k V (extracted h F)

theorem move_flux (h : Spacelike T) (U : R) (F : Data) (ha : Rapid a) :
    flux U (move h U F) (build U ha) = flux T F (build T ha) := by
  rw [flux_sym,flux_sym T]
  refine (flux_build U U ha (move h U F)).unique ?_
  refine (flux_build T T ha F).congr_fun fun i => ?_
  rw [← test_apply,← test_apply,test_wave,test_wave,move_read]

#print axioms build_congr
#print axioms build_pair
#print axioms conserved
#print axioms move_read
#print axioms move_build
#print axioms move_move
#print axioms move_flux

end ADM.Slice.GraphFlux
