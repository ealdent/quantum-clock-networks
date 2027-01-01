import SliceFluxDrift
import SliceFluxOrders

/-! # The order effect of moving both the graph and the marked density -/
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
open Tidal.Fock (Core)
open WaveSharp.Particles (H)

theorem curl_sub (F G : Data) : curlOp (F-G) = curlOp F - curlOp G := by
  apply eq_sub_of_add_eq
  rw [← curl_add,sub_add_cancel]

theorem shift_second (T M N B C : R) (F D E J : Data) :
    secondTest T M N B F D E J - secondTest T M N C F D E J =
      curlOp ((B-C) • inverseAt T F) := by
  rw [_root_.sub_smul B C (inverseAt T F),curl_sub]
  simp only [secondTest,tangentDensity,curl_add]
  abel

theorem mixed_order (h : Spacelike T) (M N B C : R) (F D E J K : Data) (x : Core) :
    readTwice T M N B F D E J x - readTwice T N M C F E D K x =
      sample T (tangentDensity T (B-C) F (J-K)) x := by
  rw [readTwice_eq h,readTwice_eq h,← sample_sub h]
  have hv := swap_test h M N C F D E J K
  have he := shift_second T M N B C F D E J
  rw [tangentDensity,← hv,← he]
  congr 1
  abel

def motion (T M : R) (X : Vec R) (F : Data) (x : Core) : H :=
  sample T (tangentDensity T M F (drag X F)) x

def ordered (T M N B : R) (X Y U : Vec R) (F : Data) (x : Core) : H :=
  readTwice T M N B F (drag X F) (drag Y F) (dragMixed X Y U F) x

theorem ordered_sub (h : Spacelike T) (M N B C : R) (X Y U V : Vec R) (F : Data) (x : Core) :
    ordered T M N B X Y U F x - ordered T N M C Y X V F x =
      motion T (B-C) (U-V+flowBracket X Y) F x := by
  rw [ordered,ordered,mixed_order h,dragMixed_sub]
  rfl
#print axioms curl_sub
#print axioms shift_second
#print axioms mixed_order
#print axioms ordered_sub

end ADM.Slice.GraphFlux
