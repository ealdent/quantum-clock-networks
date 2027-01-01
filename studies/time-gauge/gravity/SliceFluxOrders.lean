import SliceFluxSwap

/-! # Commuting vertical variations at the unbounded quantum field -/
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

theorem sample_sub (h : Spacelike T) (F G : Data) (x : Core) :
    sample T (F-G) x = sample T F x - sample T G x := by
  unfold sample
  rw [inverse_sub h,action_sub h]

theorem sample_zero (h : Spacelike T) (x : Core) : sample T 0 x = 0 := by
  have he := sample_sub h 0 0 x
  rwa [sub_self,sub_self] at he

theorem order_difference (h : Spacelike T) {M N B C : R} (he : B-C=0)
    (F D E J K : Data) (x : Core) :
    readTwice T M N B F D E J x - readTwice T N M C F E D K x =
      sample T (J-K) x := by
  rw [sub_eq_zero.mp he,readTwice_eq h,readTwice_eq h,← sample_sub h,swap_test h]

theorem vertical_commute (h : Spacelike T) (M N : R) (F : Data) (x : Core) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => sample (T+s • M+t • N) F x) 0) 0 =
    deriv (fun s : ℝ => deriv (fun t : ℝ => sample (T+s • N+t • M) F x) 0) 0 := by
  apply sub_eq_zero.mp
  simpa only [readTwice,smul_zero,add_zero,sub_self,sample_zero h] using
    order_difference (M:=M) (N:=N) h (sub_self 0) F 0 0 0 0 x
#print axioms sample_sub
#print axioms sample_zero
#print axioms order_difference
#print axioms vertical_commute

end ADM.Slice.GraphFlux
