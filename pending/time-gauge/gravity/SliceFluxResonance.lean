import SliceFluxCarrier

/-! # Recover phase differences on distinct graph heights -/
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
open Tidal.Fock (Space)
variable {U V : R} {x y : Space}

def axial : Label := ⟨(basisVector 0,0),axis_ne _⟩
def oblique : Label := ⟨(![1,1,0],0),by decide⟩

theorem axial_freq : freq axial.val.1 = 1 := by
  norm_num [axial,basisVector,freq,LatticeTT.freqSq,Fin.sum_univ_three]

theorem oblique_freq : freq oblique.val.1 = Real.sqrt 2 := by
  rw [freq,LatticeTT.freqSq,Fin.sum_univ_three]
  change Real.sqrt (((1:ℤ):ℝ)^2 + ((1:ℤ):ℝ)^2 + ((0:ℤ):ℝ)^2) = _
  norm_num

def Locked (k : Spacelike V) (x y : Space) (T U : R) (m : Label) : Prop :=
  ∀ b f, reading k x (m,b) T (carrier m f) = reading k y (m,b) U (carrier m f)

theorem Locked.resonance {k : Spacelike V} {m : Label} (he : Locked k x y T U m)
    (h : Spacelike T) (g : Spacelike U) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : Point) :
    Real.sin (freq m.val.1 * (eval z T - eval z U)) = 0 := by
  have a := congrArg (eval z) (identify_phase h g k hx hy m false (he false))
  have b := congrArg (eval z) (identify_phase h g k hx hy m true (he true))
  simp only [C_eval,arg,offset,add_zero,← sub_eq_add_neg,Real.cos_sub_pi_div_two] at a b
  have hz : freq m.val.1 * (eval z T - eval z U) =
      (freq m.val.1 * eval z T - LocalHessian.phase m.val.1 z) -
      (freq m.val.1 * eval z U - LocalHessian.phase m.val.1 z) := by ring
  rw [hz,Real.sin_sub,a,b,mul_comm,sub_self]
#print axioms axial_freq
#print axioms oblique_freq
#print axioms Locked.resonance

end ADM.Slice.GraphFlux
